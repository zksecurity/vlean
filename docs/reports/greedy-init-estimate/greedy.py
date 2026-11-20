"""Greedy DAG packing of the strict Init plan (simulation from saved scan records; no proving).

Inputs (all saved, read-only):
  docs/reports/baseline-init-first35/analysis/units.json  - one record per admission unit in export order:
      rows (scan rule rows), n (declarations), simple (plain declaration?), reason (scan outcome class
      or null for ok), deps (constant ids referenced, the stand-in for the importer's syntactic edges),
      mem (constant ids of the unit's members), wall (scan wall seconds).
  units_extra.json (from units_extra.py) - which scan cap produced each resource-limit record.

Algorithm (the owner's rule, as briefed):
  * strict exclusion first: a unit with a failed outcome class, or with rows over the batch cap R,
    is excluded together with every unit that depends on it (transitively);
  * a unit is ready when each dependency is in an earlier batch or in the current batch;
  * fill the current batch: among ready units take the first that fits, ordered by
    (depends on the current batch first, then export order); close when nothing ready fits.
  R = min(row budget, largest r with Budget::mib(r) <= memory budget), Budget::mib from select.rs.
"""
import json, os, sys, math, collections, statistics as st

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "../../.."))
U = json.load(open(os.path.join(REPO, "docs/reports/baseline-init-first35/analysis/units.json")))
EXTRA = {int(k): v for k, v in json.load(open(os.path.join(HERE, "units_extra.json"))).items()}


def mib(r):  # crates/vlean-plan/src/select.rs Budget::mib
    return 1700 + min(-(-r * 41 // 10000), 1800) + -(-r * 111 // 10000) + -(-max(0, r - 700826) * 10 // 1000)


def max_rows(mem):
    lo, hi = 0, 10 ** 8
    while lo < hi:
        m = (lo + hi + 1) // 2
        if mib(m) <= mem: lo = m
        else: hi = m - 1
    return lo


def cap_of(rows_budget, mem):
    return min(rows_budget if rows_budget else 10 ** 12, max_rows(mem))


def canon_depth(n, k):
    """Depth of item k in the canonical split of n items (largest power of two strictly below n)."""
    d = 0
    while n > 1:
        m = 1 << ((n - 1).bit_length() - 1)
        if k < m: n = m
        else: n, k = n - m, k - m
        d += 1
    return d


class MinTree:
    """Leftmost position whose value is <= cap."""
    def __init__(self, n):
        self.size = 1
        while self.size < n: self.size *= 2
        self.t = [math.inf] * (2 * self.size)

    def set(self, i, v):
        i += self.size; self.t[i] = v; i //= 2
        while i:
            self.t[i] = min(self.t[2 * i], self.t[2 * i + 1]); i //= 2

    def first_le(self, cap):
        if self.t[1] > cap: return None
        i = 1
        while i < self.size:
            i = 2 * i if self.t[2 * i] <= cap else 2 * i + 1
        return i - self.size


def classify(rows_of, R, size_premises=False):
    """Strict exclusion. Returns (plannable unit positions, exclusion reason per unit position, premise names).
    Reasons: scan class, 'over budget', 'dependency: size' (some excluded ancestor is too large and none is a
    plain failure), 'dependency: failure', 'dependency: unknown constant'.
    With size_premises, too-large units become premises instead (secondary scenario)."""
    owner = {}
    for p, u in enumerate(U):
        for m in u["mem"]: owner[m] = p
    reason, cause = {}, {}
    premises = set()
    for p, u in enumerate(U):
        r = u["reason"]
        size = None
        if r == "resource-limit": size = "resource-limit"
        elif r is None and rows_of(p) > R: size = "over budget"
        if size:
            if size_premises: premises.add(p); continue
            reason[p] = size; cause[p] = {"size"}; continue
        if r is not None:
            reason[p] = r; cause[p] = {"failure"}; continue
        c = set()
        for d in u["deps"]:
            q = owner.get(d)
            if q is None: c.add("unknown")
            elif q in reason: c |= cause[q]
        if c:
            cause[p] = c
            reason[p] = ("dependency: failure" if "failure" in c else
                         "dependency: size" if "size" in c else "dependency: unknown constant")
    plannable = [p for p in range(len(U)) if p not in reason and p not in premises]
    return plannable, reason, premises, owner


def greedy(plannable, rows_of, R, owner):
    P = set(plannable)
    pos = {p: i for i, p in enumerate(plannable)}
    need = {}; children = collections.defaultdict(list)
    for p in plannable:
        ds = {owner[d] for d in U[p]["deps"] if owner.get(d) in P and owner[d] != p}
        need[p] = len(ds)
        for q in ds: children[q].append(p)
    A, B = MinTree(len(plannable)), MinTree(len(plannable))
    inA = []
    for p in plannable:
        if need[p] == 0: B.set(pos[p], rows_of(p))
    batches = []; placed = 0
    while placed < len(plannable):
        cur, rows = [], 0
        while True:
            cap = R - rows
            i = A.first_le(cap); src = A
            if i is None: i = B.first_le(cap); src = B
            if i is None: break
            src.set(i, math.inf)
            p = plannable[i]
            cur.append(p); rows += rows_of(p); placed += 1
            for c in children[p]:
                need[c] -= 1
                if need[c] == 0: A.set(pos[c], rows_of(c)); inA.append(pos[c])
        assert cur, "no ready unit fits an empty batch"
        batches.append(cur)
        for i in inA:  # units made ready in this batch no longer depend on the (new) current batch
            v = A.t[i + A.size]
            if v != math.inf: A.set(i, math.inf); B.set(i, v)
        inA = []
    return batches


def join_tree(b):
    """Canonical binary split over b batch roots; equalise layers with unary lifts (L->J0, J0->J)."""
    cnt = collections.Counter()
    def rec(n):
        if n == 1: return 0
        m = 1 << ((n - 1).bit_length() - 1)
        a, c = rec(m), rec(n - m)
        for side in (0, 1):
            while (a if side == 0 else c) < max(a, c):
                lay = a if side == 0 else c
                cnt["lift L->J0" if lay == 0 else "lift J0->J"] += 1
                if side == 0: a += 1
                else: c += 1
        cnt["binary J0" if a == 0 else "binary J"] += 1
        return min(2, a + 1)
    top = rec(b)
    if top == 0: cnt["lift L->J0"] += 1
    return dict(cnt)


def q(xs, n=10):
    xs = list(xs)
    return [round(x) for x in st.quantiles(xs, n=n)] if len(xs) > 1 else xs


def summarize(label, rows_budget, mem, rows_of=None, size_premises=False, keep_batches=False):
    rows_of = rows_of or (lambda p: U[p]["rows"])
    R = cap_of(rows_budget, mem)
    plannable, reason, premises, owner = classify(rows_of, R, size_premises)
    batches = greedy(plannable, rows_of, R, owner)
    excl = collections.Counter(); excl_units = collections.Counter()
    for p, r in reason.items(): excl[r] += U[p]["n"]; excl_units[r] += 1
    rl = collections.Counter()
    for p, r in reason.items():
        if r == "resource-limit":
            e = EXTRA.get(U[p]["idx"], dict(raised_attempted=False, sub_class="S1 rescan at default caps"))
            rl[("raised caps" if e["raised_attempted"] else "default caps only") + ": " + str(e["sub_class"])] += U[p]["n"]
    over = sorted(U[p]["rows"] for p, r in reason.items() if r == "over budget")
    member_batch = {}
    for bi, g in enumerate(batches):
        for p in g:
            for m in U[p]["mem"]: member_batch[m] = bi
    # leaf positions for path depths: K export order = placement order within a batch
    leafpos = {}; bsize = []
    for bi, g in enumerate(batches):
        k = 0
        for p in g:
            for m in sorted(U[p]["mem"]): leafpos[m] = k; k += 1
        bsize.append(k)
    per = []
    for bi, g in enumerate(batches):
        inside = set(); deps = set()
        for p in g: inside |= set(U[p]["mem"]); deps |= set(U[p]["deps"])
        imports = sorted(d for d in deps - inside if d in member_batch or owner.get(d) in premises)
        D = 0
        for d in imports:
            if d in member_batch:
                j = member_batch[d]
                D += canon_depth(bi, j) + canon_depth(bsize[j], leafpos[d])
            else:
                D += 20   # premise leaf in an assumption subtree (secondary scenario only); nominal depth
        u = len(imports); n = bsize[bi]
        # link compressions with the S1 key: 2u + 2D + 4n + 4(n-1)  (10.5 budget; S1 adds 2 per export leaf)
        comp = 2 * u + 2 * D + 4 * n + 4 * max(n - 1, 0)
        per.append(dict(rows=sum(rows_of(p) for p in g), decls=n, units=len(g),
                        blocks=sum(1 for p in g if not U[p]["simple"]),
                        wall=sum(U[p]["wall"] for p in g), imports=u, path_rows=D, link_compressions=comp))
    b = len(batches)
    rows = [x["rows"] for x in per]; decls = [x["decls"] for x in per]
    imps = [x["imports"] for x in per]; comps = [x["link_compressions"] for x in per]
    out = dict(label=label, rows_budget=rows_budget, memory_mib=mem, batch_row_cap=R, mib_at_cap=mib(R),
               batches=b, covered=sum(decls), premises=sum(U[p]["n"] for p in premises),
               excluded_total=sum(excl.values()), excluded=dict(sorted(excl.items(), key=lambda x: -x[1])),
               excluded_units=dict(excl_units), resource_limit_detail=dict(rl),
               over_budget_units=len(over), over_budget_rows_min=over[0] if over else None,
               rows_total=sum(rows), rows_deciles=q(rows), rows_mean=round(sum(rows) / b), rows_max=max(rows),
               rows_min=min(rows), batches_over_90pct_cap=sum(1 for r in rows if r > 0.9 * R),
               decls_deciles=q(decls), decls_mean=round(sum(decls) / b, 1), decls_max=max(decls),
               mixed_batches=sum(1 for x in per if 0 < x["blocks"] < x["units"]),
               blocks_total=sum(x["blocks"] for x in per),
               imports_total=sum(imps), imports_deciles=q(imps), imports_mean=round(sum(imps) / b, 1),
               imports_max=max(imps), path_rows_max=max(x["path_rows"] for x in per),
               link_compressions_max=max(comps), link_compressions_deciles=q(comps),
               exports_max=max(decls), scan_wall_total_s=round(sum(x["wall"] for x in per), 1),
               scan_wall_max_batch_s=round(max(x["wall"] for x in per), 1),
               joins=join_tree(b))
    if keep_batches: out["per_batch"] = per
    return out


BUDGETS = [("rows135k_mem10GiB", 135000, 10240), ("rows250k_mem10GiB", 250000, 10240), ("mem10GiB", None, 10240),
           ("mem16GiB", None, 16384), ("mem22GiB", None, 22528)]

def run(out_name):
    res = {}
    for label, rb, mem in BUDGETS:
        res[label] = summarize(label, rb, mem, keep_batches=True)
        res[label + "_size_premises"] = {k: v for k, v in summarize(label, rb, mem, size_premises=True).items()
                                         if k in ("batches", "covered", "premises", "excluded", "excluded_total",
                                                  "imports_total", "joins")}
        s = res[label]
        print(label, "R", s["batch_row_cap"], "batches", s["batches"], "covered", s["covered"], "excluded", s["excluded"],
              "imports", s["imports_total"], "joins", s["joins"], file=sys.stderr)
    json.dump(res, open(os.path.join(HERE, out_name), "w"), indent=1)
    return res


if __name__ == "__main__":
    run("greedy.json")
