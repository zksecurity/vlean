"""Sensitivity only (inferred): overlay the partial S1 rescan that another worker is writing to
target/s1/init-full/units.ndjson (default caps, incomplete) on the saved records, then rerun greedy.py.
Rule, as in the planner's merge: an S1 'ok' record replaces the saved record (class and rule rows);
an S1 resource-limit record never replaces a saved 'ok'. Units not yet rescanned keep their saved record."""
import json, os, sys, copy, hashlib
import greedy
N = int(os.environ.get("OVERLAY_RECORDS", "24216"))   # the file is an ordered, growing prefix; the report used 24,216
src = os.path.join(greedy.REPO, "target/s1/init-full/units.ndjson")
new = {}; h = hashlib.sha256()
for k, l in enumerate(open(src)):
    if k >= N: break
    h.update(l.encode())
    try: r = json.loads(l)
    except ValueError: continue          # the file is being appended to
    new[r["index"]] = r
U2 = copy.deepcopy(greedy.U); changed = dict(fixed=0, rows=0, newly_capped=0)
for u in U2:
    r = new.get(u["idx"])
    if r is None: continue
    if r["class"] == "ok":
        if u["reason"] is not None: changed["fixed"] += u["n"]
        else: changed["rows"] += 1
        u["reason"] = None; u["rows"] = r["rule_rows"]; u["wall"] = r.get("wall_seconds") or u["wall"]
    elif u["reason"] is not None:
        u["reason"] = r["class"]
    else:
        changed["newly_capped"] += 1
greedy.U = U2
res = greedy.run("overlay.json")
meta = dict(source=src, records_read=len(new), prefix_sha256=h.hexdigest(), max_index=max(new), declarations_turned_ok=changed["fixed"],
            units_with_new_rows=changed["rows"], saved_ok_units_capped_in_s1_kept_saved=changed["newly_capped"])
print(json.dumps(meta), file=sys.stderr)
d = json.load(open(os.path.join(greedy.HERE, "overlay.json"))); d["_meta"] = meta
json.dump(d, open(os.path.join(greedy.HERE, "overlay.json"), "w"), indent=1)
