import json, sys
C = []
def case(case_name, kind, **kw):
    d = {"name": case_name, "kind": kind}; d.update(kw); C.append(d)
def ref(s): return {"ref": s}
Z = "zero"
def succ(l): return {"succ": l}
def param(i): return {"param": i}
def const(r, us=()): return {"const": [r, list(us)]}
def app(f, *args):
    for a in args: f = {"app": [f, a]}
    return f
def lam(t, b): return {"lam": [t, b]}
def pi(t, b): return {"pi": [t, b]}
def bvar(i): return {"bvar": i}
def sort(l): return {"sort": l}
def member(r, i, j, us=()): return {"member": [r, i, j, list(us)]}
PROP = sort(Z); TYPE = sort(succ(Z))

case("permutation_iota", "permutation", input=list(range(16)))
case("compress_iota", "compress", a=list(range(1, 9)), b=list(range(9, 17)))
# Limbs near p check that feed-forward adds in the field.
case("compress_wrap", "compress", a=[2013265920 - i for i in range(8)], b=list(range(8)))

# levels
case("level_zero", "level", level=Z)
case("level_one", "level", level=succ(Z))
case("level_max", "level", level={"max": [param(0), succ(Z)]})
case("level_imax", "level", level={"imax": [param(1), param(0)]})
case("level_param5", "level", level=param(5))
case("level_list_empty", "level_list", levels=[])
case("level_list_one", "level_list", levels=[Z])
case("level_list_three", "level_list", levels=[Z, param(0), succ(param(1))])

# simple declarations used as constants below
case("N", "axiom", lean_name=["N"], u=0, type=TYPE)
case("Z", "axiom", lean_name=["Z"], u=0, type=const(ref("N/address")))
case("S", "axiom", lean_name=["S"], u=0, type=pi(const(ref("N/address")), const(ref("N/address"))))
N = const(ref("N/address")); Zc = const(ref("Z/address")); S = const(ref("S/address"))
case("id_def", "def", lean_name=["id"], u=1, type=pi(sort(param(0)), pi(bvar(0), bvar(1))), value=lam(sort(param(0)), lam(bvar(0), bvar(0))))
case("thm", "theorem", lean_name=["Foo", "bar_baz"], u=0, type=pi(N, PROP))
case("thm_renamed", "theorem", lean_name=["Foo", "qux"], u=0, type=pi(N, PROP))
case("opq", "opaque", lean_name=["opq"], u=2, type=sort({"max": [param(0), param(1)]}), value=sort(Z))

# expressions
case("expr_bvar0", "expr", expr=bvar(0))
case("expr_bvar7", "expr", expr=bvar(7))
case("expr_type", "expr", expr=TYPE)
case("expr_const_levels", "expr", expr=const(ref("id_def/address"), [succ(Z)]))
case("expr_app", "expr", expr=app(S, Zc))
case("expr_app_mdata", "expr", expr={"mdata": app(S, {"mdata": Zc})})
case("expr_lam", "expr", expr=lam(N, app(S, bvar(0))))
case("expr_pi", "expr", expr=pi(N, N))
case("expr_let", "expr", expr={"let": [N, Zc, app(S, bvar(0))]})
case("expr_proj", "expr", expr={"proj": [ref("N/address"), 3, bvar(0)]})
B = 1 << 24
for label, v in [("0", 0), ("1", 1), ("base_minus_1", B - 1), ("base", B), ("6_digits_max", B**6 - 1),
                 ("7_digits_min", B**6), ("14_digits_max", B**14 - 1), ("15_digits_min", B**14),
                 ("decimal_100", int("1" + "0" * 99))]:
    case("nat_" + label, "expr", expr={"nat": str(v)})
for label, s in [("empty", ""), ("a", "a"), ("6", "abcdef"), ("7", "abcdefg"), ("14", "abcdefghijklmn"),
                 ("15", "abcdefghijklmno"), ("unicode", "λx → x ≠ 🎉")]:
    case("str_" + label, "expr", expr={"str": s})

# names
case("name_anonymous", "name", lean_name=[])
case("name_Nat", "name", lean_name=["Nat"])
case("name_Nat_add", "name", lean_name=["Nat", "add"])
case("name_num", "name", lean_name=["_private", "Mathlib", {"num": "0"}, "foo"])
case("name_long", "name", lean_name=["Mathlib", "CategoryTheory", "Limits", "IsLimit", "hom_ext"])

# a mutual block: Even, Odd : N -> Prop
Even = lambda us=(): member(0, 0, 0, us)
Odd = lambda us=(): member(0, 1, 0, us)
def motive_ty():  # (n : N) -> Even n -> Prop, shape only
    return pi(N, pi(app(Even(), bvar(0)), PROP))
even_rec_ty = pi(motive_ty(), pi(pi(N, pi(app(Odd(), bvar(0)), PROP)), pi(app(bvar(1), Zc, member(1, 0, 0)), pi(N, PROP))))
case("evenodd", "block", u=0, numParams=0, types=[
    {"lean_name": ["Even"], "type": pi(N, PROP), "numIndices": 1, "isRec": True,
     "ctors": [{"lean_name": ["Even", "zero"], "type": app(Even(), Zc), "numFields": 0},
               {"lean_name": ["Even", "succ"], "type": pi(N, pi(app(Odd(), bvar(0)), app(Even(), app(S, bvar(1))))), "numFields": 2}],
     "rec": {"lean_name": ["Even", "rec"], "u": 0, "type": even_rec_ty, "numIndices": 1, "numMotives": 2, "numMinors": 3, "k": False,
             "rules": [{"ctor": [0, 0], "nfields": 0, "rhs": lam(PROP, lam(PROP, lam(PROP, bvar(0))))},
                       {"ctor": [0, 1], "nfields": 2, "rhs": lam(N, lam(app(Odd(), bvar(0)), app(member(2, 1, 0), bvar(1), bvar(0))))}]}},
    {"lean_name": ["Odd"], "type": pi(N, PROP), "numIndices": 1, "isRec": True,
     "ctors": [{"lean_name": ["Odd", "succ"], "type": pi(N, pi(app(Even(), bvar(0)), app(Odd(), app(S, bvar(1))))), "numFields": 2}],
     "rec": {"lean_name": ["Odd", "rec"], "u": 0, "type": pi(motive_ty(), PROP), "numIndices": 1, "numMotives": 2, "numMinors": 3, "k": False,
             "rules": [{"ctor": [1, 0], "nfields": 2, "rhs": lam(N, app(member(2, 0, 0), bvar(0)))}]}},
])

# a structure-like block with parameters and universes: Pair.{u v} (A : Sort u) (B : Sort v)
P = lambda: member(0, 0, 0, [param(0), param(1)])
case("pair", "block", u=2, numParams=2, types=[
    {"lean_name": ["Pair"], "type": pi(sort(param(0)), pi(sort(param(1)), sort({"max": [{"max": [succ(Z), param(0)]}, param(1)]}))),
     "numIndices": 0, "isRec": False,
     "ctors": [{"lean_name": ["Pair", "mk"], "type": pi(sort(param(0)), pi(sort(param(1)), pi(bvar(1), pi(bvar(1), app(P(), bvar(3), bvar(2)))))), "numFields": 2}],
     "rec": {"lean_name": ["Pair", "rec"], "u": 3, "type": pi(sort(param(0)), pi(sort(param(1)), pi(pi(app(P(), bvar(1), bvar(0)), sort(param(2))), sort(param(2))))),
             "numIndices": 0, "numMotives": 1, "numMinors": 1, "k": False,
             "rules": [{"ctor": [0, 0], "nfields": 2, "rhs": lam(bvar(0), lam(bvar(1), app(bvar(2), bvar(1), bvar(0))))}]}},
])

# a nested block (docs/hashing.md section 8): Rose.{u} (A : Type u) with leaf : A -> Rose A and
# node : List (Rose A) -> Rose A, nested in an external List with constructors nil and cons.
# The structural digest hashes the original type and constructors. The interface fold also
# includes Rose.rec_1, whose index follows the original types and whose rules name the
# external constructors by address. Recursor types and right-hand sides are shapes only.
case("List", "axiom", lean_name=["List"], u=1, type=pi(sort(succ(param(0))), sort(succ(param(0)))))
case("List_nil", "axiom", lean_name=["List", "nil"], u=1, type=sort(succ(param(0))))
case("List_cons", "axiom", lean_name=["List", "cons"], u=1, type=sort(succ(param(0))))
case("name_Rose_rec_1", "name", lean_name=["Rose", "rec_1"])
TU = sort(succ(param(0)))
Rose = lambda us=(param(0),): member(0, 0, 0, us)
ListOf = lambda x, us=(param(0),): app(const(ref("List/address"), us), x)
rose_rec_ty = pi(sort(succ(param(1))), pi(pi(app(Rose([param(1)]), bvar(0)), sort(param(0))),
                 pi(pi(ListOf(app(Rose([param(1)]), bvar(1)), [param(1)]), sort(param(0))), sort(param(0)))))
case("rose", "nested_block", u=1, numParams=1, types=[
    {"lean_name": ["Rose"], "type": pi(TU, TU), "numIndices": 0, "isRec": True,
     "ctors": [{"lean_name": ["Rose", "leaf"], "type": pi(TU, pi(bvar(0), app(Rose(), bvar(1)))), "numFields": 1},
               {"lean_name": ["Rose", "node"], "type": pi(TU, pi(ListOf(app(Rose(), bvar(0))), app(Rose(), bvar(1)))), "numFields": 1}],
     "rec": {"lean_name": ["Rose", "rec"], "u": 2, "type": rose_rec_ty, "numIndices": 0, "numMotives": 2, "numMinors": 4, "k": False,
             "rules": [{"ctor": [0, 0], "nfields": 1, "rhs": lam(TU, lam(bvar(0), app(bvar(4), bvar(0))))},
                       {"ctor": [0, 1], "nfields": 1, "rhs": lam(TU, lam(ListOf(app(Rose(), bvar(0))),
                                                                       app(bvar(3), bvar(0), app(member(2, 1, 0, [param(0), param(1)]), bvar(0)))))}]}},
], auxiliary=[
    {"lean_name": ["Rose", "rec_1"], "u": 2, "type": pi(sort(succ(param(1))), sort(param(0))), "numIndices": 0, "numMotives": 2, "numMinors": 4, "k": False,
     "rules": [{"ctor": ref("List_nil/address"), "nfields": 0, "rhs": lam(TU, bvar(2))},
               {"ctor": ref("List_cons/address"), "nfields": 2,
                "rhs": lam(TU, lam(app(Rose(), bvar(0)), lam(ListOf(app(Rose(), bvar(1))),
                    app(bvar(4), bvar(1), bvar(0), app(member(2, 0, 0, [param(0), param(1)]), bvar(1)),
                        app(member(2, 1, 0, [param(0), param(1)]), bvar(0))))))}]},
])

case("quot", "quot", eq=ref("thm/address"), members=[
    {"kind": 0, "u": 1, "type": pi(sort(param(0)), sort(param(0)))},
    {"kind": 1, "u": 1, "type": sort(param(0))},
    {"kind": 2, "u": 2, "type": sort(param(1))},
    {"kind": 3, "u": 1, "type": PROP}])

case("axset_empty", "axset", addrs=[])
case("axset_one", "axset", addrs=[ref("N/address")])
case("axset_unsorted_dup", "axset", addrs=[ref("S/address"), ref("N/address"), ref("Z/address"), ref("N/address")])
case("core_thm", "core", address=ref("thm/address"), info=ref("thm/info"), axset=ref("axset_unsorted_dup/digest"))
case("leaf_thm", "leaf", core=ref("core_thm/digest"))
case("core_even", "core", address=ref("evenodd/ind.0.address"), info=ref("evenodd/ind.0.info"), axset=ref("axset_empty/digest"))
case("leaf_even", "leaf", core=ref("core_even/digest"))
for i, sequence in enumerate([[], ["core_thm"], ["core_thm", "core_even", "core_thm"]]):
    case(f"imports_{i}", "imports", items=[ref(x+"/digest") for x in sequence])
case("node", "node", left=ref("leaf_thm/digest"), right=ref("leaf_even/digest"))
case("empty", "empty")
case("export_empty", "export_empty")
items = [ref(f"{c}/digest") for c in ["leaf_thm", "leaf_even", "core_thm", "core_even", "expr_app"]]
# The first export-tree item is a literal digest so these vectors stay fixed when other hashes change.
export_items = [{"digest": [776539403, 1697342315, 1408158829, 1400831059, 1060844741, 348799525, 1927534542, 1442415982]}] + items[1:]
for n in range(6):
    case(f"leaf_tree_{n}", "tree", tree="leaf", items=items[:n])
    case(f"export_tree_{n}", "tree", tree="export", items=export_items[:n])
def fv(d, ty): return {"fvar": [d, ty]}
x = fv(0, TYPE)
y = fv(1, x)
z = fv(1, PROP)
for code,left,right in [(1,PROP,TYPE),(2,y,x),(3,app(lam(x,bvar(0)),y),y),
                        (4,app(y,y),app(y,z)),(5,param(0),succ(param(0)))]:
    case(f"judgment_boundary_{code}", "judgment", code=code, left=left, right=right,
         kl=2 if code==5 else 0, kr=3 if code==5 else 0)
vectors = {"format": "vlean-hash test vectors v6; see docs/hashing.md and crates/vlean-hash/vectors/README.md",
           "cases": C}
if sys.argv[1:2] == ["--check"]:
    with open(sys.argv[2], encoding="utf-8") as f:
        committed = json.load(f)
    for c in committed["cases"]:
        del c["expect"]
    if vectors != committed:
        sys.exit("vector inputs differ from make_cases.py")
else:
    with open(sys.argv[1], "w", encoding="utf-8") as f:
        json.dump(vectors, f, indent=1, ensure_ascii=False)
print(len(C), "cases")
