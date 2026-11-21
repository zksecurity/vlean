//! Runs the test vectors in `vectors/vectors.json` (format: `vectors/README.md`).
//!
//! Every case's outputs are computed from its inputs and compared with its `expect` field. With
//! `VLEAN_BLESS=1` the computed outputs are written into the file instead.

use std::collections::BTreeMap;

use p3_field::PrimeCharacteristicRing;
use serde_json::{json, Value};
use vlean_hash::{
    term::{Block, Constructor, Expr, Inductive, Level, Mode, Recursor},
    *,
};

const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/vectors.json");

type Outputs = BTreeMap<String, Value>;

struct Ctx {
    /// "case/field" -> digest
    known: BTreeMap<String, Digest>,
}

fn d2v(d: &Digest) -> Value {
    json!(to_u32s(d))
}

fn v2d(v: &Value) -> Digest {
    let a: Vec<u32> = serde_json::from_value(v.clone()).unwrap();
    from_u32s(a.try_into().unwrap())
}

impl Ctx {
    fn r(&self, v: &Value) -> Digest {
        if let Some(s) = v.get("ref") {
            let s = s.as_str().unwrap();
            *self
                .known
                .get(s)
                .unwrap_or_else(|| panic!("unknown ref {s}"))
        } else if let Some(d) = v.get("digest") {
            v2d(d)
        } else {
            panic!("bad ref {v}")
        }
    }

    #[allow(clippy::only_used_in_recursion)]
    fn level(&self, v: &Value) -> Level {
        if v.as_str() == Some("zero") {
            return Level::Zero;
        }
        let o = v.as_object().unwrap();
        let (k, x) = o.iter().next().unwrap();
        match k.as_str() {
            "succ" => Level::Succ(Box::new(self.level(x))),
            "max" => Level::Max(Box::new(self.level(&x[0])), Box::new(self.level(&x[1]))),
            "imax" => Level::IMax(Box::new(self.level(&x[0])), Box::new(self.level(&x[1]))),
            "param" => Level::Param(x.as_u64().unwrap()),
            _ => panic!("bad level {v}"),
        }
    }

    fn levels(&self, v: &Value) -> Vec<Level> {
        v.as_array()
            .unwrap()
            .iter()
            .map(|l| self.level(l))
            .collect()
    }

    fn expr(&self, v: &Value) -> Expr {
        let o = v.as_object().unwrap();
        let (k, x) = o.iter().next().unwrap();
        let b = |e: &Value| Box::new(self.expr(e));
        match k.as_str() {
            "fvar" => Expr::FVar(x[0].as_u64().unwrap(), b(&x[1])),
            "bvar" => Expr::BVar(x.as_u64().unwrap()),
            "sort" => Expr::Sort(self.level(x)),
            "const" => Expr::Const(self.r(&x[0]), self.levels(&x[1])),
            "member" => Expr::Member(
                x[0].as_u64().unwrap(),
                x[1].as_u64().unwrap(),
                x[2].as_u64().unwrap(),
                self.levels(&x[3]),
            ),
            "app" => Expr::App(b(&x[0]), b(&x[1])),
            "lam" => Expr::Lam(b(&x[0]), b(&x[1])),
            "pi" => Expr::Pi(b(&x[0]), b(&x[1])),
            "let" => Expr::Let(b(&x[0]), b(&x[1]), b(&x[2])),
            "proj" => Expr::Proj(self.r(&x[0]), x[1].as_u64().unwrap(), b(&x[2])),
            "nat" => Expr::Nat(x.as_str().unwrap().to_string()),
            "str" => Expr::Str(x.as_str().unwrap().to_string()),
            "mdata" => Expr::MData(b(x)),
            _ => panic!("bad expr {v}"),
        }
    }

    fn name(&self, v: &Value) -> Digest {
        let parts: Vec<NamePart> = v
            .as_array()
            .unwrap()
            .iter()
            .map(|p| match p {
                Value::String(s) => NamePart::Str(s.clone()),
                _ => NamePart::Num(p["num"].as_str().unwrap().to_string()),
            })
            .collect();
        name_digest(&parts).unwrap()
    }

    fn run(&self, c: &Value) -> Outputs {
        let mut out = Outputs::new();
        let mut put = |k: &str, d: Digest| {
            out.insert(k.to_string(), d2v(&d));
        };
        let u = |k: &str| c[k].as_u64().unwrap();
        let e = |k: &str| self.expr(&c[k]).digest().unwrap();
        match c["kind"].as_str().unwrap() {
            "permutation" => {
                let input: Vec<u32> = serde_json::from_value(c["input"].clone()).unwrap();
                let s: [F; 16] = input
                    .iter()
                    .map(|&x| F::from_u32(x))
                    .collect::<Vec<_>>()
                    .try_into()
                    .unwrap();
                let o = permute(s);
                let v: Vec<u32> = o
                    .iter()
                    .map(p3_field::PrimeField32::as_canonical_u32)
                    .collect();
                return BTreeMap::from([("output".to_string(), json!(v))]);
            }
            "compress" => put("digest", compress(&v2d(&c["a"]), &v2d(&c["b"]))),
            "level" => put("digest", self.level(&c["level"]).digest().unwrap()),
            "level_list" => put(
                "digest",
                term::levels_digest(&self.levels(&c["levels"])).unwrap(),
            ),
            "expr" => put("digest", e("expr")),
            "judgment" => {
                let operand = |key: &str| {
                    if u("code") == 5 {
                        self.level(&c[key]).digest().unwrap()
                    } else {
                        self.expr(&c[key]).digest_in(Mode::Judgment).unwrap()
                    }
                };
                let (left, right) = (operand("left"), operand("right"));
                let ai = judgment(u("code"), u("kl"), u("kr"), &left, &right).unwrap();
                put("left", left);
                put("right", right);
                put("address", ai.address);
                put("info", ai.info);
                put(
                    "core",
                    core(&ai.address, &ai.info, &axiom_set(&[]).unwrap()),
                );
            }
            "name" => put("digest", self.name(&c["lean_name"])),
            "axiom" => {
                let ai = axiom(u("u"), &self.name(&c["lean_name"]), &e("type")).unwrap();
                put("address", ai.address);
                put("info", ai.info);
            }
            "def" => {
                let ai = definition(u("u"), &self.name(&c["lean_name"]), &e("type"), &e("value"))
                    .unwrap();
                put("address", ai.address);
                put("info", ai.info);
            }
            "theorem" => {
                let ai = theorem(u("u"), &self.name(&c["lean_name"]), &e("type")).unwrap();
                put("address", ai.address);
                put("info", ai.info);
            }
            "opaque" => {
                let ai =
                    opaque(u("u"), &self.name(&c["lean_name"]), &e("type"), &e("value")).unwrap();
                put("address", ai.address);
                put("info", ai.info);
            }
            "block" | "nested_block" => {
                let block = self.block(c);
                put("block", block.address().unwrap());
                for (i, t) in block.types.iter().enumerate() {
                    put(
                        &format!("rel.ind.{i}.type"),
                        t.ty.digest_in(Mode::BlockRelative).unwrap(),
                    );
                    for (j, k) in t.ctors.iter().enumerate() {
                        put(
                            &format!("rel.ctor.{i}.{j}.type"),
                            k.ty.digest_in(Mode::BlockRelative).unwrap(),
                        );
                    }
                }
                for m in block.members().unwrap() {
                    let key = match m.role {
                        role::INDUCTIVE => format!("ind.{}", m.i),
                        role::CONSTRUCTOR => format!("ctor.{}.{}", m.i, m.j),
                        _ => format!("rec.{}", m.i),
                    };
                    put(&format!("{key}.address"), m.address);
                    put(&format!("{key}.info"), m.info);
                }
                // A nested block's auxiliary recursors (docs/hashing.md section 9) continue the
                // recursor index after the original types; a rule names a constructor of the
                // block by position or an external constructor by address.
                let root = block.address().unwrap();
                let mode = Mode::Normal(&root);
                let auxiliary = c.get("auxiliary").and_then(Value::as_array);
                for (k, r) in auxiliary.into_iter().flatten().enumerate() {
                    let i = (block.types.len() + k) as u64;
                    let rules = r["rules"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|x| RecRule {
                            ctor: match x["ctor"].as_array() {
                                Some(position) => member_address(
                                    &root,
                                    role::CONSTRUCTOR,
                                    position[0].as_u64().unwrap(),
                                    position[1].as_u64().unwrap(),
                                )
                                .unwrap(),
                                None => self.r(&x["ctor"]),
                            },
                            nfields: x["nfields"].as_u64().unwrap(),
                            rhs: self.expr(&x["rhs"]).digest_in(mode).unwrap(),
                        })
                        .collect();
                    put(
                        &format!("rec.{i}.address"),
                        member_address(&root, role::RECURSOR, i, 0).unwrap(),
                    );
                    put(
                        &format!("rec.{i}.info"),
                        recursor_info(&RecursorInfo {
                            u: r["u"].as_u64().unwrap(),
                            num_params: block.num_params,
                            num_indices: r["numIndices"].as_u64().unwrap(),
                            num_motives: r["numMotives"].as_u64().unwrap(),
                            num_minors: r["numMinors"].as_u64().unwrap(),
                            k: r["k"].as_bool().unwrap(),
                            ty: self.expr(&r["type"]).digest_in(mode).unwrap(),
                            rules,
                        })
                        .unwrap(),
                    );
                }
            }
            "quot" => {
                let pkg = quot_package(&self.r(&c["eq"]));
                put("package", pkg);
                for m in c["members"].as_array().unwrap() {
                    let kind = m["kind"].as_u64().unwrap();
                    let ai = quot_member(
                        &pkg,
                        kind,
                        m["u"].as_u64().unwrap(),
                        &self.expr(&m["type"]).digest().unwrap(),
                    )
                    .unwrap();
                    put(&format!("quot.{kind}.address"), ai.address);
                    put(&format!("quot.{kind}.info"), ai.info);
                }
            }
            "axset" => {
                let addrs: Vec<Digest> = c["addrs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|r| self.r(r))
                    .collect();
                put("digest", axiom_set(&addrs).unwrap());
            }
            "core" => put(
                "digest",
                core(
                    &self.r(&c["address"]),
                    &self.r(&c["info"]),
                    &self.r(&c["axset"]),
                ),
            ),
            "leaf" => put("digest", leaf(&self.r(&c["core"]))),
            "node" => put("digest", node(&self.r(&c["left"]), &self.r(&c["right"]))),
            "empty" => put("digest", empty()),
            "export_empty" => put("digest", export_empty()),
            "tree" | "imports" => {
                let items: Vec<Digest> = c["items"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|r| self.r(r))
                    .collect();
                let d = match (c["kind"].as_str(), c["tree"].as_str()) {
                    (Some("imports"), None) => import_fold(&items).unwrap(),
                    (Some("tree"), Some("leaf")) => leaf_tree(&items),
                    (Some("tree"), Some("export")) => export_tree(&items),
                    _ => panic!("invalid sequence case {c}"),
                };
                put("digest", d);
            }
            k => panic!("unknown kind {k}"),
        }
        out
    }

    fn block(&self, c: &Value) -> Block {
        let types = c["types"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| {
                let r = &t["rec"];
                Inductive {
                    name: self.name(&t["lean_name"]),
                    ty: self.expr(&t["type"]),
                    num_indices: t["numIndices"].as_u64().unwrap(),
                    is_rec: t["isRec"].as_bool().unwrap(),
                    ctors: t["ctors"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|k| Constructor {
                            name: self.name(&k["lean_name"]),
                            ty: self.expr(&k["type"]),
                            num_fields: k["numFields"].as_u64().unwrap(),
                        })
                        .collect(),
                    rec: Recursor {
                        u: r["u"].as_u64().unwrap(),
                        ty: self.expr(&r["type"]),
                        num_indices: r["numIndices"].as_u64().unwrap(),
                        num_motives: r["numMotives"].as_u64().unwrap(),
                        num_minors: r["numMinors"].as_u64().unwrap(),
                        k: r["k"].as_bool().unwrap(),
                        rules: r["rules"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|x| {
                                (
                                    (
                                        x["ctor"][0].as_u64().unwrap(),
                                        x["ctor"][1].as_u64().unwrap(),
                                    ),
                                    x["nfields"].as_u64().unwrap(),
                                    self.expr(&x["rhs"]),
                                )
                            })
                            .collect(),
                    },
                }
            })
            .collect();
        Block {
            u: c["u"].as_u64().unwrap(),
            num_params: c["numParams"].as_u64().unwrap(),
            types,
        }
    }
}

#[test]
fn vectors() {
    let text = std::fs::read_to_string(PATH).unwrap();
    let mut file: Value = serde_json::from_str(&text).unwrap();
    assert_eq!(
        file["format"].as_str().unwrap().split(';').next(),
        Some("vlean-hash test vectors v3")
    );
    let bless = std::env::var("VLEAN_BLESS").is_ok();
    let mut ctx = Ctx {
        known: BTreeMap::new(),
    };
    let mut failures = vec![];
    for c in file["cases"].as_array_mut().unwrap() {
        let name = c["name"].as_str().unwrap().to_string();
        let out = ctx.run(c);
        for (k, v) in &out {
            if let Ok(a) = serde_json::from_value::<Vec<u32>>(v.clone()) {
                if a.len() == 8 {
                    ctx.known
                        .insert(format!("{name}/{k}"), from_u32s(a.try_into().unwrap()));
                }
            }
        }
        let got = json!(out);
        if bless {
            c["expect"] = got;
        } else if c.get("expect") != Some(&got) {
            failures.push(name);
        }
    }
    if bless {
        let mut s = serde_json::to_string_pretty(&file).unwrap();
        s.push('\n');
        std::fs::write(PATH, s).unwrap();
    }
    assert!(failures.is_empty(), "vectors differ: {failures:?}");
}

#[test]
fn mdata_is_transparent_and_modes_agree_without_self_references() {
    let n = Expr::Const(ZERO, vec![]);
    let wrapped = Expr::MData(Box::new(n.clone()));
    assert_eq!(n.digest().unwrap(), wrapped.digest().unwrap());
    assert_eq!(
        n.digest().unwrap(),
        n.digest_in(Mode::BlockRelative).unwrap()
    );
}

#[test]
fn small_field_limit_is_enforced() {
    assert!(expr_bvar((1 << 30) - 1).is_ok());
    assert_eq!(
        expr_bvar(1 << 30),
        Err(HashError::SmallFieldTooLarge(1 << 30))
    );
}

#[test]
fn nat_digits_are_minimal_base_2_24() {
    assert_eq!(nat_digits("0").unwrap(), Vec::<u32>::new());
    assert_eq!(nat_digits("16777216").unwrap(), vec![0, 1]);
    assert_eq!(nat_digits("007").unwrap(), vec![7]);
    assert!(nat_digits("1e3").is_err());
}

#[test]
fn canonical_tree_shape() {
    let x: Vec<Digest> = (0..5u32).map(|i| [F::from_u32(i); 8]).collect();
    let n = |a: &Digest, b: &Digest| node(a, b);
    // 5 items: left 4, right 1; 4 items: 2 + 2; 3 items: 2 + 1.
    let expect = n(&n(&n(&x[0], &x[1]), &n(&x[2], &x[3])), &x[4]);
    assert_eq!(leaf_tree(&x), expect);
    assert_eq!(leaf_tree(&x[..3]), n(&n(&x[0], &x[1]), &x[2]));
    assert_eq!(leaf_tree(&x[..1]), x[0]);
    assert_eq!(leaf_tree(&[]), empty());
}

#[test]
fn judgment_boundary_hash_domains() {
    let variable = Expr::FVar(0, Box::new(Expr::Sort(Level::Zero)));
    let compound = Expr::App(Box::new(variable.clone()), Box::new(variable));
    assert!(compound.digest_in(Mode::Judgment).is_ok());
    for mode in [Mode::Plain, Mode::BlockRelative, Mode::Normal(&ZERO)] {
        assert_eq!(
            compound.digest_in(mode),
            Err(HashError::FreeVariableInClosedHash)
        );
    }
    assert_eq!(
        Expr::Member(0, 0, 0, vec![]).digest_in(Mode::Judgment),
        Err(HashError::MemberInJudgment)
    );
    for (kind, kl, kr) in [(0, 0, 0), (6, 0, 0), (1, 1, 0), (4, 0, 1)] {
        assert_eq!(
            judgment(kind, kl, kr, &ZERO, &ZERO),
            Err(HashError::InvalidJudgmentHeader)
        );
    }
}
