mod family;
mod order;
mod product;
mod separation;
mod shift;
mod simplify;
pub(crate) use family::target_key;

use rustc_hash::FxHashSet;
use vlean_cert::{ArrayNode, ExprNode, Id, LevelNode, RuleInstance};

use crate::digest::Digests;
use crate::{digest_field, natural, number, require, Error, Result, Stores};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Fact {
    Get(Id, u64, Id),
    LGet(Id, u64, Id),
    LInstL(Id, Id, Id),
    LInstA(Id, Id, Id),
    LInst(Id, Id, Id),
    LInstS(Id, Id, Id),
    LInstLS(Id, Id, Id),
    LInstAS(Id, Id, Id),
    LOffset(Id, Id, u64),
    LMaxS(Id, Id, Id),
    LIMaxS(Id, Id, Id),
    LLt(Id, Id),
    LFlat(Id, Id),
    LNorm(Id, Id),
    LArg(Id, Id),
    LNList(Id, u64, Id, Id, Id, u64),
    LDom(Id, Id),
    LDomN(Id, Id),
    Inst(Id, Id, u64, Id),
    Abs(Id, Id, u64, u64, Id),
    Spine(Id, Id, Id),
    Member(Id, Id, u64),
    Occurs(Id, Id, u64),
    LevelParams(Id, u64),
    LamPrefix(Id, Id, u64, Id),
    BvarApp(Id, Id, u64, u64),
    IndArgs(Id, Id, Id),
    IndApp(Id, Id, u64, Id, Id, u64),
    Concat(Id, Id, Id),
    Apps(Id, Id, Id),
    ClosePi(Id, Id, Id),
    CloseLam(Id, Id, Id),
    LocalsAfter(Id, u64),
    Contains(Id, Id, u64),
    FamilyTarget([u64; 6], u64, Id, Id, Id, u64),
    Uniform(Id, Id, Id, Id),
    Annotation(Id, Id),
    ArrayOccurs(Id, Id, u64),
    LocalAbsent(u64, Id),
    LocalArrayAbsent(u64, Id),
    LocalsArrayAbsent(Id, Id),
    CtorOf(Id, Id, u64),
    NatShift(Id, Id, u64, u64, u64, u64),
    NatPower(Id, u64, u64, Id),
    NatLogic(Id, Id, Id, u64, u64),
    NatProduct(Id, Id, Id),
    NatProductPrefix(Id, Id, u64, Id),
    NatProductInner(Id, Id, Id, u64, u64, u64),
    NatAdd(Id, Id, Id, u64, u64),
    BlockType(vlean_cert::Digest, [u64; 5]),
    PiTail(Id, u64, Id),
    LamTail(Id, u64, Id),
    ArrayReverse(Id, Id),
    ScopeClear(Id, Id),
    TemplateAbsent(Id, u64, u64, vlean_cert::Digest),
    Zero(Id),
    Pos(Id),
    /// `whnf_core` leaves `e` unchanged by its head and `reduce_nat(e)` reads no argument.
    Shape(Id),
}

#[derive(Default)]
pub(crate) struct Structural {
    facts: FxHashSet<Fact>,
    telescopes: FxHashSet<(Id, u64)>,
}

pub(crate) fn conclusion(row: &RuleInstance) -> Option<Fact> {
    use Fact::*;
    let n = |name| number(&row.fields, name);
    let fact = match row.rule.as_str() {
        "get-last" | "get-prev" => Get(n("a"), n("i"), n("e")),
        "lget-last" | "lget-prev" => LGet(n("a"), n("i"), n("e")),
        "linstl-skip" | "linstl-zero" => LInstL(n("l"), n("us"), n("l")),
        "linstl-param" => LInstL(n("l"), n("us"), n("u")),
        "linstl-succ" | "linstl-max" | "linstl-imax" => LInstL(n("l"), n("us"), n("l_prime")),
        "linsta-nil" | "linsta-snoc" => LInstA(n("vs"), n("us"), n("vs_prime")),
        "linst-skip" => LInst(n("e"), n("us"), n("e")),
        "linst-sort" | "linst-const" | "linst-app" | "linst-lam" | "linst-pi" | "linst-let"
        | "linst-proj" => LInst(n("e"), n("us"), n("e_prime")),
        "linsts-skip" => LInstS(n("e"), n("us"), n("e")),
        "linsts-sort" | "linsts-const" | "linsts-app" | "linsts-lam" | "linsts-pi"
        | "linsts-let" | "linsts-proj" => LInstS(n("e"), n("us"), n("e_prime")),
        "linstls-skip" => LInstLS(n("l"), n("us"), n("l")),
        "linstls-param" => LInstLS(n("l"), n("us"), n("u")),
        "linstls-succ" | "linstls-max" | "linstls-imax" => LInstLS(n("l"), n("us"), n("l_prime")),
        "linstas-nil" | "linstas-snoc" => LInstAS(n("vs"), n("us"), n("vs_prime")),
        "loffset-base" => LOffset(n("l"), n("l"), 0),
        "loffset-succ" => LOffset(n("l"), n("base"), n("k").checked_add(1)?),
        "lmax-same" => LMaxS(n("a"), n("a"), n("a")),
        "lmax-zero-l" | "lmax-absorb-r" => LMaxS(n("a"), n("b"), n("b")),
        "lmax-zero-r" | "lmax-absorb-l" => LMaxS(n("a"), n("b"), n("a")),
        "lmax-explicit" | "lmax-offset" | "lmax-plain" => LMaxS(n("a"), n("b"), n("out")),
        "limax-same" => LIMaxS(n("a"), n("a"), n("a")),
        "limax-zero-r" | "limax-zero-l" | "limax-one-l" => LIMaxS(n("a"), n("b"), n("b")),
        "limax-pos" | "limax-plain" => LIMaxS(n("a"), n("b"), n("out")),
        r if r.starts_with("llt-") => LLt(n("a"), n("b")),
        "lflat-leaf" => LFlat(n("t"), n("t")),
        "lflat-l" | "lflat-r" => LFlat(n("m"), n("t")),
        "lnorm-atom" => LNorm(n("l"), n("l")),
        "lnorm-imax" | "lnorm-max" => LNorm(n("l"), n("n")),
        "lnorm-arg" => LArg(n("r"), n("x")),
        "lnlist-one" => LNList(n("r"), n("k"), n("args"), n("out"), n("x"), n("kx")),
        "lnlist-snoc" => LNList(n("r"), n("k"), n("args"), n("out"), n("x"), n("maxoff")),
        "ldom-max" => LDom(n("m"), n("args")),
        "ldom-leaf" => LDom(n("t"), n("args")),
        "ldomn-max" => LDomN(n("m"), n("args")),
        "ldomn-leaf" => LDomN(n("a"), n("args")),
        "inst-skip" => Inst(n("e"), n("s"), n("k"), n("e")),
        "inst-var" => Inst(n("e"), n("s"), n("k"), n("x")),
        "inst-app" | "inst-lam" | "inst-pi" | "inst-let" | "inst-proj" => {
            Inst(n("e"), n("s"), n("k"), n("e_prime"))
        }
        "abs-skip" | "abs-keep" => Abs(n("e"), n("s"), n("d"), n("k"), n("e")),
        "abs-hit" | "abs-app" | "abs-lam" | "abs-pi" | "abs-let" | "abs-proj" => {
            Abs(n("e"), n("s"), n("d"), n("k"), n("e_prime"))
        }
        "spine-head" => Spine(n("e"), n("e"), n("as")),
        "spine-app" => Spine(n("e"), n("h"), n("as_prime")),
        "ind-member-nil" => Member(n("c"), n("block"), 0),
        "ind-member-snoc" => Member(n("c"), n("block"), n("bit")),
        "occurs-leaf" => Occurs(n("e"), n("block"), 0),
        "occurs-const" | "occurs-app" | "occurs-lam" | "occurs-pi" | "occurs-let"
        | "occurs-proj" => Occurs(n("e"), n("block"), n("bit")),
        "lparams-nil" | "lparams-snoc" => LevelParams(n("us"), n("start")),
        "lam-prefix-nil" => LamPrefix(n("t"), n("e"), 0, n("e")),
        "lam-prefix-step" => LamPrefix(n("t"), n("e"), n("n"), n("tail")),
        "bvar-app-nil" => BvarApp(n("head"), n("head"), n("index"), 0),
        "bvar-app-snoc" => BvarApp(n("e"), n("head"), n("index"), n("n")),
        "ind-args-base" => IndArgs(n("params"), n("params"), n("block")),
        "locals-after-nil" | "locals-after-snoc" => LocalsAfter(n("xs"), n("d")),
        "annotation-leaf" | "annotation-const" => Annotation(n("e"), n("e")),
        "annotation-step" => Annotation(n("e"), n("out")),
        "array-occurs-nil" => ArrayOccurs(n("xs"), n("block"), 0),
        "array-occurs-snoc" => ArrayOccurs(n("xs"), n("block"), n("bit")),
        "local-absent" => LocalAbsent(n("d"), n("e")),
        "local-array-absent" => LocalArrayAbsent(n("d"), n("xs")),
        "locals-array-absent" => LocalsArrayAbsent(n("locals"), n("xs")),
        "ctor-parent" => CtorOf(n("k"), n("c"), n("j")),
        "block-type" => BlockType(
            vlean_hash::to_u32s(&block_type_address(row).ok()?),
            ["u", "params", "count", "i", "c"].map(n),
        ),
        "pi-tail-nil" => PiTail(n("t"), 0, n("t")),
        "pi-tail-step" => PiTail(n("t"), n("n"), n("tail")),
        "lam-tail-nil" => LamTail(n("t"), 0, n("t")),
        "lam-tail-step" => LamTail(n("t"), n("n"), n("tail")),
        "reverse-nil" => ArrayReverse(n("xs"), n("xs")),
        "reverse-snoc" => ArrayReverse(n("xs"), n("out")),
        "scope-clear" => ScopeClear(n("e"), n("hidden")),
        "template-absent-nil" | "template-absent-step" => TemplateAbsent(
            n("templates"),
            n("nparams"),
            if row.rule == "template-absent-step" {
                n("i") + 1
            } else {
                0
            },
            vlean_hash::to_u32s(&digest_field(&row.fields, "D").ok()?),
        ),
        "nat-product-complete" | "nat-product-small" => NatProduct(n("a"), n("b"), n("v")),
        "nat-product-start" | "nat-product-step" => {
            NatProductPrefix(n("a"), n("b"), n("i"), n("v"))
        }
        "nat-product-inner-start" => NatProductInner(n("b"), n("u"), n("v"), n("da"), 0, 0),
        "nat-product-inner-step" => {
            NatProductInner(n("b"), n("u"), n("v"), n("da"), n("j") + 1, n("next"))
        }
        "nat-logic-nil" | "nat-logic-step" => NatLogic(
            n("a"),
            n("b"),
            n("v"),
            n("kind"),
            if row.rule == "nat-logic-nil" {
                0
            } else {
                n("i") + 1
            },
        ),
        "nat-shift-nil" => NatShift(n("a"), n("v"), n("q"), n("s"), n("dir"), 0),
        "nat-shift-left" | "nat-shift-right" => NatShift(
            n("a"),
            n("v"),
            n("q"),
            n("s"),
            u64::from(row.rule == "nat-shift-right"),
            n("i") + 1,
        ),
        "nat-power-zero" => NatPower(n("a"), 0, 0, n("v")),
        "nat-power-odd" | "nat-power-even" => NatPower(n("a"), n("lo"), n("hi"), n("v")),
        "nat-add-nil" => NatAdd(n("a"), n("b"), n("sum"), 0, 0),
        "nat-add-snoc" => NatAdd(n("a"), n("b"), n("sum"), n("i") + 1, n("next")),
        r if r.starts_with("uniform-") => Uniform(n("e"), n("block"), n("params"), n("levels")),
        "contains-nil" => Contains(n("xs"), n("x"), 0),
        "contains-snoc" => Contains(n("xs"), n("x"), n("bit")),
        "concat-nil" => Concat(n("a"), n("b"), n("a")),
        "concat-snoc" => Concat(n("a"), n("b"), n("out")),
        "apps-nil" => Apps(n("f"), n("xs"), n("f")),
        "apps-snoc" => Apps(n("f"), n("xs"), n("out")),
        "close-pi-nil" => ClosePi(n("e"), n("xs"), n("e")),
        "close-pi-snoc" => ClosePi(n("e"), n("xs"), n("out")),
        "close-lam-nil" => CloseLam(n("e"), n("xs"), n("e")),
        "close-lam-snoc" => CloseLam(n("e"), n("xs"), n("out")),
        "ind-args-snoc" => IndArgs(n("args"), n("params"), n("block")),
        "ind-app" => IndApp(
            n("e"),
            n("block"),
            n("i"),
            n("levels"),
            n("params"),
            n("nidx"),
        ),
        "lz-zero" | "lz-max" | "lz-imax" => Zero(n("l")),
        "shape-const" | "shape-other" => Shape(n("e")),
        "lp-succ" | "lp-max-l" | "lp-max-r" | "lp-imax" => Pos(n("l")),
        _ => return None,
    };
    Some(fact)
}

fn block_type_address(row: &RuleInstance) -> Result<vlean_hash::Digest> {
    let [u, params, count] = ["u", "params", "count"].map(|key| number(&row.fields, key));
    let vlean_cert::Field::Digests(specs) = &row.fields["specs"] else {
        return Err(Error("expected member specifications".into()));
    };
    require(specs.len() as u64 == count, "block opening count mismatch")?;
    let specs = specs
        .iter()
        .copied()
        .map(crate::canonical)
        .collect::<Result<Vec<_>>>()?;
    Ok(vlean_hash::block_address_from_specs(u, params, &specs)?)
}

impl Structural {
    pub fn insert(&mut self, fact: Fact) {
        crate::dependencies::index(fact);
        self.facts.insert(fact);
    }

    pub fn index_family_target(&mut self, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
        let n = |key| number(&row.fields, key);
        let key = family::target_key(row);
        let nidx = stores.expression_arrays.get(n("indices"))?.len;
        self.insert(Fact::FamilyTarget(
            key,
            n("i"),
            n("ind_const"),
            n("motive"),
            n("rec_applied"),
            nidx,
        ));
        Ok(())
    }

    // Every recursive premise decreases a designated input id (the binder
    // array in Close, whose body grows). Cross-relation premises
    // flow from expression substitutions to level/array substitutions and from
    // substitutions to lookup and occurrence to membership, so the
    // pre-indexed rows cannot justify a cycle.
    pub fn premise(&self, fact: Fact) -> Result<()> {
        if self.facts.contains(&fact) {
            crate::dependencies::structural(fact);
            Ok(())
        } else {
            Err(Error(format!("missing structural premise {fact:?}")))
        }
    }

    fn telescope(&mut self, stores: &Stores<'_>, mut array: Id, mut depth: u64) -> Result<()> {
        let mut checked = Vec::new();
        while !self.telescopes.contains(&(array, depth)) {
            checked.push((array, depth));
            let ArrayNode::Snoc { prefix, entry } = stores.expression_arrays.get(array)?.node
            else {
                break;
            };
            require(
                matches!(stores.expressions.get(entry)?.node, ExprNode::Fvar { level, .. } if level == depth),
                "abstraction telescope has an invalid free-variable level",
            )?;
            depth = natural(depth + 1)?;
            array = prefix;
        }
        self.telescopes.extend(checked);
        Ok(())
    }

    pub fn validate(
        &mut self,
        row: &RuleInstance,
        stores: &Stores<'_>,
        hashes: &mut Digests<'_>,
    ) -> Result<()> {
        use Fact::*;
        let rule = row.rule.as_str();
        let n = |name| number(&row.fields, name);
        let expr = |name| stores.expressions.get(n(name)).map(|e| &e.node);
        let level = |name| stores.levels.get(n(name)).map(|l| &l.node);
        let level_array = |name| stores.level_arrays.get(n(name)).map(|a| &a.node);
        let array = |name| stores.expression_arrays.get(n(name)).map(|a| &a.node);
        match conclusion(row) {
            Some(Inst(_, s, _, _)) => require(
                stores.expression_arrays.get(s)?.lbr == 0,
                "instantiation substitution contains loose bound variables",
            )?,
            Some(Abs(_, s, d, _, _)) => self.telescope(stores, s, d)?,
            Some(LInst(e, _, _) | LInstS(e, _, _)) => require(
                stores.expressions.get(e)?.fvb == 0,
                "universe instantiation input has free variables",
            )?,
            _ => (),
        }
        if simplify::is_simplifying(rule) {
            return self.validate_simplifying(row, stores);
        }
        if order::is_order(rule) {
            return self.validate_order(row, stores);
        }
        let premise = |fact| self.premise(fact);
        match rule {
            "shape-const" | "shape-other" => {
                premise(Spine(n("e"), n("head"), n("args")))?;
                let len = stores.expression_arrays.get(n("args"))?.len;
                let normal = match *expr("head")? {
                    ExprNode::Const { slot, levels } if rule == "shape-const" => {
                        require(
                            slot == n("c") && levels == n("us"),
                            "shape constant fields mismatch",
                        )?;
                        let kind = &stores.slots.get(slot)?.kind;
                        let class = vlean_hash::reserved::nat_primitive_class(
                            &hashes.address(stores, slot)?,
                        );
                        let primitive = match class {
                            0 => false,
                            vlean_hash::reserved::NAT_SUCC_CLASS => len == 1,
                            _ => len == 2,
                        };
                        !primitive
                            && !matches!(
                                kind,
                                vlean_cert::SlotKind::Recursor
                                    | vlean_cert::SlotKind::QuotLift
                                    | vlean_cert::SlotKind::QuotInd
                            )
                    }
                    ExprNode::Fvar { .. }
                    | ExprNode::Sort { .. }
                    | ExprNode::Pi { .. }
                    | ExprNode::Nat { .. }
                    | ExprNode::Str { .. }
                        if rule == "shape-other" =>
                    {
                        true
                    }
                    ExprNode::Lam { .. } if rule == "shape-other" => len == 0,
                    _ => false,
                };
                require(
                    normal,
                    "shape head is not normal under whnf_core or is a primitive application",
                )?;
            }
            "local-absent" | "local-array-absent" | "locals-array-absent" => {
                self.check_local_absence(row, stores)?;
            }
            "scope-clear" => {
                let hidden = n("hidden");
                let children = match *expr("e")? {
                    ExprNode::Fvar { ty, .. } => vec![ty],
                    ExprNode::Const { slot, .. } => {
                        premise(Member(slot, hidden, 0))?;
                        vec![]
                    }
                    ExprNode::Proj {
                        structure, target, ..
                    } => {
                        premise(Member(structure, hidden, 0))?;
                        vec![target]
                    }
                    ExprNode::App { function, argument } => vec![function, argument],
                    ExprNode::Pi { domain, body } | ExprNode::Lam { domain, body } => {
                        vec![domain, body]
                    }
                    ExprNode::Let { ty, value, body } => vec![ty, value, body],
                    _ => vec![],
                };
                for child in children {
                    premise(ScopeClear(child, hidden))?;
                }
            }
            name if name.starts_with("nat-product-") => self.product(row, stores)?,
            "nat-logic-nil" | "nat-logic-step" => {
                let ids = ["a", "b", "v"].map(n);
                let [a, b, v] = ids.map(|id| nat_digits(stores, id));
                let ds = [a?, b?, v?];
                let kind = n("kind");
                require(kind <= 2, "unknown bitwise primitive")?;
                if rule == "nat-logic-step" {
                    let i = n("i");
                    let [a, b, v] = ds.map(|d| u64::from(d.get(i as usize).copied().unwrap_or(0)));
                    require(
                        [a, b, v] == ["da", "db", "dv"].map(n)
                            && v == match kind {
                                0 => a & b,
                                1 => a | b,
                                _ => a ^ b,
                            },
                        "incorrect bitwise digit",
                    )?;
                    premise(NatLogic(ids[0], ids[1], ids[2], kind, i))?;
                }
            }
            "nat-power-zero" => {
                nat_digits(stores, n("a"))?;
                require(nat_digits(stores, n("v"))? == [1], "power seed must be one")?;
            }
            "nat-power-odd" | "nat-power-even" => {
                let [lo, hi, p, q, c] = ["lo", "hi", "prev_lo", "prev_hi", "carry"].map(n);
                let odd = rule == "nat-power-odd";
                require(
                    lo < 1 << 24
                        && p < 1 << 24
                        && hi < 256
                        && q < 256
                        && c <= 1
                        && lo + hi > 0
                        && 2 * p + u64::from(odd) == lo + (c << 24)
                        && 2 * q + c == hi,
                    "invalid binary exponent prefix",
                )?;
                premise(NatPower(n("a"), p, q, n("u")))?;
                let sq = if odd { n("sq") } else { n("v") };
                premise(NatProduct(n("u"), n("u"), sq))?;
                if odd {
                    premise(NatProduct(sq, n("a"), n("v")))?;
                }
            }
            s if s.starts_with("nat-shift-") => self.shift(row, stores)?,
            "nat-add-nil" | "nat-add-snoc" => {
                let [a, b, sum] = ["a", "b", "sum"].map(n);
                let digits = [a, b, sum].map(|id| nat_digits(stores, id));
                let [left, right, result] = digits;
                let (left, right, result) = (left?, right?, result?);
                if rule == "nat-add-snoc" {
                    let (i, carry, next) = (n("i"), n("carry"), n("next"));
                    let digit = |ds: &[u32]| u64::from(ds.get(i as usize).copied().unwrap_or(0));
                    let [da, db, ds] = ["da", "db", "ds"].map(n);
                    require(
                        (da, db, ds) == (digit(left), digit(right), digit(result))
                            && carry <= 1
                            && next <= 1
                            && da + db + carry == ds + (next << vlean_hash::NAT_BASE_BITS),
                        "invalid natural addition digit or carry",
                    )?;
                    premise(NatAdd(a, b, sum, i, carry))?;
                }
            }
            "ctor-parent" => {
                use vlean_cert::SlotKind;
                let root = digest_field(&row.fields, "root")?;
                require(
                    stores.slots.get(n("c"))?.role.is_private()
                        == stores.slots.get(n("k"))?.role.is_private(),
                    "constructor and its parent have different visibility",
                )?;
                for (id, kind, role, j) in [
                    (n("c"), SlotKind::Inductive, vlean_hash::role::INDUCTIVE, 0),
                    (
                        n("k"),
                        SlotKind::Constructor,
                        vlean_hash::role::CONSTRUCTOR,
                        n("j"),
                    ),
                ] {
                    require(stores.slots.get(id)?.kind == kind, "wrong member slot kind")?;
                    require(
                        hashes.address(stores, id)?
                            == vlean_hash::member_address(&root, role, n("i"), j)?,
                        "member address does not match the constructor's claimed parent",
                    )?;
                }
            }
            "block-type" => {
                let id = n("c");
                let slot = stores.slots.get(id)?;
                let structure = block_type_address(row)?;
                let interfaces = crate::digest_field(&row.fields, "interfaces")?;
                let root = vlean_hash::inductive::bind_block(structure, interfaces);
                require(
                    slot.kind == vlean_cert::SlotKind::Inductive
                        && slot.u == n("u")
                        && n("i") < n("count")
                        && hashes.address(stores, id)?
                            == vlean_hash::member_address(
                                &root,
                                vlean_hash::role::INDUCTIVE,
                                n("i"),
                                0,
                            )?,
                    "inductive address does not match the opened block member",
                )?;
            }
            "pi-tail-nil" | "lam-tail-nil" => (),
            "reverse-nil" => require(
                *array("xs")? == ArrayNode::Nil,
                "expected empty reversal input",
            )?,
            "reverse-snoc" => {
                let [p, x, prev, out] = ["p", "x", "prev", "out"].map(n);
                require(
                    *array("xs")?
                        == (ArrayNode::Snoc {
                            prefix: p,
                            entry: x,
                        }),
                    "reversal did not take the final entry",
                )?;
                require(
                    *array("nil")? == ArrayNode::Nil
                        && *array("args")?
                            == (ArrayNode::Snoc {
                                prefix: n("nil"),
                                entry: x,
                            }),
                    "reversal requires a singleton array of the final entry",
                )?;
                premise(ArrayReverse(p, prev))?;
                premise(Concat(n("args"), prev, out))?;
            }
            "template-absent-nil" => (),
            "template-absent-step" => {
                let [templates, nparams, i, entry, tail] =
                    ["templates", "nparams", "i", "entry", "tail"].map(n);
                let target = digest_field(&row.fields, "D")?;
                let digest = digest_field(&row.fields, "entry-digest")?;
                require(
                    stores.expressions.get(tail)?.fvb == 0,
                    "free variable in a nested template digest",
                )?;
                premise(TemplateAbsent(
                    templates,
                    nparams,
                    i,
                    vlean_hash::to_u32s(&target),
                ))?;
                premise(Get(templates, i, entry))?;
                premise(LamTail(entry, nparams, tail))?;
                require(
                    hashes.expr(stores, tail)? == digest && target != digest,
                    "template already occurs in the discovered prefix",
                )?;
            }
            "pi-tail-step" | "lam-tail-step" => {
                let (count, body) = (n("n"), n("body"));
                let pi = rule == "pi-tail-step";
                let correct_body = match *expr("t")? {
                    ExprNode::Pi { body: inner, .. } => pi && inner == body,
                    ExprNode::Lam { body: inner, .. } => !pi && inner == body,
                    _ => false,
                };
                require(
                    count > 0 && correct_body,
                    "binder tail step requires the exact body of a binder and a positive count",
                )?;
                let tail = if pi { PiTail } else { LamTail };
                premise(tail(body, count - 1, n("tail")))?;
            }
            "annotation-leaf" | "annotation-const" | "annotation-step" => {
                self.validate_annotation(row, stores, hashes)?;
            }
            "array-occurs-nil" => require(
                *array("xs")? == ArrayNode::Nil,
                "expected empty occurrence array",
            )?,
            "array-occurs-snoc" => {
                let (p, e, block, head, inner) =
                    (n("p"), n("e"), n("block"), n("head"), n("inner"));
                require(
                    *array("xs")?
                        == (ArrayNode::Snoc {
                            prefix: p,
                            entry: e,
                        })
                        && head <= 1
                        && inner <= 1
                        && n("bit") == u64::from(head == 1 || inner == 1),
                    "occurrence array mismatch",
                )?;
                premise(Occurs(e, block, head))?;
                premise(ArrayOccurs(p, block, inner))?;
            }
            "uniform-plain" => premise(Occurs(n("e"), n("block"), 0))?,
            "uniform-proj" | "occurs-proj" => {
                let target = n("x");
                require(
                    matches!(expr("e")?, ExprNode::Proj { target: x, .. } if *x == target),
                    "projection occurrence target mismatch",
                )?;
                premise(if rule == "uniform-proj" {
                    Uniform(target, n("block"), n("params"), n("levels"))
                } else {
                    Occurs(target, n("block"), n("bit"))
                })?;
            }
            "uniform-target" => premise(IndApp(
                n("e"),
                n("block"),
                n("i"),
                n("levels"),
                n("params"),
                0,
            ))?,
            "uniform-app" | "uniform-lam" | "uniform-pi" | "uniform-let" => {
                let (a, b) = (n("a"), n("b"));
                let expected = match rule {
                    "uniform-app" => ExprNode::App {
                        function: a,
                        argument: b,
                    },
                    "uniform-lam" => ExprNode::Lam { domain: a, body: b },
                    "uniform-pi" => ExprNode::Pi { domain: a, body: b },
                    _ => ExprNode::Let {
                        ty: a,
                        value: n("v"),
                        body: b,
                    },
                };
                require(
                    *expr("e")? == expected,
                    "uniform occurrence expression mismatch",
                )?;
                for child in [a, b]
                    .into_iter()
                    .chain((rule == "uniform-let").then(|| n("v")))
                {
                    premise(Uniform(child, n("block"), n("params"), n("levels")))?;
                }
            }
            "contains-nil" => require(
                *array("xs")? == ArrayNode::Nil,
                "expected empty membership array",
            )?,
            "contains-snoc" => {
                let (p, x, tail, inner) = (n("p"), n("x"), n("tail"), n("inner"));
                require(
                    *array("xs")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: tail,
                        }
                        && inner <= 1
                        && n("bit") == u64::from(x == tail || inner == 1),
                    "expression membership mismatch",
                )?;
                premise(Contains(p, x, inner))?;
            }
            "locals-after-nil" => require(
                *array("xs")? == ArrayNode::Nil,
                "expected empty local array",
            )?,
            "locals-after-snoc" => {
                let (p, x, d) = (n("p"), n("x"), n("d"));
                let ExprNode::Fvar { level, .. } = *expr("x")? else {
                    return Err(Error("expected telescope local".into()));
                };
                require(
                    *array("xs")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: x,
                        }
                        && level >= d
                        && level >= stores.expression_arrays.get(p)?.fvb,
                    "local levels are out of order",
                )?;
                premise(LocalsAfter(p, d))?;
            }
            "concat-nil" => require(
                *array("b")? == ArrayNode::Nil,
                "expected empty concatenation suffix",
            )?,
            "concat-snoc" => {
                let (p, q, x) = (n("p"), n("q"), n("x"));
                require(
                    *array("b")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: x,
                        }
                        && *array("out")?
                            == ArrayNode::Snoc {
                                prefix: q,
                                entry: x,
                            },
                    "array concatenation snoc mismatch",
                )?;
                premise(Concat(n("a"), p, q))?;
            }
            "apps-nil" => require(
                *array("xs")? == ArrayNode::Nil,
                "expected empty argument array",
            )?,
            "apps-snoc" => {
                let (p, x, g) = (n("p"), n("x"), n("g"));
                require(
                    *array("xs")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: x,
                        }
                        && *expr("out")?
                            == ExprNode::App {
                                function: g,
                                argument: x,
                            },
                    "application fold mismatch",
                )?;
                premise(Apps(n("f"), p, g))?;
            }
            "close-pi-nil" | "close-lam-nil" | "close-pi-snoc" | "close-lam-snoc" => {
                let e = n("e");
                let out = if rule.ends_with("-nil") {
                    require(
                        *array("xs")? == ArrayNode::Nil,
                        "expected empty binder array",
                    )?;
                    e
                } else {
                    let (p, x, d, ty, body) = (n("p"), n("x"), n("d"), n("A"), n("body"));
                    require(
                        *array("xs")?
                            == ArrayNode::Snoc {
                                prefix: p,
                                entry: x,
                            }
                            && *expr("x")? == ExprNode::Fvar { level: d, ty }
                            && *array("nil")? == ArrayNode::Nil
                            && *array("args")?
                                == ArrayNode::Snoc {
                                    prefix: n("nil"),
                                    entry: x,
                                },
                        "telescope closing local mismatch",
                    )?;
                    premise(Abs(e, n("args"), d, 0, body))?;
                    require(
                        stores.expressions.get(body)?.fvb <= d,
                        "telescope closing left a free variable at or above the binder level",
                    )?;
                    let (wrapped, out) = (n("wrapped"), n("out"));
                    let pi = rule == "close-pi-snoc";
                    require(
                        *expr("wrapped")?
                            == if pi {
                                ExprNode::Pi { domain: ty, body }
                            } else {
                                ExprNode::Lam { domain: ty, body }
                            },
                        "telescope closing binder mismatch",
                    )?;
                    premise(if pi {
                        ClosePi(wrapped, p, out)
                    } else {
                        CloseLam(wrapped, p, out)
                    })?;
                    out
                };
                require(
                    stores.expressions.get(e)?.lbr == 0 && stores.expressions.get(out)?.lbr == 0,
                    "telescope closing has loose bound variables",
                )?;
            }
            "ind-args-base" => {}
            "ind-args-snoc" => {
                let (p, x, params, block) = (n("p"), n("x"), n("params"), n("block"));
                require(
                    *array("args")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: x,
                        },
                    "inductive argument prefix mismatch",
                )?;
                premise(IndArgs(p, params, block))?;
                premise(Occurs(x, block, 0))?;
            }
            "ind-app" => {
                let (e, head, args, params, block) =
                    (n("e"), n("head"), n("args"), n("params"), n("block"));
                let (slot, levels, i, count) = (n("c"), n("levels"), n("i"), n("nidx"));
                require(
                    *expr("head")? == ExprNode::Const { slot, levels }
                        && matches!(expr("member")?, ExprNode::Const { slot: member, .. } if *member == slot),
                    "inductive application head or universe mismatch",
                )?;
                premise(Spine(e, head, args))?;
                premise(Get(block, i, n("member")))?;
                premise(IndArgs(args, params, block))?;
                require(
                    stores.expression_arrays.get(args)?.len
                        == stores.expression_arrays.get(params)?.len + count,
                    "inductive application index arity mismatch",
                )?;
            }
            "lam-prefix-nil" | "bvar-app-nil" => {}
            "lam-prefix-step" => {
                let ExprNode::Pi { domain, body } = *expr("t")? else {
                    return Err(Error("lambda prefix requires a Pi".into()));
                };
                require(
                    n("n") > 0
                        && body == n("t_body")
                        && *expr("e")?
                            == ExprNode::Lam {
                                domain,
                                body: n("e_body"),
                            },
                    "Pi and lambda prefix disagree",
                )?;
                premise(LamPrefix(body, n("e_body"), n("n") - 1, n("tail")))?;
            }
            "bvar-app-snoc" => {
                let ExprNode::App { function, argument } = *expr("e")? else {
                    return Err(Error("bound-variable spine requires an application".into()));
                };
                require(
                    n("n") > 0
                        && function == n("f")
                        && stores.expressions.get(argument)?.node
                            == ExprNode::Bvar { index: n("index") },
                    "bound-variable spine mismatch",
                )?;
                premise(BvarApp(function, n("head"), n("index") + 1, n("n") - 1))?;
            }
            "lparams-nil" => {
                require(
                    *level_array("us")? == ArrayNode::Nil,
                    "expected an empty level array",
                )?;
            }
            "lparams-snoc" => {
                let (p, start) = (n("p"), n("start"));
                let index = start + stores.level_arrays.get(p)?.len;
                require(
                    *level_array("us")?
                        == ArrayNode::Snoc {
                            prefix: p,
                            entry: n("u"),
                        }
                        && *level("u")? == LevelNode::Param { index },
                    "level parameter array mismatch",
                )?;
                premise(LevelParams(p, start))?;
            }
            "ind-member-nil" => {
                require(
                    *array("block")? == ArrayNode::Nil,
                    "expected an empty block list",
                )?;
            }
            "ind-member-snoc" => {
                require(
                    *array("block")?
                        == ArrayNode::Snoc {
                            prefix: n("p"),
                            entry: n("entry"),
                        }
                        && matches!(expr("entry")?, ExprNode::Const { slot, .. } if *slot == n("t")),
                    "membership block cell mismatch",
                )?;
                premise(Member(n("c"), n("p"), n("inner")))?;
                require(
                    n("bit") == u64::from(n("inner") == 1 || n("c") == n("t")),
                    "incorrect block membership bit",
                )?;
            }
            "occurs-leaf" => {
                require(
                    matches!(
                        expr("e")?,
                        ExprNode::Bvar { .. }
                            | ExprNode::Fvar { .. }
                            | ExprNode::Sort { .. }
                            | ExprNode::Nat { .. }
                            | ExprNode::Str { .. }
                    ),
                    "occurrence leaf shape mismatch",
                )?;
            }
            "occurs-const" => {
                require(
                    matches!(expr("e")?, ExprNode::Const { slot, .. } if *slot == n("c")),
                    "occurrence constant slot mismatch",
                )?;
                premise(Member(n("c"), n("block"), n("bit")))?;
            }
            "occurs-app" | "occurs-lam" | "occurs-pi" | "occurs-let" => {
                let a = n("a");
                let b = n("b");
                let expected = match rule {
                    "occurs-app" => ExprNode::App {
                        function: a,
                        argument: b,
                    },
                    "occurs-lam" => ExprNode::Lam { domain: a, body: b },
                    "occurs-pi" => ExprNode::Pi { domain: a, body: b },
                    _ => ExprNode::Let {
                        ty: a,
                        value: n("v"),
                        body: b,
                    },
                };
                require(*expr("e")? == expected, "occurrence input shape mismatch")?;
                let block = n("block");
                premise(Occurs(a, block, n("left")))?;
                premise(Occurs(b, block, n("right")))?;
                let mut occurs = n("left") == 1 || n("right") == 1;
                if rule == "occurs-let" {
                    premise(Occurs(n("v"), block, n("value")))?;
                    occurs |= n("value") == 1;
                }
                require(n("bit") == u64::from(occurs), "incorrect occurrence bit")?;
            }
            "get-last" | "get-prev" | "lget-last" | "lget-prev" => {
                let is_level = rule.starts_with('l');
                let is_last = rule.ends_with("-last");
                let p = n("p");
                let i = n("i");
                let e = n("e");
                let (node, len) = if is_level {
                    (level_array("a")?, stores.level_arrays.get(p)?.len)
                } else {
                    (array("a")?, stores.expression_arrays.get(p)?.len)
                };
                let entry = if is_last { e } else { n("tail") };
                require(
                    *node == ArrayNode::Snoc { prefix: p, entry },
                    "array lookup cell mismatch",
                )?;
                if is_last {
                    require(i == len, "get-last index mismatch")?;
                } else {
                    require(i < len, "get-prev index outside the prefix")?;
                    premise(if is_level {
                        LGet(p, i, e)
                    } else {
                        Get(p, i, e)
                    })?;
                }
            }
            "linstl-param" => {
                let index = n("i");
                require(
                    *level("l")? == LevelNode::Param { index },
                    "level parameter mismatch",
                )?;
                premise(LGet(n("us"), index, n("u")))?;
            }
            "linstl-zero" | "lz-zero" => {
                require(*level("l")? == LevelNode::Zero, "expected a zero level")?;
            }
            "linstl-skip" => require(
                stores.levels.get(n("l"))?.lpb == 0,
                "level skip has parameters",
            )?,
            "linstl-succ" | "linstl-max" | "linstl-imax" => {
                let (shape, binary) = if rule.ends_with("-succ") {
                    (LevelShape::Succ, false)
                } else if rule.ends_with("-imax") {
                    (LevelShape::Imax, true)
                } else {
                    (LevelShape::Max, true)
                };
                let a = n("a");
                let ap = n("a_prime");
                let (b, bp) = if binary {
                    (n("b"), n("b_prime"))
                } else {
                    (0, 0)
                };
                require(
                    *level("l")? == shape.node(a, b),
                    "level substitution input shape mismatch",
                )?;
                require(
                    *level("l_prime")? == shape.node(ap, bp),
                    "level substitution result shape mismatch",
                )?;
                let recurse = |input, output| premise(LInstL(input, n("us"), output));
                recurse(a, ap)?;
                if binary {
                    recurse(b, bp)?;
                }
            }
            "linsta-nil" => {
                require(
                    *level_array("vs")? == ArrayNode::Nil
                        && *level_array("vs_prime")? == ArrayNode::Nil,
                    "expected empty level arrays",
                )?;
            }
            "linsta-snoc" => {
                require(
                    *level_array("vs")?
                        == ArrayNode::Snoc {
                            prefix: n("p"),
                            entry: n("u"),
                        }
                        && *level_array("vs_prime")?
                            == ArrayNode::Snoc {
                                prefix: n("p_prime"),
                                entry: n("u_prime"),
                            },
                    "universe instantiation snoc mismatch",
                )?;
                premise(LInstA(n("p"), n("us"), n("p_prime")))?;
                premise(LInstL(n("u"), n("us"), n("u_prime")))?;
            }
            "linst-skip" | "linsts-skip" => require(
                stores.expressions.get(n("e"))?.lpb == 0,
                "expression skip has parameters",
            )?,
            "linst-sort" | "linsts-sort" => {
                require(
                    *expr("e")? == ExprNode::Sort { level: n("l") }
                        && *expr("e_prime")?
                            == ExprNode::Sort {
                                level: n("l_prime"),
                            },
                    "universe instantiation sort mismatch",
                )?;
                premise(if rule == "linst-sort" {
                    LInstL(n("l"), n("us"), n("l_prime"))
                } else {
                    LInstLS(n("l"), n("us"), n("l_prime"))
                })?;
            }
            "linst-const" | "linsts-const" => {
                require(
                    *expr("e")?
                        == ExprNode::Const {
                            slot: n("c"),
                            levels: n("vs"),
                        }
                        && *expr("e_prime")?
                            == ExprNode::Const {
                                slot: n("c"),
                                levels: n("vs_prime"),
                            },
                    "universe instantiation constant mismatch",
                )?;
                premise(if rule == "linst-const" {
                    LInstA(n("vs"), n("us"), n("vs_prime"))
                } else {
                    LInstAS(n("vs"), n("us"), n("vs_prime"))
                })?;
            }
            "inst-skip" => require(
                stores.expressions.get(n("e"))?.lbr <= n("k"),
                "inst-skip exceeds cutoff",
            )?,
            "inst-var" => {
                require(
                    *expr("e")? == ExprNode::Bvar { index: n("i") },
                    "instantiation bound variable mismatch",
                )?;
                let i = n("i")
                    .checked_sub(n("k"))
                    .ok_or_else(|| Error("instantiation index below cutoff".into()))?;
                require(
                    i < stores.expression_arrays.get(n("s"))?.len,
                    "instantiation index outside substitution",
                )?;
                premise(Get(n("s"), i, n("x")))?;
            }
            "abs-skip" => require(
                stores.expressions.get(n("e"))?.fvb <= n("d"),
                "abs-skip exceeds cutoff",
            )?,
            "abs-hit" | "abs-keep" => {
                require(
                    *expr("e")?
                        == ExprNode::Fvar {
                            level: n("fv_level"),
                            ty: n("A"),
                        },
                    "abstraction free variable mismatch",
                )?;
                if rule == "abs-hit" {
                    require(
                        *expr("e_prime")?
                            == ExprNode::Bvar {
                                index: natural(n("k") + n("j"))?,
                            },
                        "abstraction bound variable mismatch",
                    )?;
                    premise(Get(n("s"), n("j"), n("e")))?;
                }
            }
            "linst-app" | "linst-lam" | "linst-pi" | "linst-let" | "inst-app" | "inst-lam"
            | "inst-pi" | "inst-let" | "abs-app" | "abs-lam" | "abs-pi" | "abs-let"
            | "inst-proj" | "abs-proj" | "linst-proj" | "linsts-app" | "linsts-lam"
            | "linsts-pi" | "linsts-let" | "linsts-proj" => {
                let (relation, shape) = rule.split_once('-').expect("compound rule name");
                let mut recurse = |input, output, binder| {
                    let input = n(input);
                    let output = n(output);
                    let fact = match relation {
                        "linst" => LInst(input, n("us"), output),
                        "linsts" => LInstS(input, n("us"), output),
                        "inst" => Inst(input, n("s"), natural(n("k") + u64::from(binder))?, output),
                        "abs" => Abs(
                            input,
                            n("s"),
                            n("d"),
                            natural(n("k") + u64::from(binder))?,
                            output,
                        ),
                        _ => unreachable!(),
                    };
                    premise(fact)?;
                    Ok((input, output))
                };
                let (input, output) = if shape == "proj" {
                    let (x, xp) = recurse("x", "x_prime", false)?;
                    let node = |target| ExprNode::Proj {
                        structure: n("c"),
                        index: n("i"),
                        target,
                    };
                    (node(x), node(xp))
                } else {
                    rebuild(shape, &mut recurse)?
                };
                require(
                    *expr("e")? == input && *expr("e_prime")? == output,
                    "expression recursion input or result shape mismatch",
                )?;
            }
            "spine-head" => require(
                !matches!(expr("e")?, ExprNode::App { .. }) && *array("as")? == ArrayNode::Nil,
                "spine-head shape mismatch",
            )?,
            "spine-app" => {
                require(
                    *expr("e")?
                        == ExprNode::App {
                            function: n("f"),
                            argument: n("a"),
                        }
                        && *array("as_prime")?
                            == ArrayNode::Snoc {
                                prefix: n("as"),
                                entry: n("a"),
                            },
                    "spine-app shape mismatch",
                )?;
                premise(Spine(n("f"), n("h"), n("as")))?;
            }
            "lp-succ" => require(
                *level("l")? == LevelNode::Succ { level: n("a") },
                "expected a successor level",
            )?,
            "lz-max" | "lp-max-l" | "lp-max-r" | "lz-imax" | "lp-imax" => {
                let a = n("a");
                let b = n("b");
                let shape = if rule.ends_with("imax") {
                    LevelShape::Imax
                } else {
                    LevelShape::Max
                };
                require(*level("l")? == shape.node(a, b), "level sign node mismatch")?;
                match rule {
                    "lz-max" => {
                        premise(Zero(a))?;
                        premise(Zero(b))?;
                    }
                    "lz-imax" => premise(Zero(b))?,
                    "lp-max-l" => premise(Pos(a))?,
                    "lp-max-r" | "lp-imax" => premise(Pos(b))?,
                    _ => unreachable!(),
                }
            }
            "digest" | "ldigest" | "ladigest" | "bldigest" => {
                let computed = match rule {
                    "digest" => hashes.expr(stores, n("e"))?,
                    "ldigest" => hashes.level(stores, n("l"))?,
                    "ladigest" => hashes.levels(stores, n("us"))?,
                    "bldigest" => hashes.block_expr(stores, n("block"), n("e"))?,
                    _ => unreachable!(),
                };
                require(
                    computed == digest_field(&row.fields, "D")?,
                    "structural digest mismatch",
                )?;
            }
            _ => return Err(Error("unsupported unranked rule".into())),
        }
        Ok(())
    }
}

pub(crate) fn nat_digits<'a>(stores: &'a Stores<'_>, id: Id) -> Result<&'a [u32]> {
    match &stores.expressions.get(id)?.node {
        ExprNode::Nat { digits } => Ok(digits),
        _ => Err(Error("expected a natural-number literal".into())),
    }
}

pub(crate) enum LevelShape {
    Succ,
    Max,
    Imax,
}

impl LevelShape {
    pub fn node(&self, a: Id, b: Id) -> LevelNode {
        match self {
            Self::Succ => LevelNode::Succ { level: a },
            Self::Max => LevelNode::Max { left: a, right: b },
            Self::Imax => LevelNode::Imax { left: a, right: b },
        }
    }
}

fn rebuild(
    shape: &str,
    child: &mut impl FnMut(&'static str, &'static str, bool) -> Result<(Id, Id)>,
) -> Result<(ExprNode, ExprNode)> {
    Ok(match shape {
        "app" => {
            let (f, fp) = child("f", "f_prime", false)?;
            let (a, ap) = child("a", "a_prime", false)?;
            (
                ExprNode::App {
                    function: f,
                    argument: a,
                },
                ExprNode::App {
                    function: fp,
                    argument: ap,
                },
            )
        }
        "lam" | "pi" => {
            let (a, ap) = child("A", "A_prime", false)?;
            let (b, bp) = child("b", "b_prime", true)?;
            let node = if shape == "lam" {
                |domain, body| ExprNode::Lam { domain, body }
            } else {
                |domain, body| ExprNode::Pi { domain, body }
            };
            (node(a, b), node(ap, bp))
        }
        "let" => {
            let (a, ap) = child("A", "A_prime", false)?;
            let (v, vp) = child("v", "v_prime", false)?;
            let (b, bp) = child("b", "b_prime", true)?;
            (
                ExprNode::Let {
                    ty: a,
                    value: v,
                    body: b,
                },
                ExprNode::Let {
                    ty: ap,
                    value: vp,
                    body: bp,
                },
            )
        }
        _ => unreachable!(),
    })
}
