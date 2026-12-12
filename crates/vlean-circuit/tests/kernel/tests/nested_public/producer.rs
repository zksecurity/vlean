//! Rows emitted from real certificates (`vlean_trace::nested_public::emit`), checked here: for
//! the nested blocks of the repository's inputs the producer's certificate is emitted through
//! [`Driven`] into [`Rows`] over a certificate that imports the constants the block reads and
//! admits the block's own at its rank through the seal's rows ([`admitted`]), and the rows replay
//! in `vlean-refcheck` and pass the AIR debugger with nothing stated. The direct-call tests emit
//! one family's functions over a certificate that imports the block's constants ([`certified`]).
use std::collections::{BTreeSet, HashMap};

use vlean_cert::ArrayNode;
use vlean_circuit::rule::nested_public::contract::DECLS;
use vlean_trace::env::{ConstKind, Declaration};
use vlean_trace::nested_public::emit::{self, Id, Sink, SourceBlock};
use vlean_trace::nested_public::{produce, Produced};

use super::*;

const NESTED_ADMISSION: &str = include_str!("../../../../../../tests/lean/NestedAdmission.ndjson");

/// The slots of the constants a certificate imports or admits, the openings of their blocks,
/// and the export's addresses of the slots it admits.
pub(crate) struct Book {
    pub(crate) slots: HashMap<u64, Id>,
    pub(crate) blocks: HashMap<u64, SourceBlock>,
    pub(crate) addresses: HashMap<Id, vlean_cert::Digest>,
}

/// The emission interface over the harness's rows: nodes are interned by [`Rows`], constants are
/// the slots of the imported certificate, blocks are opened as the import addresses them.
pub(crate) struct Driven<'r> {
    pub(crate) rows: &'r mut Rows,
    pub(crate) slots: Book,
}

impl Sink for Driven<'_> {
    fn level(&mut self, node: LevelNode) -> Id {
        match node {
            LevelNode::Zero => self.rows.zero(),
            LevelNode::Param { index } => self.rows.param(index),
            LevelNode::Succ { level } => self.rows.succ(level),
            LevelNode::Max { left, right } => self.rows.max(left, right),
            LevelNode::Imax { left, right } => self.rows.imax(left, right),
        }
    }

    fn expr(&mut self, node: ExprNode) -> Id {
        self.rows.node(node)
    }

    fn expression(&self, id: Id) -> &vlean_cert::Expression {
        self.rows.expr(id)
    }

    fn expr_array(&mut self, entries: &[Id]) -> Id {
        self.rows.exprs(entries)
    }

    fn expr_snoc(&mut self, prefix: Id, entry: Id) -> Id {
        self.rows
            .array_node(false, ArrayNode::Snoc { prefix, entry })
    }

    fn level_array(&mut self, entries: &[Id]) -> Id {
        self.rows.levels(entries)
    }

    fn slot(&mut self, name: u64) -> Id {
        self.slots.slots[&name]
    }

    fn row(&mut self, rule: &str, fields: &[(&str, u64)], rank: Option<u64>) {
        self.row_with(rule, fields, &[], rank);
    }

    fn row_with(
        &mut self,
        rule: &str,
        fields: &[(&str, u64)],
        digests: &[(&str, Field)],
        rank: Option<u64>,
    ) {
        let row = match rank {
            Some(rank) => self.rows.ranked(rule, rank, fields),
            None => self.rows.row(rule, fields),
        };
        for (name, value) in digests {
            row.fields.insert(name.to_string(), value.clone());
        }
    }

    fn rank(&mut self, slot: Id) -> u64 {
        let slots = &self.rows.certificate().slots;
        let row = slots
            .rows
            .iter()
            .find(|r| r.id(slots.providers) == Some(slot));
        row.unwrap().node.role.admission_rank().unwrap_or(0)
    }

    fn kind(&mut self, slot: Id) -> vlean_cert::SlotKind {
        let slots = &self.rows.certificate().slots;
        let row = slots
            .rows
            .iter()
            .find(|r| r.id(slots.providers) == Some(slot));
        row.unwrap().node.kind.clone()
    }

    fn source_block(&mut self, name: u64) -> SourceBlock {
        self.slots.blocks[&name].clone()
    }

    fn certificate(&self) -> &vlean_cert::Certificate {
        self.rows.certificate()
    }

    fn axiom_union(&mut self, ids: &[Id]) -> Id {
        let cert = self.rows.certificate_mut();
        let sets = &mut cert.stores.axiom_sets;
        let mut addresses = vec![];
        for id in ids {
            let set = sets.iter().find(|a| a.id == *id).unwrap();
            addresses.extend(
                set.addresses
                    .clone()
                    .unwrap()
                    .iter()
                    .map(|a| hash::from_u32s(*a)),
            );
        }
        let canonical: Vec<_> = hash::canonical_axioms(&addresses)
            .iter()
            .map(hash::to_u32s)
            .collect();
        if let Some(set) = sets
            .iter()
            .find(|a| a.addresses.as_ref() == Some(&canonical))
        {
            return set.id;
        }
        let id = sets.iter().map(|a| a.id + 1).max().unwrap_or(0);
        let digest = hash::to_u32s(&hash::axiom_set(&addresses).unwrap());
        sets.push(vlean_cert::AxiomSet {
            id,
            digest,
            addresses: Some(canonical),
        });
        id
    }

    fn address(&self, slot: Id) -> vlean_cert::Digest {
        emit::sink::import_address(self.rows.certificate(), &self.slots.addresses, slot)
    }
}

/// The producer's certificate of the nested block named `block` in the export `source`, and the
/// rows of a certificate that imports every constant its views resolve, with their slots and the
/// openings of their blocks.
pub(crate) fn certified(source: &str, block: &str) -> (Produced, Rows, Book) {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (mut env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let mut produced = None;
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested && env.name_string(types[0].name) == block {
                    produced = Some(produce(&env, &types, &ctors, &recs).unwrap());
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    let x = produced.unwrap_or_else(|| panic!("no nested block {block}"));
    let names: Vec<_> = emit::constants(&x).into_iter().map(|n| n as _).collect();
    let (cert, slots) = vlean_trace::certificate::import_only(&env, &boundary, &names).unwrap();
    let slots = slots
        .into_iter()
        .map(|(n, id)| (u64::from(n), id))
        .collect();
    let blocks = emit::source_blocks(&importer);
    let addresses = HashMap::new();
    (
        x,
        Rows::from_certificate(cert),
        Book {
            slots,
            blocks,
            addresses,
        },
    )
}

/// The rank of the admission of the block in [`admitted`] (`q`), after the span's first rank 1.
pub(crate) const Q: u64 = 2;

/// The producer's certificate of the nested block `block` of the export `source`, and the rows of
/// a certificate that imports the constants its views resolve outside the block and admits the
/// block's own constants at rank [`Q`] (their slots carry the export's names, the block's
/// addresses are the export's), with their slots and the openings of the imported blocks.
pub(crate) fn admitted(source: &str, block: &str) -> (Produced, Rows, Book) {
    use vlean_conleche::layout::shape;
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (mut env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let mut produced = None;
    for d in decls {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                let nested = types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                );
                if nested && env.name_string(types[0].name) == block {
                    produced = Some(produce(&env, &types, &ctors, &recs).unwrap());
                }
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    let x = produced.unwrap_or_else(|| panic!("no nested block {block}"));
    let sh = shape(&x.p, &x.w.sort);
    // The block's constants, with their slot kinds and universe counts.
    let mut own = vec![];
    for m in &sh.members {
        own.push((m.cv_t.clone(), SlotKind::Inductive));
        for (cv, _) in &m.ctors {
            own.push((cv.clone(), SlotKind::Constructor));
        }
    }
    for r in &sh.recs {
        own.push((r.cv_r.clone(), SlotKind::Recursor));
    }
    let names: Vec<_> = emit::constants(&x)
        .into_iter()
        .filter(|n| !own.iter().any(|(cv, _)| cv.name == *n))
        .map(|n| n as _)
        .collect();
    let (cert, slots) = vlean_trace::certificate::import_only(&env, &boundary, &names).unwrap();
    let mut slots: HashMap<u64, Id> = slots
        .into_iter()
        .map(|(n, id)| (u64::from(n), id))
        .collect();
    let mut rows = Rows::from_certificate(cert);
    let e = hash::to_u32s(&hash::axiom_set(&[]).unwrap());
    let sets = &rows.certificate().stores.axiom_sets;
    let empty = sets.iter().find(|a| a.digest == e).unwrap().id;
    let mut addresses = HashMap::new();
    for (cv, kind) in &own {
        let mut parts = vec![];
        let mut cursor = cv.name as usize;
        loop {
            match &env.names[cursor] {
                vlean_import::NameNode::Anon => break,
                vlean_import::NameNode::Str(p, s) => {
                    parts.push((true, s.clone()));
                    cursor = *p as usize;
                }
                vlean_import::NameNode::Num(p, s) => {
                    parts.push((false, s.clone()));
                    cursor = *p as usize;
                }
            }
        }
        parts.reverse();
        let digest = hash::name_digest(
            &parts
                .iter()
                .map(|(str_, s)| {
                    if *str_ {
                        hash::NamePart::Str(s.clone())
                    } else {
                        hash::NamePart::Num(s.clone())
                    }
                })
                .collect::<Vec<_>>(),
        )
        .unwrap();
        let slot = vlean_cert::Slot {
            kind: kind.clone(),
            u: cv.level_params.len() as u64,
            ty: 0,
            value: None,
            name: hash::to_u32s(&digest),
            name_components: parts
                .iter()
                .map(|(str_, s)| {
                    if *str_ {
                        vlean_cert::NameComponent::Str(s.clone())
                    } else {
                        vlean_cert::NameComponent::Num(s.clone())
                    }
                })
                .collect(),
            ax: empty,
            role: vlean_cert::SlotRole::Admitted { rank: Q },
        };
        let store = &mut rows.certificate_mut().slots;
        let seq = store.rows.iter().map(|r| r.seq + 1).max().unwrap_or(0);
        store.rows.push(vlean_cert::Row {
            seq,
            tag: 0,
            node: slot,
        });
        let id = seq * u64::from(store.providers);
        slots.insert(cv.name, id);
        let decl = importer.by_name[&(cv.name as u32)];
        addresses.insert(id, hash::to_u32s(&importer.decls[decl as usize].address));
    }
    let blocks = emit::source_blocks(&importer);
    let mut book = Book {
        slots,
        blocks,
        addresses,
    };
    // The slots' types, raw over their own universe names.
    let mut driven = Driven {
        rows: &mut rows,
        slots: book,
    };
    let types: Vec<Id> = {
        let mut cx = emit::Cx::new(&mut driven, &x, 1, Q);
        own.iter()
            .map(|(cv, _)| cx.e_in(&cv.ty, &cv.level_params))
            .collect()
    };
    book = driven.slots;
    for ((cv, _), ty) in own.iter().zip(types) {
        let id = book.slots[&cv.name];
        let store = &mut rows.certificate_mut().slots;
        let row = store
            .rows
            .iter_mut()
            .find(|r| r.id(store.providers) == Some(id))
            .unwrap();
        row.node.ty = ty;
    }
    (x, rows, book)
}

/// Emit the rows of `families` for the block of the [`admitted`] certificate `rows` (`seal` among
/// them: the block is admitted at [`Q`] after the span's first rank 1), add the interface claim of
/// rank [`Q`] after the publication rows, checked against the export's commitment, state the
/// facts no emitted row derives by hand, and return their buses.
pub(crate) fn emitted(
    x: &Produced,
    rows: &mut Rows,
    slots: Book,
    families: &[&str],
) -> BTreeSet<&'static str> {
    assert!(
        families.contains(&"seal"),
        "the block is admitted by the seal"
    );
    let name = x.p.original.members[0].former.index;
    let interfaces = slots.blocks[&name].interfaces;
    let mut driven = Driven {
        rows: &mut *rows,
        slots,
    };
    let assumed = emit::emit(&mut driven, x, 1, Q, families).unwrap();
    assert_eq!(rows.interface_claim(Q), interfaces, "the interface claim");
    let mut buses = BTreeSet::new();
    for (bus, values) in assumed {
        let decl = DECLS.iter().find(|d| d.name == bus).unwrap();
        rows.assume(decl.bus, &values);
        buses.insert(bus);
    }
    buses
}

/// The repository counterparts of the Lean nested examples.
const BLOCKS: [&str; 6] = [
    "Rose",
    "ArrayRose",
    "Layers",
    "RankedRose",
    "LeftNested",
    "ReflexiveRose",
];

/// The other nested blocks of `NestedAdmission` (`NestedAxiom` is left out: the harness does not
/// merge axiom sets).
const MORE_BLOCKS: [&str; 13] = [
    "NestedProp",
    "TwoParameters",
    "LevelZero",
    "LevelSame",
    "LevelUnit",
    "LevelAbsorb",
    "LevelOffset",
    "LevelZeroMax",
    "LevelZeroRight",
    "SiteRose",
    "LetRose",
    "SpecialRose",
    "Repeated",
];

const NESTED_APART: &str = include_str!("../../../../../../tests/lean/NestedApart.ndjson");

/// The nested blocks of the repository's other inputs. `NestedApart` selects rows between classes
/// of one container whose keys do not match.
const OTHER_INPUTS: [(&str, &str); 27] = [
    (
        include_str!("../../../../../../tests/lean/NestedConstructorNames.ndjson"),
        "T",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedShadowCapture.ndjson"),
        "CapT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT1",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedSharedFamily.ndjson"),
        "ShT2",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinA",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "TwinB",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "Outer",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedTwins.ndjson"),
        "UsesRose",
    ),
    (NESTED_APART, "ApConsts"),
    (NESTED_APART, "ApSpine"),
    (NESTED_APART, "ApHeads"),
    (NESTED_APART, "ApLengths"),
    (NESTED_APART, "ApFv1"),
    (NESTED_APART, "ApFvConst"),
    (NESTED_APART, "ApConstApp"),
    (NESTED_APART, "ApLevels"),
    (NESTED_APART, "ApAlias"),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "OptRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "IdxRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "DepRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "ParRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "DirRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedProducerShapes.ndjson"),
        "VoidRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedCoverage.ndjson"),
        "DeepRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedCoverage.ndjson"),
        "StrRose",
    ),
    (
        include_str!("../../../../../../tests/lean/NestedCoverage.ndjson"),
        "NatRose",
    ),
];

/// No fact is stated by hand: every family emits.
const STATED: &[&str] = &[];

/// The rules the repository's nested blocks reach. `OptRose` needs the annotated
/// iota rule, the stream comparisons, Pi telescopes and a wrapper around a stored
/// type alias. The direct calls below also exercise ordinary shift cases that a
/// stored bound lets the recorder skip. For unused view entries see
/// [`VIEW_REACHED`]; `occur`: the relations no emitting family reads, see
/// [`occur_rows_of_every_case_are_accepted`]). Every `header` and `generator` rule is reached
/// (`generator` with parameters in `Rose` and `TwoParameters`, an index in `RankedRose`, two
/// members in `LeftNested`, a reflexive field in `ReflexiveRose`). `level` is reached through the
/// level comparisons, equal after `simplify`, and the substitutions of `instantiateLevelParams`;
/// [`level_rows_of_generated_calls_are_accepted`] reaches the rest of `level`. `select` and
/// `apart`: no accepted certificate reaches the negations of `ParamPairLit` and `AliasPair` other
/// than `pairno-neq-form`, `pairno-neq-alias` and `aliasno-notdefn` (the first parameter pair that
/// is not `ParamPairLit` must be rigidly apart, so both images are inert: block members, families
/// or fvars), nor `pairsno-len`, `params-shortl`/`-shortr` (one container's keys have one
/// length), the `param-open-*` rules (elaborated keys are in scope), or the right `||` arms of
/// `pair` and `headsat` (no input has a proof among apart parameters). Of the families emitted
/// from the certificate's checks (`NestedProducerShapes` reaches `classOfMotiveVar`'s miss,
/// `minorsOf`'s `mot ≥ q` and `skip-index`):
/// * `classes`: `crih-skip-noargs`, `-lasthead`, `-below` (an IH binder ends in a motive applied
///   to a field) and `npc-other-kind` (a motive's major is an inductive);
/// * `iota`: `recFire`'s fallbacks (`fire-fb-*`, an auxiliary's major binder is a constant application);
/// * `walk` (`NestedProducerShapes`' `DirRose` reaches `site-fvar`, `VoidRose`
///   `container-res-empty`): `cont-let-stack` (a `let` literal needs `act = []`, so `prog = []`
///   and `hds` makes the stack flat), `u4-rec-short` (`closeTelescope` of the `nF` fields has
///   `nF` leading `Π`), the `nestCtorEntry` failures (`entry-none-*`, `container-skip`: every
///   constructor of an inductive ends in it after its parameters and fields), `mates-dup`
///   (`IndCaps.all` has no duplicate), `groupctors-cons-empty` (the members of a block share their
///   parameter count) and `fields-step-zero`/`-index` (`AbsCtorAt` passes `large = false`; the
///   seal's `ctorok` is the other reader);
/// * `seal`: `recflag-nil` and `-next` (every nested block is recursive, and in every input a
///   constructor of the first member mentions a former).
const REACHED: &[&str] = &[
    "np-apart-args-here",
    "np-apart-args-skip",
    "np-apart-at-direct",
    "np-apart-at-heads",
    "np-apart-at-spine",
    "np-apart-direct-app-const",
    "np-apart-direct-app-fvar",
    "np-apart-direct-const-app",
    "np-apart-direct-const-fvar",
    "np-apart-direct-consts",
    "np-apart-direct-fvar-app",
    "np-apart-direct-fvar-const",
    "np-apart-direct-fvars",
    "np-apart-direct-lengths",
    "np-apart-headdata",
    "np-apart-headsat-left",
    "np-apart-inert-app",
    "np-apart-inert-family",
    "np-apart-inert-fvar",
    "np-apart-key-lv",
    "np-apart-key-params",
    "np-apart-pair-left",
    "np-apart-param-rigid",
    "np-apart-params-here",
    "np-apart-params-skip",
    "np-apps-erase-app",
    "np-apps-erase-bvar",
    "np-apps-erase-const",
    "np-apps-erase-fvar",
    "np-apps-erase-lam",
    "np-apps-erase-lit",
    "np-apps-erase-pi",
    "np-apps-erase-sort",
    "np-apps-phapp-badidx",
    "np-apps-phapp-badkind",
    "np-apps-phapp-const",
    "np-apps-phapp-constn",
    "np-apps-phapp-step",
    "np-apps-phapp-zero",
    "np-apps-repapps-app-hit",
    "np-apps-repapps-app-levels",
    "np-apps-repapps-app-member",
    "np-apps-repapps-app-nophapp",
    "np-apps-repapps-bvar",
    "np-apps-repapps-const-hit",
    "np-apps-repapps-const-levels",
    "np-apps-repapps-const-member",
    "np-apps-repapps-const-nophapp",
    "np-apps-repapps-fvar",
    "np-apps-repapps-lam",
    "np-apps-repapps-let",
    "np-apps-repapps-lit",
    "np-apps-repapps-pi",
    "np-apps-repapps-sort",
    "np-apps-repconst-app",
    "np-apps-repconst-fvar",
    "np-apps-repconst-hit",
    "np-apps-repconst-miss-levels",
    "np-apps-repconst-miss-member",
    "np-apps-repf-app",
    "np-apps-repf-bvar",
    "np-apps-repf-const",
    "np-apps-repf-hit",
    "np-apps-repf-keep",
    "np-apps-repf-lam",
    "np-apps-repf-let",
    "np-apps-repf-lit",
    "np-apps-repf-pi",
    "np-apps-repf-sort",
    "np-classes-classes-done",
    "np-classes-classes-step-nil",
    "np-classes-classes-step-step",
    "np-classes-clsctors-member",
    "np-classes-clsctors-nil",
    "np-classes-clsctors-outside",
    "np-classes-cread",
    "np-classes-crih-hit",
    "np-classes-crih-nil",
    "np-classes-crih-skip-head",
    "np-classes-crih-skip-motive-low",
    "np-classes-crih-skip-motive-miss",
    "np-classes-crminor",
    "np-classes-crrecall-nil",
    "np-classes-crrecall-step",
    "np-classes-crslots-minor",
    "np-classes-crslots-motive",
    "np-classes-crslots-nil",
    "np-classes-findn-hit",
    "np-classes-findn-miss-end",
    "np-classes-findn-step",
    "np-classes-key",
    "np-classes-major-member",
    "np-classes-major-outside",
    "np-classes-memscan-hit",
    "np-classes-memscan-miss",
    "np-classes-memscan-nil",
    "np-classes-memscanall-nil",
    "np-classes-memscanall-step",
    "np-classes-motpos-minor",
    "np-classes-motpos-motive",
    "np-classes-motpos-nil",
    "np-classes-npc-ind",
    "np-classes-npc-member",
    "np-classes-pins-member",
    "np-classes-pins-outside",
    "np-classes-pinsds-nil",
    "np-classes-pinsds-step",
    "np-classes-reccls",
    "np-compare-at",
    "np-compare-cmp-pi",
    "np-compare-cmp-scalar",
    "np-compare-lam-peel",
    "np-compare-lam-stop",
    "np-compare-ls-pi",
    "np-compare-ls-refl",
    "np-compare-ls-sort",
    "np-compare-scalar-head-right",
    "np-compare-scalar-levels",
    "np-compare-scalar-wrapper-alias",
    "np-compare-stream-cmp",
    "np-compare-stream-lam",
    "np-compare-tele-last",
    "np-compare-tele-next",
    "np-generator-ctor-member",
    "np-generator-ctor-outside",
    "np-generator-ctorgenall-cons",
    "np-generator-ctorgenall-nil",
    "np-generator-fields-nil",
    "np-generator-fields-ord",
    "np-generator-fields-rec",
    "np-generator-formerty-member",
    "np-generator-formerty-outside",
    "np-generator-gen",
    "np-generator-genstep-nil",
    "np-generator-genstep-step",
    "np-generator-ihparts",
    "np-generator-ihscan-hit",
    "np-generator-ihscan-miss",
    "np-generator-ihscan-nil",
    "np-generator-major",
    "np-generator-minorihs-nil",
    "np-generator-minorihs-ord",
    "np-generator-minorihs-rec",
    "np-generator-minorslot",
    "np-generator-minorty",
    "np-generator-motivety",
    "np-generator-pre-minor",
    "np-generator-pre-motive",
    "np-generator-preall-nil",
    "np-generator-preall-step",
    "np-generator-prefind-hit",
    "np-generator-prefind-miss",
    "np-generator-recof",
    "np-generator-recofscan-miss",
    "np-generator-recofscan-nil",
    "np-generator-rectype",
    "np-generator-rule",
    "np-generator-ruleihs-nil",
    "np-generator-ruleihs-ord",
    "np-generator-ruleihs-rec",
    "np-generator-scan-hit",
    "np-generator-scan-miss-cls",
    "np-generator-scan-miss-ctor",
    "np-generator-scan-motive",
    "np-generator-scan-nil",
    "np-header-aux",
    "np-header-auxrule",
    "np-header-close",
    "np-header-cls",
    "np-header-clsctor",
    "np-header-ctor",
    "np-header-genctor",
    "np-header-hdr",
    "np-header-ih",
    "np-header-kind",
    "np-header-mem",
    "np-header-rec-aux",
    "np-header-rec-orig",
    "np-header-rule-aux",
    "np-header-rule-orig",
    "np-header-slot-minor",
    "np-header-slot-motive",
    "np-header-tbl",
    "np-header-tblbody",
    "np-infer-app",
    "np-infer-const",
    "np-infer-def-delta",
    "np-infer-def-stop",
    "np-infer-ends-pi",
    "np-infer-ends-sort",
    "np-infer-fvar",
    "np-infer-hn",
    "np-infer-hr-app",
    "np-infer-hr-beta",
    "np-infer-hr-refl",
    "np-infer-hr-trans",
    "np-infer-hr-zeta",
    "np-infer-inert-family",
    "np-infer-inert-fvar",
    "np-infer-inert-pi",
    "np-infer-inert-sort",
    "np-infer-lam",
    "np-infer-lams",
    "np-infer-lams-cons",
    "np-infer-lams-nil",
    "np-infer-let",
    "np-infer-nat",
    "np-infer-norm-def",
    "np-infer-norm-hn",
    "np-infer-nph-app",
    "np-infer-nph-bvar",
    "np-infer-nph-const",
    "np-infer-nph-fvar",
    "np-infer-nph-let",
    "np-infer-pi",
    "np-infer-rigid-family",
    "np-infer-sort",
    "np-infer-spine-cons",
    "np-infer-spine-nil",
    "np-infer-string",
    "np-iota-ann-binary",
    "np-iota-ann-levels",
    "np-iota-annl-cons",
    "np-iota-annl-nil",
    "np-iota-fire-nested",
    "np-iota-fire-plain",
    "np-iota-frame",
    "np-iota-iotaall-next",
    "np-iota-iotaall-nil",
    "np-iota-iotaall-step",
    "np-iota-lvleql-cons",
    "np-iota-lvleql-nil",
    "np-iota-minors-hit",
    "np-iota-minors-miss-before",
    "np-iota-minors-miss-index",
    "np-iota-minors-nil",
    "np-iota-minors-other",
    "np-iota-partsat-nested",
    "np-iota-partsat-plain",
    "np-iota-partsof",
    "np-iota-rule-ann",
    "np-iota-rule-levels",
    "np-level-bc-second",
    "np-level-comb-max",
    "np-level-comb-succ",
    "np-level-comb-zl",
    "np-level-comb-zr",
    "np-level-eq-id",
    "np-level-eq-leq-f",
    "np-level-eq-leq-t",
    "np-level-eq-simp",
    "np-level-eql-both-end",
    "np-level-eql-step-stop",
    "np-level-eql-step-t",
    "np-level-lconcat-nil",
    "np-level-lconcat-snoc",
    "np-level-leq-ir-im",
    "np-level-leq-ir-pl",
    "np-level-leq-maxl-f",
    "np-level-leq-maxl-t",
    "np-level-leq-pmax-f",
    "np-level-leq-pmax-t",
    "np-level-leq-pp",
    "np-level-leq-pz",
    "np-level-leq-succl",
    "np-level-leq-succr",
    "np-level-leq-zfalse",
    "np-level-leq-zmax-t",
    "np-level-leq-ztrue",
    "np-level-leqtop",
    "np-level-lvleq-id",
    "np-level-lvneqa-cons-nil",
    "np-level-lvneqa-head",
    "np-level-lvneqa-nil-cons",
    "np-level-lvneqa-tail",
    "np-level-neq-kind",
    "np-level-neq-max-l",
    "np-level-neq-succ",
    "np-level-never",
    "np-level-simp-imax-keep",
    "np-level-simp-imax-one",
    "np-level-simp-imax-rsucc",
    "np-level-simp-imax-rz",
    "np-level-simp-imax-z",
    "np-level-simp-max",
    "np-level-simp-param",
    "np-level-simp-succ",
    "np-level-simp-zero",
    "np-level-subst-hit",
    "np-level-subst-imax",
    "np-level-subst-max",
    "np-level-subst-succ",
    "np-level-subst-zero",
    "np-level-subst1-hit",
    "np-level-subst1-imax",
    "np-level-subst1-max",
    "np-level-subst1-succ",
    "np-level-subst1-zero",
    "np-level-substa-cons",
    "np-level-substa-nil",
    "np-occur-bocc-app",
    "np-occur-bocc-bvar",
    "np-occur-bocc-skip",
    "np-occur-depth-app",
    "np-occur-depth-lam",
    "np-occur-depth-leaf",
    "np-occur-depth-let",
    "np-occur-depth-pi",
    "np-occur-lbb-bound",
    "np-occur-lplow-app",
    "np-occur-lplow-bound",
    "np-occur-lplow-bvar",
    "np-occur-lplow-const",
    "np-occur-lplow-fvar",
    "np-occur-lplow-lam",
    "np-occur-lplow-let",
    "np-occur-lplow-lit",
    "np-occur-lplow-pi",
    "np-occur-lplow-proj",
    "np-occur-lplow-sort",
    "np-occur-lvlow-imax",
    "np-occur-lvlow-max",
    "np-occur-lvlow-param",
    "np-occur-lvlow-succ",
    "np-occur-lvlow-zero",
    "np-occur-lvlowa-cons",
    "np-occur-lvlowa-nil",
    "np-occur-ment-app",
    "np-occur-ment-const",
    "np-occur-ment-lam",
    "np-occur-ment-leaf",
    "np-occur-ment-let",
    "np-occur-ment-pi",
    "np-occur-neq-app-a",
    "np-occur-neq-app-f",
    "np-occur-neq-const-slot",
    "np-occur-neq-fvar-level",
    "np-occur-neq-kind",
    "np-occur-nofv-bound",
    "np-occur-occ-app",
    "np-occur-occ-bvar",
    "np-occur-occ-const",
    "np-occur-occ-fvar",
    "np-occur-occ-lam",
    "np-occur-occ-let",
    "np-occur-occ-lit",
    "np-occur-occ-pi",
    "np-occur-occ-sort",
    "np-occur-occany-end",
    "np-occur-occany-step",
    "np-occur-pdm-other",
    "np-occur-pdm-pi",
    "np-occur-pdo-pi",
    "np-occur-pdo-zero",
    "np-occur-scopea-cons",
    "np-occur-scopea-nil",
    "np-occur-wsc-app",
    "np-occur-wsc-const",
    "np-occur-wsc-fvar",
    "np-occur-wsc-pi",
    "np-occur-wsc-sort",
    "np-occur-wsca-end",
    "np-occur-wsca-step",
    "np-recursor-agree",
    "np-recursor-done",
    "np-recursor-keys-nil",
    "np-recursor-keys-step",
    "np-recursor-nested-aux",
    "np-recursor-nested-plain",
    "np-recursor-rec-fields-eq",
    "np-recursor-rec-k-eq",
    "np-recursor-rec-many-eq",
    "np-recursor-rec-outside-at",
    "np-recursor-rec-outside-eq",
    "np-recursor-rec-prop-at",
    "np-recursor-rec-prop-eq",
    "np-recursor-recsstep-next",
    "np-recursor-recsstep-nil",
    "np-recursor-recsstep-rule",
    "np-recursor-recty",
    "np-recursor-rectydom-nil",
    "np-recursor-rectydom-step",
    "np-recursor-resall-nil",
    "np-recursor-resall-step",
    "np-recursor-rule-at",
    "np-recursor-rule-eq",
    "np-recursor-shape-nil",
    "np-recursor-shape-step",
    "np-seal-adm",
    "np-seal-auxall-nil",
    "np-seal-auxall-step",
    "np-seal-certified",
    "np-seal-ctor",
    "np-seal-ctorokall-next",
    "np-seal-ctorokall-nil",
    "np-seal-ctorokall-step",
    "np-seal-member",
    "np-seal-memidx-nil",
    "np-seal-memidx-step",
    "np-seal-memokall-nil",
    "np-seal-memokall-step",
    "np-seal-ok-aux",
    "np-seal-ok-classes",
    "np-seal-ok-ctors",
    "np-seal-ok-gen",
    "np-seal-ok-header",
    "np-seal-ok-iota",
    "np-seal-ok-members",
    "np-seal-ok-recs",
    "np-seal-ok-root",
    "np-seal-ok-tables",
    "np-seal-publish-aux",
    "np-seal-publish-ctor",
    "np-seal-publish-rule",
    "np-seal-publish-type",
    "np-seal-recflag-hit",
    "np-seal-recflag-miss",
    "np-seal-seedall-member",
    "np-seal-seedall-nil",
    "np-seal-seedall-outside",
    "np-seal-spec-ctor-nil",
    "np-seal-spec-ctor-step",
    "np-seal-spec-member",
    "np-seal-spec-nil",
    "np-seal-spec-root",
    "np-select-alias",
    "np-select-aliasno-notdefn",
    "np-select-canonleaf",
    "np-select-fieldrel-leaf",
    "np-select-fieldrel-pi",
    "np-select-keymatch",
    "np-select-keymatchno-levels",
    "np-select-keymatchno-pairs",
    "np-select-pairlit-alias",
    "np-select-pairlit-eq",
    "np-select-pairno-neq-alias",
    "np-select-pairno-neq-form",
    "np-select-pairs-cons",
    "np-select-pairs-nil",
    "np-select-pairsno-at",
    "np-select-row",
    "np-select-rowcls-absent",
    "np-select-rowcls-apart",
    "np-select-rowcls-match",
    "np-select-rowcls-nil",
    "np-select-rowclsctor-hit",
    "np-select-rowclsctor-miss",
    "np-select-rowclsctor-nil",
    "np-select-rowmatch-nil",
    "np-select-rowmatch-ord",
    "np-select-rowmatch-rec",
    "np-select-rowref",
    "np-select-rowrefleaf-nil",
    "np-select-rowrefleaf-ord",
    "np-select-rowrefleaf-rec",
    "np-select-telerel-nil",
    "np-select-telerel-none",
    "np-select-telerel-some",
    "np-shift-abs1-app",
    "np-shift-abs1-hit",
    "np-shift-abs1-keep",
    "np-shift-abs1-skip",
    "np-shift-abs1-sort",
    "np-shift-abspre-range",
    "np-shift-closel-cons",
    "np-shift-closel-nil",
    "np-shift-closet-cons",
    "np-shift-closet-nil",
    "np-shift-drop-step",
    "np-shift-drop-zero",
    "np-shift-inst1-app",
    "np-shift-inst1-below",
    "np-shift-inst1-const",
    "np-shift-inst1-eq",
    "np-shift-inst1-fvar",
    "np-shift-inst1-gt",
    "np-shift-inst1-lam",
    "np-shift-inst1-let",
    "np-shift-inst1-pi",
    "np-shift-inst1-skip",
    "np-shift-inst1-sort",
    "np-shift-instl-app",
    "np-shift-instl-below",
    "np-shift-instl-const",
    "np-shift-instl-fvar",
    "np-shift-instl-fvhit",
    "np-shift-instl-lam",
    "np-shift-instl-pi",
    "np-shift-instl-skip",
    "np-shift-instl-sort",
    "np-shift-instlift-app",
    "np-shift-instlift-below",
    "np-shift-instlift-const",
    "np-shift-instlift-hit",
    "np-shift-instlift-let",
    "np-shift-instlift-pi",
    "np-shift-instlift-skip",
    "np-shift-instlift-sort",
    "np-shift-lift-app",
    "np-shift-lift-below",
    "np-shift-lift-const",
    "np-shift-lift-proj",
    "np-shift-lift-skip",
    "np-shift-lift-sort",
    "np-shift-lift-var",
    "np-shift-linst-app",
    "np-shift-linst-bvar",
    "np-shift-linst-const",
    "np-shift-linst-lam",
    "np-shift-linst-let",
    "np-shift-linst-pi",
    "np-shift-linst-skip",
    "np-shift-linst-sort",
    "np-shift-map-abspre",
    "np-shift-map-drop",
    "np-shift-map-droplift",
    "np-shift-map-fvtype-fvar",
    "np-shift-map-go-cons",
    "np-shift-map-go-nil",
    "np-shift-map-hole-go-cons",
    "np-shift-map-hole-go-nil",
    "np-shift-map-lift",
    "np-shift-map-nil",
    "np-shift-map-repf",
    "np-shift-range-app",
    "np-shift-range-hit",
    "np-shift-range-lam",
    "np-shift-range-pi",
    "np-shift-range-skip",
    "np-shift-range-zero",
    "np-tables-done",
    "np-tables-pb-nil",
    "np-tables-pb-step",
    "np-tables-proj",
    "np-tables-projall-nil",
    "np-tables-projall-step",
    "np-tables-projbody-nil",
    "np-tables-projbody-step",
    "np-tables-res-app",
    "np-tables-res-bvar",
    "np-tables-res-const",
    "np-tables-res-lam",
    "np-tables-res-let",
    "np-tables-res-nat",
    "np-tables-res-pi",
    "np-tables-res-proj",
    "np-tables-res-sort",
    "np-tables-res-str",
    "np-tables-tables-nil",
    "np-tables-tables-skip-ctors",
    "np-tables-tables-skip-index",
    "np-tables-tables-struct",
    "np-tele-bvarseq-nil",
    "np-tele-bvarseq-snoc",
    "np-tele-dropl-cons",
    "np-tele-dropl-zero",
    "np-tele-fvarseq-nil",
    "np-tele-fvarseq-snoc",
    "np-tele-instpis-nil",
    "np-tele-instpis-step",
    "np-tele-open-step",
    "np-tele-open-zero",
    "np-tele-pdw-nil",
    "np-tele-pdw-step",
    "np-tele-piall-step",
    "np-tele-piall-stop",
    "np-tele-strip-step",
    "np-tele-strip-zero",
    "np-tele-stripl-step",
    "np-tele-stripl-zero",
    "np-tele-take-cons",
    "np-tele-take-zero",
    "np-view-all-nil",
    "np-view-all-step",
    "np-view-annrole-two",
    "np-view-blk-ctor",
    "np-view-blk-former",
    "np-view-blocktype",
    "np-view-ctorlist-nil",
    "np-view-ctorlist-step",
    "np-view-gen-rec",
    "np-view-lit-nat",
    "np-view-lit-str",
    "np-view-not-defn-kind",
    "np-view-src-ctor",
    "np-view-src-defn",
    "np-view-src-ind",
    "np-view-stage-blk",
    "np-view-stage-src-family",
    "np-walk-absctor",
    "np-walk-const",
    "np-walk-cont-app-flat",
    "np-walk-cont-app-stack",
    "np-walk-cont-let-flat",
    "np-walk-container-keep",
    "np-walk-container-nil",
    "np-walk-container-res-empty",
    "np-walk-container-res-some",
    "np-walk-crest",
    "np-walk-ctornf",
    "np-walk-ctors-cons",
    "np-walk-ctors-nil",
    "np-walk-entry-ok",
    "np-walk-fields-nil",
    "np-walk-fields-step-small",
    "np-walk-fields-step-type",
    "np-walk-filterne-drop",
    "np-walk-filterne-keep",
    "np-walk-filterne-nil",
    "np-walk-frame",
    "np-walk-frame-hole",
    "np-walk-fvball-cons",
    "np-walk-fvball-nil",
    "np-walk-groupctors-cons-eq",
    "np-walk-groupctors-nil",
    "np-walk-grpcheck-nil",
    "np-walk-grpcheck-step-head",
    "np-walk-grpcheck-step-tail",
    "np-walk-grpnews-cons",
    "np-walk-grpnews-nil",
    "np-walk-hole",
    "np-walk-holes-nil",
    "np-walk-holes-step",
    "np-walk-img-frame",
    "np-walk-img-member",
    "np-walk-img-nil",
    "np-walk-img-none",
    "np-walk-instbind-nil",
    "np-walk-instbind-step",
    "np-walk-instlit",
    "np-walk-keyat",
    "np-walk-mates-keep",
    "np-walk-mates-start",
    "np-walk-notin-cons",
    "np-walk-notin-nil",
    "np-walk-pi",
    "np-walk-progscoped-cons",
    "np-walk-progscoped-nil",
    "np-walk-root",
    "np-walk-rootfuel-nil",
    "np-walk-rootfuel-step",
    "np-walk-rootloop-next",
    "np-walk-rootloop-nil",
    "np-walk-rootloop-step",
    "np-walk-roottele",
    "np-walk-rootwalk",
    "np-walk-rootwalkall-nil",
    "np-walk-rootwalkall-step",
    "np-walk-seed",
    "np-walk-seedfuel-nil",
    "np-walk-seedfuel-step",
    "np-walk-seedmap-cons",
    "np-walk-seedmap-nil",
    "np-walk-site-fvar",
    "np-walk-site-ind",
    "np-walk-site-let",
    "np-walk-site-none",
    "np-walk-site-pi",
    "np-walk-sites-nil",
    "np-walk-sites-step",
    "np-walk-tele-cons",
    "np-walk-tele-nil",
    "np-walk-u4-nil",
    "np-walk-u4-ord",
    "np-walk-u4-rec",
    "np-walk-uniform",
];

/// The rows of every family for the nested blocks of the repository's inputs that this module
/// lists (all but `NestedAxiom` and `Lean.Syntax`) replay in
/// `vlean-refcheck` and pass the AIR debugger with nothing stated ([`STATED`] is empty).
#[test]
fn emitted_rows_of_the_nested_examples_are_accepted() {
    let m = Mutations::new();
    let blocks = BLOCKS
        .into_iter()
        .chain(MORE_BLOCKS)
        .map(|b| (NESTED_ADMISSION, b))
        .chain(OTHER_INPUTS);
    let (mut reached, mut stated) = (BTreeSet::new(), BTreeSet::new());
    for (source, block) in blocks {
        let (x, mut rows, slots) = admitted(source, block);
        let before = rows.certificate().rules.len();
        stated.extend(emitted(
            &x,
            &mut rows,
            slots,
            &[
                "shift",
                "apps",
                "occur",
                "tele",
                "header",
                "infer",
                "compare",
                "level",
                "select",
                "apart",
                "classes",
                "generator",
                "recursor",
                "iota",
                "tables",
                "seal",
                "walk",
            ],
        ));
        reached.extend(
            rows.certificate().rules[before..]
                .iter()
                .filter(|r| r.rule.starts_with("np-"))
                .map(|r| r.rule.clone()),
        );
        rows.accept(&m);
    }
    assert_eq!(stated, STATED.iter().copied().collect::<BTreeSet<_>>());
    let expected: BTreeSet<String> = REACHED.iter().map(|r| r.to_string()).collect();
    assert_eq!(
        (
            reached.difference(&expected).collect::<Vec<_>>(),
            expected.difference(&reached).collect::<Vec<_>>()
        ),
        (vec![], vec![]),
        "reached but not listed, listed but not reached"
    );
}

/// The `view` rules the direct calls of [`view_rows_of_every_source_entry_are_accepted`] reach.
/// `NestedApart`'s `ApNat` reaches `src-defn`. The others need sources no input has (aliases of
/// a constant without levels: `src-alias`; axioms and opaque constants: `stage-src-stuck`),
/// literals (`lit-*`: the literal rows are reached through inference, see `NestedCoverage` in
/// [`REACHED`]), or readers (`not-*`, `annrole-*`: the classes, select and iota rows read them;
/// [`REACHED`] has `not-defn-kind`).
const VIEW_REACHED: [&str; 14] = [
    "np-view-all-nil",
    "np-view-all-step",
    "np-view-blk-ctor",
    "np-view-blk-former",
    "np-view-blocktype",
    "np-view-ctorlist-nil",
    "np-view-ctorlist-step",
    "np-view-gen-rec",
    "np-view-src-ctor",
    "np-view-src-defn",
    "np-view-src-ind",
    "np-view-src-thm",
    "np-view-stage-blk",
    "np-view-stage-src-family",
];

/// Every source entry of every nested block's views (its definitions as `NpViewDefn`, its
/// formers and stuck axioms as stages), and every block entry, emitted directly: the rows replay
/// and pass the AIR debugger with only the seal's anchor stated, and reach the `view` rules of
/// [`VIEW_REACHED`].
#[test]
fn view_rows_of_every_source_entry_are_accepted() {
    use vlean_cert::SlotKind;
    use vlean_conleche::layout::{shape, SourceEntry};
    use vlean_trace::nested_public::emit::view;
    let m = Mutations::new();
    let blocks = BLOCKS
        .into_iter()
        .chain(MORE_BLOCKS)
        .map(|b| (NESTED_ADMISSION, b))
        .chain(OTHER_INPUTS);
    let mut reached = BTreeSet::new();
    for (source, block) in blocks {
        let (x, mut rows, book) = certified(source, block);
        let before = rows.certificate().rules.len();
        let slots = &rows.certificate().slots;
        let kinds: HashMap<u64, SlotKind> = book
            .slots
            .iter()
            .map(|(&n, &id)| {
                let row = slots
                    .rows
                    .iter()
                    .find(|r| r.id(slots.providers) == Some(id));
                (n, row.unwrap().node.kind.clone())
            })
            .collect();
        let mut driven = Driven {
            rows: &mut rows,
            slots: book,
        };
        let assumed = {
            let mut cx = emit::Cx::new(&mut driven, &x, 1, 0);
            for e in &x.src.entries {
                let c = e.index();
                view::any(&mut cx, c);
                match e {
                    SourceEntry::Alias(..) | SourceEntry::Definition(..) => {
                        view::defn(&mut cx, c);
                    }
                    SourceEntry::Former(..) => view::stage(&mut cx, 0, c, 1),
                    SourceEntry::TypeOnly(..)
                        if matches!(kinds[&c], SlotKind::Axiom | SlotKind::Opaque) =>
                    {
                        view::stage(&mut cx, 0, c, 0)
                    }
                    _ => (),
                }
            }
            let sh = shape(&x.p, &x.w.sort);
            for mem in &sh.members {
                view::any(&mut cx, mem.cv_t.name);
                view::stage(&mut cx, 1, mem.cv_t.name, 1);
                for (cv, _) in &mem.ctors {
                    view::any(&mut cx, cv.name);
                }
            }
            for rec in &sh.recs {
                view::any(&mut cx, rec.cv_r.name);
            }
            cx.assumed().to_vec()
        };
        for (bus, values) in assumed {
            assert_eq!(bus, "NpAnchor", "{block}: {bus} stated");
            let decl = DECLS.iter().find(|d| d.name == bus).unwrap();
            rows.assume(decl.bus, &values);
        }
        reached.extend(
            rows.certificate().rules[before..]
                .iter()
                .filter(|r| r.rule.starts_with("np-view-"))
                .map(|r| r.rule.clone()),
        );
        rows.accept(&m);
    }
    assert_eq!(reached, VIEW_REACHED.map(String::from).into());
}

/// Emit what `drive` emits over the certificate of `block` with no fact stated by hand, require
/// the rows to be accepted, and return the nested public rules they use.
fn driven(block: &str, drive: impl FnOnce(&mut emit::Cx)) -> BTreeSet<String> {
    let m = Mutations::new();
    let (x, mut rows, slots) = certified(NESTED_ADMISSION, block);
    let before = rows.certificate().rules.len();
    let mut sink = Driven {
        rows: &mut rows,
        slots,
    };
    let assumed = {
        let mut cx = emit::Cx::new(&mut sink, &x, 1, 1);
        drive(&mut cx);
        cx.assumed().to_vec()
    };
    assert!(assumed.is_empty(), "stated: {assumed:?}");
    rows.accept(&m);
    rows.certificate().rules[before..]
        .iter()
        .filter(|r| r.rule.starts_with("np-"))
        .map(|r| r.rule.clone())
        .collect()
}

/// A raw entry and a judged term can use distinct names for the same level position.
/// Their store ids agree, but a cache hit must return the caller's own domain.
#[test]
fn shared_telescope_rows_preserve_the_callers_universe_names() {
    use vlean_conleche::expr::{bvar, pi, sort};
    use vlean_conleche::level::Level;
    use vlean_trace::nested_public::emit::tele;

    driven("Rose", |cx| {
        let judged = cx.a2()[0];
        let raw = judged + 1;
        let domain = |u| sort(Level::Param(u));
        let tel = |u| pi(domain(u), bvar(0));
        let raw_id = cx.raw_in(&[raw], |cx| {
            assert_eq!(
                tele::strip(cx, false, &tel(raw), 1),
                Some((vec![domain(raw)], bvar(0)))
            );
            cx.e(&tel(raw))
        });
        let count = cx.sink().certificate().rules.len();
        assert_eq!(cx.e(&tel(judged)), raw_id);
        assert_eq!(
            tele::strip(cx, false, &tel(judged), 1),
            Some((vec![domain(judged)], bvar(0)))
        );
        assert_eq!(cx.sink().certificate().rules.len(), count);

        let ids = [raw_id, cx.e(&domain(judged)), raw_id];
        let mut prefix = cx.ea(&[]);
        for (i, id) in ids.iter().enumerate() {
            prefix = cx.snoc(prefix, *id);
            assert_eq!(prefix, cx.ea(&ids[..=i]));
        }
    });
}

/// The `shift`, `tele` and `apps` functions, called directly over `Rose`'s certificate on small
/// terms that reach every case of their functions (most of them have no caller among the emitting
/// families yet): the rows replay and pass the AIR debugger, and every rule of the three families
/// is used.
#[test]
fn shift_tele_and_apps_rows_of_every_case_are_accepted() {
    use vlean_conleche::expr::{
        app, bvar, cnst, fvar, lam, let_e, pi, proj, sort, sort0, Expr, Literal, NatLit,
    };
    use vlean_conleche::level::Level;
    use vlean_trace::nested_public::emit::{apps, shift, tele};

    let reached = driven("Rose", |cx| {
        let rose = cx.p().original.members[0].former.index;
        let other = emit::constants(cx.x)
            .into_iter()
            .find(|c| *c != rose)
            .unwrap();
        let a2 = cx.a2().to_vec();
        let u = Level::Param(a2[a2.len() - 1]);
        let one = Level::Succ(Box::new(Level::Zero));
        let lit = Expr::Lit(Literal::NatVal(NatLit::from_u128(5)));
        let str_ = Expr::Lit(Literal::StrVal("s".into()));
        let fv = |i| fvar(i, sort0());
        // Every kind, with bound variables below, at and above the cutoffs.
        let t = lam(
            sort(u.clone()),
            pi(
                bvar(0),
                let_e(
                    bvar(1),
                    app(fv(0), bvar(5)),
                    app(
                        app(cnst(rose, vec![one.clone()]), lit.clone()),
                        proj(rose, 0, app(bvar(3), str_.clone())),
                    ),
                ),
            ),
        );
        let t1 = app(app(fv(1), fv(2)), app(fv(0), fv(6)));
        for d in [0, 1, 4] {
            shift::inst1(cx, &t, &fv(7), d);
        }
        shift::inst_l(cx, &t, &[bvar(0), fv(4)], 0);
        shift::inst_l(cx, &t, &[fv(3), bvar(1), fv(4), lam(sort0(), bvar(1))], 1);
        shift::lift(cx, &t, 2, 1);
        shift::inst_lift(cx, &t, &[bvar(0), fv(4)], 0);
        shift::drop(cx, &t, 2);
        shift::abs1(cx, &t1, 1, 0);
        shift::abs_pre(cx, 3, 0, &t1);
        let dependent = lam(
            sort0(),
            pi(bvar(0), let_e(fv(1), fv(6), proj(rose, 0, fv(2)))),
        );
        shift::abs1(cx, &dependent, 1, 0);
        shift::abs1(cx, &dependent, 8, 0);
        assert_eq!(
            shift::abs_pre_structural(cx, 4, 0, &dependent),
            shift::abs_pre(cx, 4, 0, &dependent)
        );

        // Raw over `a2` itself: the parameter at position `j` is `a2[j]`.
        let us: Vec<Level> = a2.iter().map(|_| one.clone()).collect();
        let raw = lam(
            sort0(),
            pi(
                fvar(0, sort(u.clone())),
                let_e(
                    bvar(0),
                    lit.clone(),
                    app(
                        cnst(rose, vec![u.clone(), Level::Zero]),
                        proj(rose, 0, app(bvar(0), lit.clone())),
                    ),
                ),
            ),
        );
        shift::linst(cx, &a2, &raw, &us);
        // A closed subtree is skipped as a unit. Put a live variable next to
        // each leaf or projection whose ordinary row the test also exercises.
        let c = cnst(rose, vec![one.clone()]);
        let open = app(c.clone(), bvar(0));
        shift::inst1(cx, &open, &fv(7), 0);
        shift::inst_l(cx, &open, &[fv(4)], 0);
        shift::lift(cx, &open, 2, 0);
        shift::inst_lift(cx, &open, &[fv(4)], 0);
        shift::abs1(cx, &app(c, proj(rose, 0, app(lit.clone(), fv(1)))), 1, 0);
        shift::linst(cx, &a2, &proj(rose, 0, sort(u.clone())), &us);
        let xs = [t.clone(), fv(1), bvar(0), fvar(2, sort(one.clone()))];
        let doms = [sort0(), fv(0), app(fv(1), fv(0))];
        for op in [
            shift::Op::Inst1 { v: &fv(7), d: 1 },
            shift::Op::Lift { n: 2, c: 1 },
            shift::Op::LiftJ { n: 2 },
            shift::Op::Drop { n: 1 },
            shift::Op::DropLift { n: 1, m: 2, c: 0 },
            shift::Op::AbsPre { n: 2, c: 0 },
            shift::Op::RepF { f: &doms },
            shift::Op::FvType,
            shift::Op::InstLift { vs: &doms, d: 0 },
            shift::Op::Erase,
        ] {
            shift::map(cx, op, &xs);
        }
        shift::map(
            cx,
            shift::Op::LInst { ps: &a2, us: &us },
            std::slice::from_ref(&raw),
        );
        // `grpHoles 3` over types whose free variables are below the holes.
        shift::map(cx, shift::Op::Hole { hi: 3 }, &doms);
        shift::close(cx, false, &doms, 0, &t1);
        shift::close(cx, true, &doms, 1, &t1);

        let ids: Vec<_> = xs.iter().map(|x| cx.e(x)).collect();
        for m in [0, 2, 4, 6] {
            tele::take(cx, &ids, m);
            tele::drop_l(cx, &ids, m);
        }
        let tel = pi(sort0(), pi(bvar(0), lam(bvar(1), bvar(0))));
        assert!(tele::strip(cx, false, &tel, 2).is_some());
        assert!(tele::strip(cx, true, &tel, 0).is_some());
        assert!(tele::strip(cx, true, &lam(sort0(), lam(bvar(0), bvar(1))), 2).is_some());
        tele::pi_all(cx, &tel);
        assert!(tele::open(cx, &tel, 2, 5).is_some());
        assert!(tele::inst_pis(cx, &[fv(3), fv(4)], &tel).is_some());
        assert!(tele::pi_doms_with(cx, &[fv(3), fv(4)], &tel).is_some());
        tele::bvar_seq(cx, 3, 5);
        tele::fvar_seq(cx, 3, 2);

        let f = [fv(9), bvar(0)];
        apps::rep_f(cx, &t, &f);
        apps::rep_f(cx, &t1, &f);
        apps::erase(cx, &t);
        let names = [cnst(rose, vec![])];
        let us = vec![u.clone()];
        let (b, n) = (3, 2);
        let hole = |c, us: Vec<Level>| app(app(cnst(c, us), fv(b)), fv(b + 1));
        let body = lam(
            hole(rose, us.clone()),
            pi(
                hole(rose, vec![one.clone()]),
                let_e(
                    hole(other, us.clone()),
                    app(app(cnst(rose, us.clone()), fv(b + 4)), bvar(0)),
                    proj(
                        rose,
                        0,
                        app(
                            app(lam(sort0(), bvar(0)), fv(b)),
                            app(cnst(rose, us.clone()), lit.clone()),
                        ),
                    ),
                ),
            ),
        );
        apps::rep_apps(cx, &body, &names, &us, b, n);
        apps::rep_apps(cx, &cnst(rose, us.clone()), &names, &us, b, 0);
        apps::rep_apps(cx, &cnst(rose, vec![]), &names, &us, b, 0);
        apps::rep_apps(cx, &cnst(other, us.clone()), &names, &us, b, 0);
        apps::rep_apps(cx, &app(fv(b), sort0()), &names, &us, b, 0);
        apps::rep_apps(cx, &app(app(fv(0), fv(b)), fv(b + 1)), &names, &us, b, n);
        let names2 = [cnst(other, vec![]), cnst(rose, vec![])];
        let rc = app(
            app(cnst(rose, us.clone()), cnst(other, us.clone())),
            lam(
                cnst(rose, vec![]),
                pi(cnst(rose, vec![one.clone()]), proj(rose, 0, bvar(0))),
            ),
        );
        apps::rep_const(cx, &rc, &names2, &us, &[fv(1)]);
        apps::rep_const(cx, &rc, &names2, &us, &[fv(1), fv(2)]);
        apps::rep_const(cx, &let_e(fv(0), str_, sort0()), &names, &us, &[]);
        apps::rep_const(cx, &cnst(other, us.clone()), &names, &us, &[]);
    });
    let families = [
        super::np_shift::COVERED,
        super::np_tele::COVERED,
        super::np_apps::COVERED,
    ];
    let missing: Vec<_> = families
        .concat()
        .into_iter()
        .filter(|r| !reached.contains(*r))
        .collect();
    assert!(missing.is_empty(), "not reached: {missing:?}");
}

/// The `occur` rules no honest row reaches: `hasLooseBVarB`'s leaf arms after its first test
/// `bvarB e ≤ i`, which every leaf but `bvar` passes (`bvarB = 0`).
const OCCUR_DEAD: [&str; 4] = [
    "np-occur-bocc-const",
    "np-occur-bocc-fvar",
    "np-occur-bocc-lit",
    "np-occur-bocc-sort",
];

/// The `occur` functions, called directly over `Rose`'s certificate on small terms that reach
/// every case of their functions (the certificate's terms are interned, so the real blocks reach
/// few `NpNeq` rules): the rows replay and pass the AIR debugger with no fact stated by hand, and
/// every `occur` rule but [`OCCUR_DEAD`] is used.
#[test]
fn occur_rows_of_every_case_are_accepted() {
    use vlean_conleche::expr::{
        app, bvar, cnst, fvar, lam, let_e, pi, proj, sort, sort0, Expr, Literal, NatLit,
    };
    use vlean_conleche::level::{imax, max, succ, Level};
    use vlean_trace::nested_public::emit::occur;

    let reached = driven("Rose", |cx| {
        let rose = cx.p().original.members[0].former.index;
        let other = emit::constants(cx.x)
            .into_iter()
            .find(|c| *c != rose)
            .unwrap();
        let a2 = cx.a2().to_vec();
        let top = a2.len() as u64;
        let u = Level::Param(a2[a2.len() - 1]);
        let one = succ(Level::Zero);
        let nat = |n| Expr::Lit(Literal::NatVal(NatLit::from_u128(n)));
        let str_ = |s: &str| Expr::Lit(Literal::StrVal(s.into()));
        let fv = |i| fvar(i, sort0());
        // Every kind, with loose bound variables, free variables inside and outside `[1, 3)`, and
        // constants inside and outside the name list.
        let t = lam(
            sort(u.clone()),
            pi(
                bvar(0),
                let_e(
                    bvar(1),
                    app(fv(0), bvar(5)),
                    app(
                        app(cnst(rose, vec![one.clone()]), app(fv(2), nat(5))),
                        proj(rose, 0, app(bvar(3), str_("s"))),
                    ),
                ),
            ),
        );
        let names = [cnst(rose, vec![])];
        let others = [cnst(other, vec![])];
        for ns in [&names, &others] {
            occur::occ(cx, &t, ns, 1, 3);
            occur::occ_any(cx, &[fv(0), sort0(), t.clone()], ns, 1, 3, 0);
            occur::ment(cx, &t, ns);
            occur::ment(cx, &fvar(0, cnst(rose, vec![])), ns);
            occur::ment(cx, &proj(other, 0, cnst(rose, vec![])), ns);
            let doms = pi(fv(0), pi(cnst(rose, vec![]), sort0()));
            occur::pi_dom_ment(cx, &doms, ns);
            for n in [0, 1, 3] {
                occur::pi_doms_occ(cx, &doms, ns, 0, 1, n);
            }
        }
        for i in [0, 1, 2, 3, 4, 9] {
            occur::b_occ(cx, &t, i);
        }
        occur::depth(cx, &t);
        // Scoped terms: every free variable below the scope, its type scoped at its index.
        let s = app(
            fvar(2, fvar(1, sort0())),
            lam(
                sort(u.clone()),
                let_e(bvar(0), nat(1), proj(rose, 0, cnst(rose, vec![]))),
            ),
        );
        occur::wsc(cx, &s, 3);
        occur::wsc_a(cx, &[s.clone(), pi(fv(0), bvar(0)), str_("s")], 4, 0);
        // Level parameters inside `[0, top)`, every level and term kind.
        let l = imax(max(u.clone(), succ(Level::Zero)), u.clone());
        let lp = lam(
            fvar(0, sort(l.clone())),
            pi(
                cnst(rose, vec![u.clone(), l.clone()]),
                let_e(
                    bvar(0),
                    nat(2),
                    app(bvar(1), proj(rose, 0, cnst(rose, vec![]))),
                ),
            ),
        );
        occur::lp_in_structural(cx, &lp, 0, top);
        occur::lp_in(cx, &fv(0), 0, top);
        occur::lp_in(cx, &str_("s"), 0, top);
        occur::lv_in_a(cx, &[], 0, top);
        // Closed terms without free variables.
        let c = lam(
            sort(u.clone()),
            pi(
                bvar(0),
                let_e(
                    bvar(1),
                    nat(3),
                    app(cnst(rose, vec![]), proj(rose, 0, app(bvar(2), str_("s")))),
                ),
            ),
        );
        occur::lbb_structural(cx, &c, 0);
        occur::lbb_structural(cx, &fv(1), 0);
        occur::no_fv_structural(cx, &c);
        occur::no_fv(cx, &sort0());
        occur::lbb(cx, &c, 0);
        occur::lbb(cx, &fv(1), 0);
        occur::lbb(cx, &t, 6);
        occur::no_fv(cx, &c);
        occur::scope_a(cx, &[c.clone(), fv(1), sort0()], 2, 0);
        // `NpNeq`: one pair per false case of `Expr.decEq` and `Literal.decEq`.
        let a = |x| app(fv(0), x);
        let pairs = [
            (bvar(0), sort0()),
            (nat(1), str_("s")),
            (bvar(0), bvar(1)),
            (fv(0), fv(1)),
            (fvar(0, sort0()), fvar(0, sort(one.clone()))),
            (sort(u.clone()), sort(one.clone())),
            (cnst(rose, vec![]), cnst(other, vec![])),
            (cnst(rose, vec![u.clone()]), cnst(rose, vec![one.clone()])),
            (app(fv(0), fv(1)), app(fv(1), fv(1))),
            (a(fv(1)), a(fv(2))),
            (lam(fv(0), bvar(0)), lam(fv(1), bvar(0))),
            (lam(fv(0), bvar(0)), lam(fv(0), bvar(1))),
            (pi(fv(0), bvar(0)), pi(fv(1), bvar(0))),
            (pi(fv(0), bvar(0)), pi(fv(0), bvar(1))),
            (let_e(fv(0), fv(1), bvar(0)), let_e(fv(2), fv(1), bvar(0))),
            (let_e(fv(0), fv(1), bvar(0)), let_e(fv(0), fv(2), bvar(0))),
            (let_e(fv(0), fv(1), bvar(0)), let_e(fv(0), fv(1), bvar(1))),
            (nat(5), nat(6)),
            (str_("s"), str_("t")),
            (proj(rose, 0, fv(0)), proj(other, 0, fv(0))),
            (proj(rose, 0, fv(0)), proj(rose, 1, fv(0))),
            (proj(rose, 0, fv(0)), proj(rose, 0, fv(1))),
        ];
        for (x, y) in &pairs {
            occur::neq(cx, x, y);
        }
    });
    let missing: Vec<_> = super::np_occur::COVERED
        .iter()
        .filter(|r| !reached.contains(**r) && !OCCUR_DEAD.contains(r))
        .collect();
    assert!(missing.is_empty(), "not reached: {missing:?}");
    let dead: Vec<_> = OCCUR_DEAD
        .iter()
        .filter(|r| reached.contains(**r))
        .collect();
    assert!(dead.is_empty(), "reached: {dead:?}");
}

/// A deterministic generator of small judged levels over the universe names `ns`.
struct Levels(u64);

impl Levels {
    fn next(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn level(&mut self, ns: &[u64], depth: u32) -> Level {
        use vlean_conleche::level::{imax, max, param, succ, Level as L};
        let pick = if depth == 0 {
            self.next(2)
        } else {
            self.next(7)
        };
        match pick {
            0 => L::Zero,
            1 => param(ns[self.next(ns.len() as u64) as usize]),
            2 => succ(self.level(ns, depth - 1)),
            3 => max(self.level(ns, depth - 1), self.level(ns, depth - 1)),
            4 => {
                // `imax _ (param p)`: `imaxRules`' `byCases` arms.
                let p = param(ns[self.next(ns.len() as u64) as usize]);
                imax(self.level(ns, depth - 1), p)
            }
            _ => imax(self.level(ns, depth - 1), self.level(ns, depth - 1)),
        }
    }
}

type Level = vlean_conleche::level::Level;

/// The number of `level` rules: the generated calls reach each.
const LEVEL_RULES: usize = 85;

/// The `level` rows of generated calls (`isEquiv`, `leqCore` at small fuel, structural
/// disequality, substitution, `isEquivList`, `lvlEq`) over the universe names of `TwoParameters`
/// replay in `vlean-refcheck` and pass the AIR debugger with no fact stated by hand, and reach
/// every `level` rule.
#[test]
fn level_rows_of_generated_calls_are_accepted() {
    use emit::level as lv;
    use vlean_conleche::expr as ce;
    let m = Mutations::new();
    let (x, mut rows, slots) = certified(NESTED_ADMISSION, "TwoParameters");
    let before = rows.certificate().rules.len();
    let c = x.p.original.members[0].former.index;
    {
        let mut driven = Driven {
            rows: &mut rows,
            slots,
        };
        let mut cx = emit::Cx::new(&mut driven, &x, 1, 1);
        let ns = cx.a2().to_vec();
        let mut g = Levels(0x9e37_79b9_7f4a_7c15);
        for _ in 0..200 {
            let (a, b) = (g.level(&ns, 3), g.level(&ns, 3));
            lv::cl_eq(&mut cx, &a, &b);
            lv::cl_eq(&mut cx, &a, &a);
            for f in 0..4 {
                for d in -1..=1 {
                    lv::cl_leq(&mut cx, f, &a, &b, d);
                    lv::cl_leq(&mut cx, f, &a, &a, d);
                }
            }
            if a != b {
                use vlean_conleche::level::max;
                lv::cl_neq(&mut cx, &a, &b);
                lv::cl_neq(
                    &mut cx,
                    &max(a.clone(), a.clone()),
                    &max(a.clone(), b.clone()),
                );
                lv::lv_neq_a(&mut cx, &[a.clone(), b.clone()], &[a.clone(), a.clone()]);
                lv::lv_neq_a(&mut cx, std::slice::from_ref(&a), &[b.clone(), a.clone()]);
            }
            lv::lv_neq_a(&mut cx, &[], std::slice::from_ref(&a));
            lv::lv_neq_a(&mut cx, std::slice::from_ref(&a), &[]);
            lv::cl_eq_l(&mut cx, &[a.clone(), b.clone()], &[b.clone(), a.clone()]);
            lv::cl_eq_l(&mut cx, std::slice::from_ref(&a), &[a.clone(), b.clone()]);
            lv::cl_eq_l(&mut cx, &[a.clone(), b.clone()], std::slice::from_ref(&a));
            lv::cl_never(&mut cx, &a);
            // Positional substitution of a level over the names `ns` by fewer images than names.
            let us: Vec<Id> = [&b, &a].map(|u| cx.l(u)).to_vec();
            lv::l_subst_a(&mut cx, &ns, &[a.clone(), b.clone()], &us);
            // `lvlEq` on terms whose levels are equivalent.
            let s = vlean_conleche::level::simplify(&a);
            let (sa, ss) = (ce::sort(a.clone()), ce::sort(s.clone()));
            let pairs = [
                (sa.clone(), ss.clone()),
                (ce::cnst(c, vec![a.clone()]), ce::cnst(c, vec![s.clone()])),
                (
                    ce::app(sa.clone(), sa.clone()),
                    ce::app(ss.clone(), ss.clone()),
                ),
                (
                    ce::lam(sa.clone(), sa.clone()),
                    ce::lam(ss.clone(), ss.clone()),
                ),
                (
                    ce::pi(sa.clone(), sa.clone()),
                    ce::pi(ss.clone(), ss.clone()),
                ),
                (
                    ce::let_e(sa.clone(), sa.clone(), sa.clone()),
                    ce::let_e(ss.clone(), ss.clone(), ss.clone()),
                ),
                (ce::proj(c, 0, sa.clone()), ce::proj(c, 0, ss.clone())),
            ];
            for (y, z) in pairs {
                if ce::lvl_eq(&y, &z) {
                    lv::lvl_eq(&mut cx, &y, &z);
                }
            }
        }
        assert!(cx.assumed().is_empty());
    }
    let reached: BTreeSet<String> = rows.certificate().rules[before..]
        .iter()
        .filter(|r| r.rule.starts_with("np-level-"))
        .map(|r| r.rule.clone())
        .collect();
    rows.accept(&m);
    assert_eq!(reached.len(), LEVEL_RULES, "{reached:?}");
}
