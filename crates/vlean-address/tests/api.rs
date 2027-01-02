//! The public contract, checked on inputs that ship with the crate.
use std::collections::{BTreeSet, HashSet};
use vlean_address::{
    Address, Component, Digest, Error, ErrorKind, Export, InfoDigest, Kind, MemberPosition, Name,
    Nat, Preimage, ADDRESS_SCOPE, ADDRESS_VERSION, LEAN_GITHASH, LEAN_VERSION,
};
use vlean_hash as h;

const PHASE_A: &str = include_str!("../examples/PhaseA.ndjson");
const HEADER: &str = r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"}}}"#;
const USE_AXIOM: &str = "2a3d5bec1dde274222c5018607d2fb025e3d44ca2b9a623b4b91f0dc576d0fe3";
/// The scope `vleanaddr`, then address version 1 and Lean 4.36.0 in one word.
const DOMAIN: [u64; 4] = [0x766c65, 0x616e61, 0x646472, 0x0104_2400];

fn read(text: &str) -> Export {
    Export::read(text.as_bytes()).unwrap()
}

fn with_header(rows: &str) -> String {
    format!("{HEADER}\n{rows}")
}

fn name(text: &str) -> Name {
    text.parse().unwrap()
}

fn read_error(text: &str) -> Error {
    Export::read(text.as_bytes()).err().unwrap()
}

/// Hash a preimage again with the hash crate.
fn replay(preimage: &Preimage) -> Digest {
    let payload: Vec<_> = preimage
        .payload()
        .iter()
        .map(|digest| h::from_u32s(digest.to_words()))
        .collect();
    let digest = h::hash_tagged(preimage.tag(), preimage.fields(), &payload).unwrap();
    h::to_u32s(&digest).try_into().unwrap()
}

/// Both queries on a fresh resolver: the address and info digest, or the error kind.
fn query(export: &Export, text: &str) -> Result<(Address, InfoDigest), ErrorKind> {
    let name = name(text);
    let resolved = export.resolver().resolve(&name);
    let address = export.resolver().address(&name);
    match (resolved, address) {
        (Ok(resolved), Ok(address)) => {
            assert_eq!(resolved.address(), address);
            Ok((address, resolved.info_digest()))
        }
        (Err(a), Err(b)) => {
            assert_eq!(a.kind(), b.kind());
            assert_eq!(a.name(), b.name());
            Err(a.kind())
        }
        (resolved, address) => panic!("the queries disagree: {resolved:?} and {address:?}"),
    }
}

#[test]
fn the_example_address_is_pinned() {
    let export = read(PHASE_A);
    assert_eq!(export.lean_version(), LEAN_VERSION);
    assert_eq!(LEAN_GITHASH, "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9");
    let mut resolver = export.resolver();
    let theorem = name("useAxiom");
    let address = resolver.address(&theorem).unwrap();
    assert_eq!(address.to_string(), USE_AXIOM);
    assert_eq!(USE_AXIOM.parse::<Address>().unwrap(), address);
    assert_eq!(
        (ADDRESS_SCOPE, ADDRESS_VERSION, LEAN_VERSION),
        ("vleanaddr", 1, "4.36.0")
    );

    let resolved = resolver.resolve(&theorem).unwrap();
    assert_eq!(resolved.kind(), Kind::Theorem);
    assert_eq!(resolved.address(), address);
    let (address_inputs, info_inputs) = (resolved.address_preimage(), resolved.info_preimage());
    // The top-level theorem has its own domain, even though its type refers to baseP.
    assert_eq!(address_inputs.tag(), 50);
    assert_eq!(address_inputs.fields(), [DOMAIN.as_slice(), &[0]].concat());
    assert_eq!(address_inputs.payload().len(), 2);
    assert_eq!(address_inputs.payload()[0], theorem.digest());
    let dependency = resolver.resolve(&name("baseP")).unwrap();
    assert_eq!(
        dependency.address_preimage().fields(),
        address_inputs.fields()
    );
    let ty = h::expr_const(
        &h::from_u32s(dependency.address().to_words()),
        &h::level_list(&[]).unwrap(),
    );
    assert_eq!(address_inputs.payload()[1].to_words(), h::to_u32s(&ty));
    // Its info keeps its own layout and hashes the type alone.
    assert_eq!((info_inputs.tag(), info_inputs.fields()), (66, &[0][..]));
    assert_eq!(info_inputs.payload(), &address_inputs.payload()[1..]);
    assert_eq!(replay(address_inputs), address.digest());
    assert_eq!(replay(info_inputs), resolved.info_digest().digest());
    assert_eq!(address_inputs.digest(), address.digest());
    assert_eq!(info_inputs.digest(), resolved.info_digest().digest());
}

#[test]
fn the_scope_version_and_release_are_hashed() {
    let export = read(PHASE_A);
    let resolved = export.resolver().resolve(&name("useAxiom")).unwrap();
    let inputs = resolved.address_preimage();
    let payload: Vec<_> = inputs
        .payload()
        .iter()
        .map(|digest| h::from_u32s(digest.to_words()))
        .collect();
    let mut seen = HashSet::from([resolved.address().to_words()]);
    // Another scope, address version or Lean release gives another digest.
    for (word, value) in [(0, 0x766c66), (3, 0x0204_2400), (3, 0x0104_2500)] {
        let mut fields = inputs.fields().to_vec();
        fields[word] = value;
        let digest = h::hash_tagged(inputs.tag(), &fields, &payload).unwrap();
        assert!(seen.insert(h::to_u32s(&digest)));
        let error = Address::from_preimage(inputs.tag(), &fields, inputs.payload()).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidPreimage);
    }
    // Omitting the domain from the header changes the digest too.
    let unscoped = h::hash_tagged(inputs.tag(), &inputs.fields()[4..], &payload).unwrap();
    assert!(seen.insert(h::to_u32s(&unscoped)));
}

#[test]
fn address_preimages_check_the_domain_and_canonical_shape_before_hashing() {
    let export = read(PHASE_A);
    let resolved = export.resolver().resolve(&name("useAxiom")).unwrap();
    let input = resolved.address_preimage();
    let payload = input.payload();
    assert_eq!(
        Address::from_preimage(input.tag(), input.fields(), payload).unwrap(),
        resolved.address()
    );
    let mut other = payload.to_vec();
    other.swap(0, 1);
    assert_ne!(
        Address::from_preimage(input.tag(), input.fields(), &other).unwrap(),
        resolved.address()
    );
    for (tag, params, len) in [
        (50, &[][..], 2),
        (50, &[0, 0], 2),
        (50, &[0, 0, 0, 0], 2),
        (50, &[1 << 30], 2),
        (50, &[0], 1),
        (49, &[0], 2),
        (51, &[0], 2),
        (54, &[0, 0, 1], 1),
        (54, &[2, 0, 1], 1),
        (54, &[3, 0, 0], 1),
        (54, &[1, u64::MAX, 0], 1),
        (56, &[4], 1),
        (56, &[0], 2),
        (66, &[0], 1),
        (u32::MAX, &[0], 2),
    ] {
        let fields = [DOMAIN.as_slice(), params].concat();
        let error = Address::from_preimage(tag, &fields, &payload[..len]).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidPreimage, "{tag} {params:?}");
    }
}

#[test]
fn proofs_do_not_enter_a_theorem_address() {
    let expected = query(&read(PHASE_A), "useAxiom").unwrap();
    assert_eq!(expected.0.to_string(), USE_AXIOM);
    let without = |row: &str| -> String {
        assert!(PHASE_A.lines().any(|line| line == row));
        let kept: Vec<_> = PHASE_A.lines().filter(|line| *line != row).collect();
        kept.join("\n")
    };
    let proof = r#""type":1,"value":19"#;
    assert!(PHASE_A.contains(proof));

    // The statement mentions baseP; the proof mentions baseProof.
    let unchanged = [
        // Omit the proof.
        PHASE_A.replace(proof, r#""type":1"#),
        // Remove the declaration that only the proof uses.
        without(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#),
        // Use a proof with a universe that the theorem does not bind.
        PHASE_A.replace(proof, r#""type":1,"value":2"#),
    ];
    for text in unchanged {
        assert_eq!(query(&read(&text), "useAxiom"), Ok(expected));
    }

    // Remove the declaration that the statement uses.
    let text = without(r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#);
    let export = read(&text);
    assert_eq!(
        query(&export, "useAxiom"),
        Err(ErrorKind::MissingStatementDependency)
    );
    let error = export.resolver().address(&name("useAxiom")).unwrap_err();
    assert_eq!(error.name(), Some(&name("baseP")));
    assert!(error.to_string().contains("baseP"), "{error}");

    // A proof that is no expression of the export is rejected on intake.
    let error = read_error(&PHASE_A.replace(proof, r#""type":1,"value":9999"#));
    assert_eq!(error.kind(), ErrorKind::InvalidExport);
    assert_eq!(error.line(), Some(40));
    // So is a present null, and a proof of the wrong JSON type.
    for value in ["null", "false", "\"19\""] {
        let text = PHASE_A.replace(proof, &format!(r#""type":1,"value":{value}"#));
        let error = read_error(&text);
        assert_eq!((error.kind(), error.line()), (ErrorKind::Syntax, Some(40)));
    }
}

#[test]
fn a_proof_only_cycle_leaves_the_address_unchanged() {
    let expected = query(&read(PHASE_A), "useAxiom").unwrap();
    // The proof of useAxiom now mentions useAxiom itself.
    let text = PHASE_A.replace(
        r#"{"const":{"name":2,"us":[]},"ie":19}"#,
        r#"{"const":{"name":11,"us":[]},"ie":19}"#,
    );
    assert_ne!(text, PHASE_A);
    assert_eq!(query(&read(&text), "useAxiom"), Ok(expected));
}

#[test]
fn both_queries_agree_in_any_order_and_with_warm_caches() {
    let export = read(PHASE_A);
    let names: Vec<Name> = export.declarations().map(|d| d.name().clone()).collect();
    assert_eq!(names.len(), 10);
    let fresh: Vec<_> = names
        .iter()
        .map(|name| export.resolver().resolve(name).unwrap())
        .collect();
    for order in [
        names.iter().collect::<Vec<_>>(),
        names.iter().rev().collect(),
    ] {
        let mut resolver = export.resolver();
        for _ in 0..2 {
            for name in &order {
                let resolved = resolver.resolve(name).unwrap();
                let position = names.iter().position(|n| n == *name).unwrap();
                assert_eq!(resolved, fresh[position]);
                assert_eq!(resolver.address(name).unwrap(), resolved.address());
                assert_eq!(
                    replay(resolved.address_preimage()),
                    resolved.address().digest()
                );
                let info = resolved.info_digest().digest();
                assert_eq!(replay(resolved.info_preimage()), info);
                assert_eq!(&resolved.address_preimage().fields()[..4], DOMAIN);
            }
        }
    }
    let addresses: BTreeSet<_> = fresh.iter().map(|d| d.address()).collect();
    assert_eq!(addresses.len(), names.len());
}

#[test]
fn a_dependency_changes_the_addresses_that_mention_it() {
    let original = read(PHASE_A);
    // Give the axiom baseP another name.
    let renamed = read(&PHASE_A.replace(r#""str":"baseP""#, r#""str":"baseQ""#));
    let (address, info) = query(&original, "useAxiom").unwrap();
    let (new_address, new_info) = query(&renamed, "useAxiom").unwrap();
    assert_ne!(address, new_address);
    assert_ne!(info, new_info);
    // The info of an axiom omits its name, so only its address changed.
    let (base, base_info) = query(&original, "baseP").unwrap();
    let (new_base, new_base_info) = query(&renamed, "baseQ").unwrap();
    assert_ne!(base, new_base);
    assert_eq!(base_info, new_base_info);
    // Declarations that do not mention it keep both.
    assert_eq!(query(&original, "polyId"), query(&renamed, "polyId"));
}

#[test]
fn declarations_are_listed_without_hashing() {
    let export = read(PHASE_A);
    let listed: Vec<_> = export
        .declarations()
        .map(|d| (d.name().to_string(), d.kind(), d.member()))
        .collect();
    let expected = [
        ("baseP", Kind::Axiom),
        ("baseProof", Kind::Axiom),
        ("polyId", Kind::Definition),
        ("deltaId", Kind::Definition),
        ("letId", Kind::Definition),
        ("idProof", Kind::Theorem),
        ("useAxiom", Kind::Theorem),
        ("propAlias", Kind::Definition),
        ("throughDelta", Kind::Definition),
        ("throughLet", Kind::Definition),
    ];
    let expected: Vec<_> = expected
        .into_iter()
        .map(|(name, kind)| (name.to_owned(), kind, None))
        .collect();
    assert_eq!(listed, expected);
    let found = export.get(&name("polyId")).unwrap();
    assert_eq!(
        (found.name(), found.kind()),
        (&name("polyId"), Kind::Definition)
    );
    // A name of the export that declares nothing, and a name it does not have.
    assert!(export.get(&name("u")).is_none());
    assert!(export.get(&name("absent")).is_none());
}

const BLOCK: &str = r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"in":2,"str":{"pre":1,"str":"mk"}}
{"in":3,"str":{"pre":1,"str":"rec"}}
{"il":1,"succ":0}
{"ie":0,"sort":1}
{"ie":1,"const":{"name":1,"us":[]}}
{"inductive":{"types":[{"name":1,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[1],"ctors":[2],"numNested":0,"isRec":false,"isUnsafe":false}],"ctors":[{"name":2,"levelParams":[],"type":1,"induct":1,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":3,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":2,"nfields":0,"rhs":0}],"k":false,"all":[1],"isUnsafe":false}]}}
{"in":4,"str":{"pre":0,"str":"x"}}
{"axiom":{"name":4,"type":1,"levelParams":[],"isUnsafe":false}}"#;

#[test]
fn members_of_a_block_share_its_digest() {
    let export = read(&with_header(BLOCK));
    let listed: Vec<_> = export
        .declarations()
        .map(|d| (d.name().to_string(), d.kind(), d.member()))
        .collect();
    let member = |name: &str, kind, position| (name.to_owned(), kind, Some(position));
    assert_eq!(
        listed,
        [
            member("T", Kind::Inductive, MemberPosition::Inductive(0)),
            member("T.mk", Kind::Constructor, MemberPosition::Constructor(0, 0)),
            member("T.rec", Kind::Recursor, MemberPosition::Recursor(0)),
            ("x".to_owned(), Kind::Axiom, None),
        ]
    );
    let mut resolver = export.resolver();
    let mut blocks = HashSet::new();
    let mut addresses = HashSet::new();
    for (text, coordinates, info_tag) in [
        ("T", [0, 0, 0], 68),
        ("T.mk", [1, 0, 0], 69),
        ("T.rec", [2, 0, 0], 70),
    ] {
        let resolved = resolver.resolve(&name(text)).unwrap();
        let inputs = resolved.address_preimage();
        // A member address fills the header: tag 54, the prefix, then role and positions.
        assert_eq!(inputs.tag(), 54);
        assert_eq!(inputs.fields(), [DOMAIN.as_slice(), &coordinates].concat());
        assert_eq!(inputs.payload().len(), 1);
        blocks.insert(inputs.payload()[0]);
        assert_eq!(resolved.info_preimage().tag(), info_tag);
        assert_eq!(resolved.info_preimage().payload()[0], name(text).digest());
        assert_eq!(replay(inputs), resolved.address().digest());
        assert_eq!(
            replay(resolved.info_preimage()),
            resolved.info_digest().digest()
        );
        assert_eq!(resolver.address(&name(text)).unwrap(), resolved.address());
        addresses.insert(resolved.address());
    }
    assert_eq!((blocks.len(), addresses.len()), (1, 3));
    // A declaration after the block refers to the member by its address.
    assert!(resolver.address(&name("x")).is_ok());
}

#[test]
fn names_are_structural() {
    let numeric = name("A.1");
    let text = name("A.«1»");
    let single = Name::from_components([Component::Str("A.1".into())]).unwrap();
    assert_eq!(
        numeric.components(),
        [Component::from("A"), Component::Num(Nat::from(1))]
    );
    assert_eq!(
        text.components(),
        [Component::from("A"), Component::from("1")]
    );
    let all = [&numeric, &text, &single];
    for (i, a) in all.iter().enumerate() {
        assert_eq!(a.dotted(), "A.1");
        for b in &all[i + 1..] {
            assert_ne!(a, b);
            assert_ne!(a.digest(), b.digest());
        }
    }
    assert_eq!(
        all.map(|name| name.to_string()),
        ["A.1", "A.«1»", "«A.1»"].map(String::from)
    );

    // A number beyond every machine integer survives.
    let big = "A.18446744073709551617";
    let parsed = name(big);
    assert_eq!(parsed.to_string(), big);
    let number: Nat = "18446744073709551617".parse().unwrap();
    assert_eq!(parsed.components()[1], Component::Num(number.clone()));
    assert!(number > Nat::from(u64::MAX) && Nat::from(9) < Nat::from(10));
    assert_ne!(parsed, name("A.18446744073709551616"));
    for bad in ["", "-1", "+1", "01", "1.0", " 1", "١"] {
        assert_eq!(
            bad.parse::<Nat>().unwrap_err().kind(),
            ErrorKind::InvalidName
        );
    }
    assert_eq!("0".parse::<Nat>().unwrap(), Nat::from(0));

    // Names without a spelling are built from components.
    let anonymous = Name::from_components([]).unwrap();
    assert!(anonymous.components().is_empty());
    assert_eq!(
        (anonymous.to_string(), anonymous.dotted()),
        ("[anonymous]".into(), "".into())
    );
    let unspellable = Name::from_components(["a»b".into(), "".into()]).unwrap();
    assert_eq!(unspellable.components().len(), 2);
    assert_ne!(unspellable.digest(), anonymous.digest());

    // Every spellable name displays as text that reads back.
    for components in [
        vec![Component::from("Nat"), Component::from("add")],
        vec![Component::from(""), Component::from(0)],
        vec![
            Component::from("a.b"),
            Component::from("«c"),
            Component::from("007"),
        ],
        vec![Component::from(7), Component::from("x y")],
    ] {
        let built = Name::from_components(components).unwrap();
        let reread = name(&built.to_string());
        assert_eq!(reread, built);
        assert_eq!(reread.digest(), built.digest());
    }
    for bad in ["", "A.", "A..x", ".A", "«A", "«a»b", "x.00.y", "a»b"] {
        assert_eq!(
            bad.parse::<Name>().unwrap_err().kind(),
            ErrorKind::InvalidName
        );
    }

    // The digest is the one the hash crate gives the components.
    let parts = [h::NamePart::Str("A".into()), h::NamePart::Num("1".into())];
    assert_eq!(
        numeric.digest().to_words(),
        h::to_u32s(&h::name_digest(&parts).unwrap())
    );
    let mut sorted = [single.clone(), text.clone(), numeric.clone()];
    sorted.sort();
    assert_eq!(sorted.len(), HashSet::from(sorted.clone()).len());
}

#[test]
fn structural_names_select_declarations_with_one_spelling() {
    let export = read(&with_header(
        r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"num":{"pre":1,"i":18446744073709551617}}
{"in":3,"str":{"pre":1,"str":"18446744073709551617"}}
{"in":4,"str":{"pre":0,"str":"A.18446744073709551617"}}
{"ie":0,"sort":0}
{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}
{"axiom":{"name":3,"type":0,"levelParams":[],"isUnsafe":false}}
{"axiom":{"name":4,"type":0,"levelParams":[],"isUnsafe":false}}"#,
    ));
    let spellings = [
        "A.18446744073709551617",
        "A.«18446744073709551617»",
        "«A.18446744073709551617»",
    ];
    let listed: Vec<_> = export
        .declarations()
        .map(|d| d.name().to_string())
        .collect();
    assert_eq!(listed, spellings);
    let mut resolver = export.resolver();
    let mut addresses = HashSet::new();
    for (spelling, declaration) in spellings.iter().zip(export.declarations()) {
        assert_eq!(declaration.name(), &name(spelling));
        assert_eq!(declaration.name().dotted(), "A.18446744073709551617");
        assert!(addresses.insert(resolver.address(&name(spelling)).unwrap()));
    }
}

#[test]
fn addresses_are_canonical_bare_digests() {
    let address: Address = USE_AXIOM.parse().unwrap();
    assert_eq!(address.to_string(), USE_AXIOM);
    assert_eq!(address.digest().to_string(), USE_AXIOM);
    assert_eq!(format!("{address:?}"), format!("Address({USE_AXIOM})"));
    assert_eq!(Address::try_from(address.to_words()).unwrap(), address);

    // Parsing checks representation only. This is the hash v6 address of useAxiom.
    let old: Address = "2a1ab74312a6102f6cb9ccd76874fabf0a567d6901e92ccc37963c704d58767f"
        .parse()
        .unwrap();
    assert_ne!(old, address);
    for bad in [
        "",
        &format!("vleanaddr:v1:lean-4.36.0:{USE_AXIOM}"),
        &format!("0x{USE_AXIOM}"),
        &USE_AXIOM[1..],
        &USE_AXIOM.to_uppercase(),
        &format!("{USE_AXIOM}0"),
        &format!("{USE_AXIOM}\n"),
        &format!(" {}", &USE_AXIOM[1..]),
        &format!("78000001{}", &USE_AXIOM[8..]),
        &format!("ffffffff{}", &USE_AXIOM[8..]),
        &format!("{}78000001", &USE_AXIOM[..56]),
    ] {
        let error = bad.parse::<Address>().unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidAddress, "{bad}");
        assert!(error
            .to_string()
            .contains(&bad.parse::<Digest>().unwrap_err().to_string()));
    }
}

#[test]
fn digests_have_canonical_limbs() {
    const P: u32 = 2_013_265_921;
    let words = [0, 1, 2, 3, 4, 5, 6, P - 1];
    let digest = Digest::try_from(words).unwrap();
    assert_eq!(digest.to_words(), words);
    let text = "000000000000000100000002000000030000000400000005000000067800000";
    assert_eq!(digest.to_string(), format!("{text}0"));
    assert_eq!(format!("{text}0").parse::<Digest>().unwrap(), digest);
    let address = Address::try_from(words).unwrap();
    assert_eq!((address.digest(), address.to_words()), (digest, words));
    assert_eq!(address.to_string().parse::<Address>().unwrap(), address);
    let info = InfoDigest::try_from(words).unwrap();
    assert_eq!((info.digest(), info.to_words()), (digest, words));
    assert_eq!(info.to_string().parse::<InfoDigest>().unwrap(), info);
    for bad in [
        [P; 8],
        [0, 0, 0, 0, 0, 0, 0, P],
        [u32::MAX, 0, 0, 0, 0, 0, 0, 0],
    ] {
        assert_eq!(
            Address::try_from(bad).unwrap_err().kind(),
            ErrorKind::InvalidAddress
        );
        assert_eq!(
            Digest::try_from(bad).unwrap_err().kind(),
            ErrorKind::InvalidDigest
        );
        assert_eq!(
            InfoDigest::try_from(bad).unwrap_err().kind(),
            ErrorKind::InvalidDigest
        );
    }
    for bad in [
        format!("{text}1"),
        text.to_owned(),
        format!("{text}0 "),
        "x".repeat(64),
    ] {
        assert_eq!(
            bad.parse::<Digest>().unwrap_err().kind(),
            ErrorKind::InvalidDigest
        );
        assert_eq!(
            bad.parse::<InfoDigest>().unwrap_err().kind(),
            ErrorKind::InvalidDigest
        );
    }
    // Limb zero is the most significant in the order.
    let low = Digest::try_from([0, 9, 9, 9, 9, 9, 9, 9]).unwrap();
    let high = Digest::try_from([1, 0, 0, 0, 0, 0, 0, 0]).unwrap();
    assert!(low < high && low.to_string() < high.to_string());
}

#[test]
fn intake_errors_are_typed_and_located() {
    let error = read_error(&with_header(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}\n",
    ));
    assert_eq!((error.kind(), error.line()), (ErrorKind::Syntax, Some(2)));
    assert!(error.column().is_some());
    assert!(error.to_string().starts_with("line 2: "), "{error}");
    for row in [
        "not json",
        "[]",
        r#"{"in":1,"str":{"pre":0,"str":"a"},"extra":1}"#,
        r#"{"in":1}"#,
    ] {
        let error = read_error(&with_header(row));
        assert_eq!(
            (error.kind(), error.line()),
            (ErrorKind::Syntax, Some(2)),
            "{row}"
        );
    }
    // Blank lines count towards positions.
    let error = read_error(&format!("\n{HEADER}\n\n{{"));
    assert_eq!((error.kind(), error.line()), (ErrorKind::Syntax, Some(4)));

    let other_format = HEADER.replace("3.1.0", "3.0.0");
    for text in [
        other_format.as_str(),
        r#"{"in":1,"str":{"pre":0,"str":"a"}}"#,
        "",
        "\n\n",
    ] {
        assert_eq!(
            read_error(text).kind(),
            ErrorKind::UnsupportedFormat,
            "{text}"
        );
    }
    assert_eq!(read_error(&other_format).line(), Some(1));
    assert_eq!(
        read_error(&format!("{HEADER}\n{HEADER}")).kind(),
        ErrorKind::UnsupportedFormat
    );

    for header in [
        HEADER.replace("4.36.0", "4.36.1"),
        HEADER.replace("4.36.0", "4.37.0"),
        HEADER.replace("611c117b", "611c117c"),
        r#"{"meta":{"format":{"version":"3.1.0"}}}"#.to_owned(),
        r#"{"meta":{"format":{"version":"3.1.0"},"lean":{"version":"4.36.0"}}}"#.to_owned(),
    ] {
        let error = read_error(&header);
        assert_eq!(
            (error.kind(), error.line()),
            (ErrorKind::UnsupportedLean, Some(1))
        );
    }

    for (rows, line) in [
        // A name whose prefix has no row.
        (r#"{"in":2,"str":{"pre":1,"str":"a"}}"#, 2),
        // An expression that refers to a later one.
        ("{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"app\":{\"fn\":1,\"arg\":0}}", 3),
        // Two declarations with one name.
        (
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"type\":0,\"levelParams\":[],\"isUnsafe\":false}}\n{\"axiom\":{\"name\":1,\"type\":0,\"levelParams\":[],\"isUnsafe\":false}}",
            5,
        ),
    ] {
        let error = read_error(&with_header(rows));
        assert_eq!((error.kind(), error.line()), (ErrorKind::InvalidExport, Some(line)), "{rows}");
        assert!(error.to_string().starts_with(&format!("line {line}: ")), "{error}");
    }
}

/// A reader that fails after the header.
struct Failing(bool);
impl std::io::Read for Failing {
    fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
        if std::mem::replace(&mut self.0, true) {
            return Err(std::io::Error::other("the disk is gone"));
        }
        let row = format!("{HEADER}\n");
        buffer[..row.len()].copy_from_slice(row.as_bytes());
        Ok(row.len())
    }
}

#[test]
fn reader_failures_keep_their_source() {
    let error = Export::read(std::io::BufReader::new(Failing(false)))
        .err()
        .unwrap();
    assert_eq!(error.kind(), ErrorKind::Io);
    let source = std::error::Error::source(&error).unwrap();
    let source = source.downcast_ref::<std::io::Error>().unwrap();
    assert_eq!(source.to_string(), "the disk is gone");
    // Text that is not UTF-8 fails in the reader too.
    let error = Export::read([0xff, 0xfe, b'\n'].as_slice()).err().unwrap();
    assert_eq!(error.kind(), ErrorKind::Io);
}

#[test]
fn query_errors_are_typed_and_leave_the_resolver_usable() {
    let export = read(&with_header(
        r#"{"in":1,"str":{"pre":0,"str":"bad"}}
{"in":2,"str":{"pre":0,"str":"usesBad"}}
{"in":3,"str":{"pre":0,"str":"good"}}
{"in":4,"str":{"pre":0,"str":"partial"}}
{"in":5,"str":{"pre":0,"str":"loop"}}
{"in":6,"str":{"pre":0,"str":"u"}}
{"in":7,"str":{"pre":0,"str":"unbound"}}
{"il":1,"param":6}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"ie":2,"const":{"name":5,"us":[]}}
{"ie":3,"sort":1}
{"axiom":{"name":1,"type":0,"levelParams":[],"isUnsafe":true}}
{"thm":{"name":2,"type":1,"value":0,"levelParams":[]}}
{"axiom":{"name":3,"type":0,"levelParams":[],"isUnsafe":false}}
{"def":{"name":4,"type":0,"value":0,"levelParams":[],"safety":"partial","hints":"opaque"}}
{"thm":{"name":5,"type":2,"value":0,"levelParams":[]}}
{"axiom":{"name":7,"type":3,"levelParams":[],"isUnsafe":false}}"#,
    ));
    let kinds: Vec<_> = export.declarations().map(|d| d.kind()).collect();
    assert_eq!(kinds.len(), 6);
    let mut resolver = export.resolver();
    let good = resolver.address(&name("good")).unwrap();
    for _ in 0..2 {
        for (text, kind, line, about) in [
            ("bad", ErrorKind::Unaddressable, Some(14), "bad"),
            ("usesBad", ErrorKind::Unaddressable, Some(14), "bad"),
            ("partial", ErrorKind::Unaddressable, Some(17), "partial"),
            ("loop", ErrorKind::Cycle, None, "loop"),
            ("unbound", ErrorKind::InvalidExport, Some(19), "unbound"),
            ("absent", ErrorKind::UnknownName, None, "absent"),
            // A name of the export that declares nothing.
            ("u", ErrorKind::UnknownName, None, "u"),
        ] {
            let error = resolver.resolve(&name(text)).unwrap_err();
            assert_eq!(
                (error.kind(), error.line()),
                (kind, line),
                "{text}: {error}"
            );
            assert_eq!(error.name(), Some(&name(about)), "{text}");
            assert_eq!(resolver.address(&name(text)).unwrap_err().kind(), kind);
            assert_eq!(query(&export, text), Err(kind));
        }
        assert_eq!(resolver.address(&name("good")).unwrap(), good);
    }
}

#[test]
fn walks_are_iterative() {
    use std::fmt::Write;
    const N: u64 = 200_000;
    for mode in ["level", "binder", "dependency", "name"] {
        let mut data = format!("{HEADER}\n{{\"ie\":0,\"sort\":0}}\n");
        for id in 1..=N {
            let prev = id - 1;
            match mode {
                "level" => writeln!(data, r#"{{"il":{id},"succ":{prev}}}"#),
                "binder" => {
                    writeln!(
                        data,
                        r#"{{"ie":{id},"forallE":{{"type":0,"body":{prev}}}}}"#
                    )
                }
                "name" => writeln!(data, r#"{{"in":{id},"str":{{"pre":{prev},"str":"n"}}}}"#),
                _ => {
                    writeln!(data, r#"{{"in":{id},"str":{{"pre":0,"str":"d{id}"}}}}"#).unwrap();
                    if id > 1 {
                        writeln!(data, r#"{{"ie":{id},"const":{{"name":{prev},"us":[]}}}}"#)
                            .unwrap();
                    }
                    let ty = if id == 1 { 0 } else { id };
                    writeln!(
                        data,
                        r#"{{"thm":{{"name":{id},"type":{ty},"value":{ty},"levelParams":[]}}}}"#
                    )
                }
            }
            .unwrap();
        }
        let target = match mode {
            "dependency" => format!("d{N}"),
            "name" => {
                writeln!(
                    data,
                    r#"{{"axiom":{{"name":{N},"type":0,"levelParams":[],"isUnsafe":false}}}}"#
                )
                .unwrap();
                String::new()
            }
            _ => {
                if mode == "level" {
                    writeln!(data, r#"{{"ie":{N},"sort":{N}}}"#).unwrap();
                }
                writeln!(data, r#"{{"in":{N},"str":{{"pre":0,"str":"d{N}"}}}}"#).unwrap();
                writeln!(
                    data,
                    r#"{{"thm":{{"name":{N},"type":{N},"value":0,"levelParams":[]}}}}"#
                )
                .unwrap();
                format!("d{N}")
            }
        };
        let export = read(&data);
        let mut resolver = export.resolver();
        if mode == "name" {
            let deep = export.declarations().next().unwrap();
            assert_eq!(deep.name().components().len(), N as usize);
            assert!(resolver.address(deep.name()).is_ok());
        } else {
            let resolved = resolver.resolve(&name(&target)).unwrap();
            assert_eq!(
                replay(resolved.address_preimage()),
                resolved.address().digest()
            );
        }
    }
}

#[test]
fn an_export_is_shared_between_threads() {
    let export = read(PHASE_A);
    let names: Vec<Name> = export.declarations().map(|d| d.name().clone()).collect();
    let expected: Vec<_> = {
        let mut resolver = export.resolver();
        names
            .iter()
            .map(|name| resolver.address(name).unwrap())
            .collect()
    };
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let mut resolver = export.resolver();
                for (name, expected) in names.iter().zip(&expected).rev() {
                    assert_eq!(resolver.address(name).unwrap(), *expected);
                }
            });
        }
    });
    // Results outlive the resolver and the export.
    let resolved = export.resolver().resolve(&names[0]).unwrap();
    drop(export);
    assert_eq!(resolved.address(), expected[0]);
}
