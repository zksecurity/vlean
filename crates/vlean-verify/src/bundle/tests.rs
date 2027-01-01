use super::*;
use crate::{wire::Preimage, Export};

/// The theorem `t.N` with these permitted axioms.
fn statement(n: usize, axioms: AxiomSet) -> Statement {
    let prefix = h::name_str(&h::name_anon(), "t").unwrap();
    let name = Hex::from(h::name_num(&prefix, &n.to_string()).unwrap());
    let ty = Hex::from(h::expr_sort(&h::level_zero()));
    let decl = [
        Preimage(h::tag::ADDR_THM, vec![0], vec![name, ty]),
        Preimage(h::tag::INFO_THM, vec![0], vec![ty]),
    ];
    let (address, info) = interface(&decl).unwrap();
    Statement {
        name: format!("t.{n}"),
        decl,
        entry: Entry {
            address,
            info,
            axioms,
        },
    }
}

fn node(assumed: &[usize], stated: &[usize]) -> Result<Node> {
    let mut assumptions: Vec<_> = assumed
        .iter()
        .map(|&n| statement(n, AxiomSet::ALL).entry)
        .collect();
    assumptions.sort_by_key(|entry| entry.address);
    let statements: Vec<_> = stated
        .iter()
        .map(|&n| statement(n, AxiomSet::ALL))
        .collect();
    Node::new(0, "codec", &assumptions, &statements, b"proof")
}

fn error<T>(result: Result<T>) -> String {
    format!("{:#}", result.err().expect("an error"))
}

#[test]
fn standard_axioms_have_the_addresses_of_an_export() -> Result<()> {
    let export = include_str!("../../../../tests/lean/StandardAxioms.ndjson");
    let export = Export::read(export.as_bytes())?;
    let mut index = crate::DeclarationIndex::new(&export);
    for (name, address) in STANDARD_AXIOMS {
        let found = index.hash(&name.parse()?)?.address;
        assert_eq!(found, Hex::from(h::from_u32s(address)), "{name}");
    }
    Ok(())
}

#[test]
fn axiom_sets_have_one_spelling() -> Result<()> {
    assert_eq!("none".parse::<AxiomSet>()?, AxiomSet::NONE);
    let set: AxiomSet = "propext,Classical.choice".parse()?;
    assert_eq!(set.to_string(), "Classical.choice,propext");
    assert_eq!(AxiomSet::from_addresses(&set.addresses())?, set);
    assert!(set.is_subset(AxiomSet::ALL) && !AxiomSet::ALL.is_subset(set));
    for wrong in ["", "propext,", "propext,propext", "sorryAx", "none,propext"] {
        assert!(wrong.parse::<AxiomSet>().is_err(), "{wrong:?}");
    }
    let mut addresses = AxiomSet::ALL.addresses();
    addresses.swap(0, 1);
    assert!(error(AxiomSet::from_addresses(&addresses)).contains("ascending"));
    assert!(error(AxiomSet::from_addresses(&[Hex::empty()])).contains("not a standard axiom"));
    assert!(AxiomSet::from_bits(8).is_none());
    Ok(())
}

#[test]
fn roots_follow_the_canonical_tree() {
    let entries: Vec<_> = (0..5).map(|n| statement(n, AxiomSet::NONE).entry).collect();
    let leaf = |n: usize| entries[n].leaf();
    let four = h::node(&h::node(&leaf(0), &leaf(1)), &h::node(&leaf(2), &leaf(3)));
    let five = h::node(&four, &leaf(4));
    let one = Roots::new(&[], [entries[0]]);
    assert_eq!((one.before, one.after), (Hex::empty(), leaf(0).into()));
    let roots = Roots::new(&entries, [entries[1], entries[0]]);
    assert_eq!(roots.before, h::node(&h::empty(), &five).into());
    assert_eq!(roots.after, h::node(&leaf(1), &leaf(0)).into());
}

#[test]
fn a_file_is_read_as_it_was_written() -> Result<()> {
    // A diamond: 2 and 3 rest on 1, and 4 on both of them.
    let nodes = vec![
        node(&[], &[0, 1])?,
        node(&[1], &[2])?,
        node(&[1], &[3])?,
        node(&[2, 3], &[4])?,
    ];
    let text = Bundle::new(nodes)?.write();
    let read = Bundle::read(text.as_bytes())?;
    assert_eq!(read.write(), text);
    assert_eq!(read.nodes().len(), 4);
    assert_eq!(read.claim().statements()[0].name, "t.4");
    let first = text.split_inclusive('\n').next().unwrap();
    assert!(Bundle::is_header(first));

    // Another file takes what it needs, in an order that still works.
    let pool = read.into_nodes();
    let expected: Vec<_> = [0, 2].map(|i| pool[i].reference()).to_vec();
    let taken = select(pool, &[statement(3, AxiomSet::ALL).entry])?;
    assert_eq!(
        taken.iter().map(Node::reference).collect::<Vec<_>>(),
        expected
    );
    let missing = select(taken, &[statement(2, AxiomSet::ALL).entry]);
    assert!(error(missing).contains("no given claim states"));
    Ok(())
}

#[test]
fn nodes_that_do_not_fit_together_are_refused() -> Result<()> {
    let refuse = |nodes: Vec<Node>, why: &str| {
        let found = error(Bundle::new(nodes));
        assert!(found.contains(why), "{found}");
    };
    refuse(vec![], "no node");
    refuse(vec![node(&[1], &[2])?], "which no earlier node states");
    refuse(
        vec![node(&[2], &[1])?, node(&[], &[2])?],
        "which no earlier node states",
    );
    refuse(vec![node(&[1], &[1])?], "which no earlier node states");
    refuse(
        vec![node(&[], &[1])?, node(&[], &[2])?],
        "no later node rests on node 0",
    );
    refuse(
        vec![node(&[], &[1])?, node(&[], &[1])?, node(&[1], &[2])?],
        "node 1 is there twice",
    );
    // Both state what node 2 assumes, and the first one is enough.
    refuse(
        vec![node(&[], &[1])?, node(&[], &[1, 3])?, node(&[1], &[2])?],
        "no later node rests on node 1",
    );
    // Unless the second one is needed for something else.
    Bundle::new(vec![
        node(&[], &[1])?,
        node(&[], &[1, 3])?,
        node(&[1, 3], &[2])?,
    ])?;
    // The permitted axioms are a part of what is assumed.
    let weaker = [statement(1, AxiomSet::NONE)];
    let weaker = Node::new(0, "codec", &[], &weaker, b"proof")?;
    refuse(
        vec![weaker, node(&[1], &[2])?],
        "which no earlier node states",
    );
    Ok(())
}

#[test]
fn malformed_nodes_are_refused() -> Result<()> {
    let refuse = |assumptions: &[Entry], statements: &[Statement], why: &str| {
        let found = error(Node::new(0, "codec", assumptions, statements, b"proof"));
        assert!(found.contains(why), "{found}");
    };
    let s = |n| statement(n, AxiomSet::ALL);
    refuse(&[], &[], "unexpected record");
    refuse(&[], &[s(1), s(1)], "stated twice");
    let many: Vec<_> = (0..=MAX_STATEMENTS).map(s).collect();
    refuse(&[], &many, "more than 64 statements");
    Node::new(0, "codec", &[], &many[1..], b"proof")?;
    let mut two = [s(1).entry, s(2).entry];
    two.sort_by_key(|entry| std::cmp::Reverse(entry.address));
    refuse(&two, &[s(3)], "strictly ascending");
    refuse(&[two[0]; 2], &[s(3)], "strictly ascending");
    let mut other = s(1);
    other.name = "t.«1»".into();
    refuse(&[], &[other], "differs from the declaration's name");
    let mut other = s(1);
    other.entry.address = s(2).entry.address;
    refuse(&[], &[other], "preimage mismatch");
    let mut axiom = s(1);
    axiom.decl[0].0 = h::tag::ADDR_AXIOM;
    axiom.decl[1].0 = h::tag::INFO_AXIOM;
    let (address, info) = interface(&axiom.decl)?;
    (axiom.entry.address, axiom.entry.info) = (address, info);
    refuse(&[], &[axiom], "not a theorem");
    Ok(())
}

#[test]
fn every_line_has_one_spelling() -> Result<()> {
    let text = Bundle::new(vec![node(&[], &[1])?])?.write();
    Bundle::read(text.as_bytes())?;
    for (from, to) in [
        (r#""release":0"#, r#""release": 0"#),
        (r#""release":0"#, r#""release":0,"release":0"#),
        (r#""release":0"#, r#""release":0,"more":0"#),
        (r#"{"k":"node","release":0}"#, r#"{"release":0,"k":"node"}"#),
        ("\n", "\r\n"),
        ("t.1", r"t\u002e1"),
        (r#""version":3"#, r#""version":2"#),
        (r#""kind":"claim""#, r#""kind":"publication""#),
        ("cHJvb2Y=", "cHJvb2Y"),
        ("cHJvb2Y=", "cHJvb2Z="),
    ] {
        let changed = text.replacen(from, to, 1);
        assert_ne!(changed, text, "{from}");
        assert!(Bundle::read(changed.as_bytes()).is_err(), "{to}");
    }
    for cut in [0, 1, text.len() - 1] {
        assert!(Bundle::read(&text.as_bytes()[..cut]).is_err(), "{cut}");
    }
    let lines: Vec<_> = text.split_inclusive('\n').collect();
    for skip in 0..lines.len() {
        let rest: String = lines
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != skip)
            .map(|l| *l.1)
            .collect();
        assert!(
            Bundle::read(rest.as_bytes()).is_err(),
            "without line {skip}"
        );
    }
    let error = error(Bundle::read((text + "{}\n").as_bytes()));
    assert!(error.contains("line 5"), "{error}");
    Ok(())
}

#[test]
fn a_file_is_recognized_whatever_follows_its_header() -> Result<()> {
    let path = std::env::temp_dir().join(format!("vlean-header-{}.vclaim", std::process::id()));
    // One of these names has a character on both sides of any byte offset that it covers.
    let recognized = ["", "a"].map(|start| -> Result<bool> {
        let mut statement = statement(0, AxiomSet::ALL);
        statement.name = format!("{start}{}", "é".repeat(300));
        statement.decl[0].2[0] = h::name_str(&h::name_anon(), &statement.name)
            .unwrap()
            .into();
        statement.entry.address = interface(&statement.decl)?.0;
        let node = Node::new(0, "codec", &[], &[statement], b"proof")?;
        std::fs::write(&path, Bundle::new(vec![node])?.write())?;
        crate::wire::is_bundle(&path)
    });
    std::fs::remove_file(&path)?;
    for recognized in recognized {
        assert!(recognized?);
    }
    Ok(())
}

#[test]
fn a_claim_that_no_reader_takes_is_not_made() -> Result<()> {
    let limit = |more, assumptions| Bundle::check_size(&[], more, assumptions);
    limit(MAX_NODES, MAX_ASSUMPTIONS)?;
    assert!(limit(MAX_NODES + 1, 0).is_err());
    assert!(limit(1, MAX_ASSUMPTIONS + 1).is_err());

    // Three proofs, of which two fit into a file.
    let proof = vec![0; MAX_BYTES / 4];
    let large = |assumed: &[Entry], stated| {
        let stated = [statement(stated, AxiomSet::ALL)];
        Node::new(0, "codec", assumed, &stated, &proof)
    };
    let entry = |n| statement(n, AxiomSet::ALL).entry;
    let nodes = || -> Result<Vec<Node>> { Ok(vec![large(&[], 0)?, large(&[entry(0)], 1)?]) };
    let bundle = Bundle::new(nodes()?)?;
    Bundle::read(bundle.write().as_bytes())?;
    let mut three = nodes()?;
    three.push(large(&[entry(1)], 2)?);
    assert!(error(Bundle::check_size(&three, 1, 0)).contains("bytes"));
    assert!(error(Bundle::new(three)).contains("bytes"));
    Ok(())
}
