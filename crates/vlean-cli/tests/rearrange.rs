mod support;

use eyre::Result;
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command};
use vlean_hash as h;
use vlean_plan::rearrange::{Item, Layout, Source};
use vlean_verify::wire::{Document, Hex, Kind, Preimage, Record};

fn invoke(dir: &Path, args: &[&str], code: i32) -> Result<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args)
        .output()?;
    let stderr = String::from_utf8(output.stderr)?;
    assert_eq!(output.status.code(), Some(code), "{args:?}\n{stderr}");
    Ok(if code == 0 {
        String::from_utf8(output.stdout)?
    } else {
        stderr
    })
}

fn leaf(name: &str) -> Result<(Record, h::Digest)> {
    let hashed_name = h::name_str(&h::name_anon(), name)?;
    let ty = h::expr_sort(&h::level_zero());
    let address = h::hash_tagged(h::tag::ADDR_THM, &[0], &[hashed_name, ty])?;
    let info = h::hash_tagged(h::tag::INFO_THM, &[0], &[ty])?;
    let root = h::leaf(&h::core(&address, &info, &h::axiom_set(&[])?));
    Ok((
        Record::Leaf {
            name: name.into(),
            address: address.into(),
            info: info.into(),
            decl: [
                Preimage(
                    h::tag::ADDR_THM,
                    vec![0],
                    vec![hashed_name.into(), ty.into()],
                ),
                Preimage(h::tag::INFO_THM, vec![0], vec![ty.into()]),
            ],
            set: 0,
        },
        root,
    ))
}

fn set() -> Record {
    Record::Set {
        id: 0,
        axioms: Vec::new(),
    }
}

#[test]
fn prune_resolves_selectors_in_order_and_rejects_ambiguity() -> Result<()> {
    support::in_scratch(|dir| {
        let (a, ar) = leaf("a")?;
        let (b, br) = leaf("b")?;
        let (mut c, cr) = leaf("c")?;
        let Record::Leaf { address, .. } = &a else {
            unreachable!()
        };
        let address = format!("address={address}");
        let Record::Leaf {
            address: b_addr,
            info,
            ..
        } = &b
        else {
            unreachable!()
        };
        let core = Hex::from(h::core(
            &b_addr.digest(),
            &info.digest(),
            &h::axiom_set(&[])?,
        ));
        let Record::Leaf { name, .. } = &mut c else {
            unreachable!()
        };
        *name = "a".into();
        let input = Hex::from(h::node(&ar, &h::node(&br, &cr)));
        Document::from_records(vec![
            Record::header(Kind::Publication, Hex::empty(), input),
            set(),
            a,
            b,
            c,
            Record::Node {},
            Record::Node {},
            Record::proof(b"layout only"),
        ])?
        .save(&dir.join("input.vlean"))?;
        let run = |s: &str, code| {
            invoke(
                &dir,
                &["prune", "input.vlean", s, "--dry-run", "--json"],
                code,
            )
        };
        assert!(run("a", 1)?.contains("ambiguous selector"));
        assert!(run("absent", 1)?.contains("no declaration matches"));
        let single: Value = serde_json::from_str(&run("b", 0)?)?;
        assert_eq!(single["output"]["root"], Hex::from(br).to_string());
        let preview: Value = serde_json::from_str(&invoke(
            &dir,
            &[
                "prune",
                "input.vlean",
                &format!("core={core}"),
                &address,
                "b",
                "--dry-run",
                "--json",
                "-o",
                "pruned.vlean",
            ],
            0,
        )?)?;
        assert_eq!(
            preview["output"]["root"],
            Hex::from(h::node(&h::node(&br, &ar), &br)).to_string()
        );
        assert_eq!(preview["selected"][1]["root"], Hex::from(ar).to_string());
        assert_eq!(preview["duplicated"], 1);
        assert!(!dir.join("pruned.vlean").exists());
        invoke(&dir, &["prune", "input.vlean", "b", "-o", "input.vlean"], 2)?;
        invoke(
            &dir,
            &["prune", "input.vlean", "b", "-o", "pruned.vlean"],
            1,
        )?;
        assert!(!dir.join("pruned.vlean").exists());
        Ok(())
    })
}

#[test]
fn inspect_and_plan_a_layered_publication() -> Result<()> {
    support::in_scratch(|dir| {
        let (a, ar) = leaf("a")?;
        let (b, br) = leaf("b")?;
        let (c, cr) = leaf("c")?;
        let base: Hex = h::node(&ar, &br).into();
        let input: Hex = h::node(&base.digest(), &cr).into();
        fs::create_dir(dir.join("bases"))?;
        Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), base),
            set(),
            a,
            b,
        ])?
        .save(&dir.join("bases/base.vlist"))?;
        Document::from_records(vec![
            Record::header(Kind::Publication, base, input),
            Record::Base { root: base },
            set(),
            c,
            Record::Node {},
            Record::proof(b"layout-only planning never decodes a STARK"),
        ])?
        .save(&dir.join("input.vlean"))?;

        assert!(invoke(&dir, &["inspect", "input.vlean"], 1)?.contains("unresolved base"));
        let list: Value = serde_json::from_str(&invoke(
            &dir,
            &["inspect", "bases/base.vlist", "--json"],
            0,
        )?)?;
        assert_eq!(list["after"], base.to_string());
        assert_eq!(list["nodes"][2]["root"], Hex::from(br).to_string());
        assert!(
            invoke(&dir, &["rearrange", "bases/base.vlist", "--dry-run"], 1)?
                .contains("expects a publication")
        );
        assert!(invoke(
            &dir,
            &["rearrange", "input.vlean", "--tree", "(L,R", "--dry-run"],
            1
        )?
        .contains("expected ',' or ')'"));
        let output = invoke(
            &dir,
            &[
                "inspect",
                "input.vlean",
                "--base",
                "bases/base.vlist",
                "--depth",
                "1",
                "--json",
            ],
            0,
        )?;
        let inspection: Value = serde_json::from_str(&output)?;
        assert_eq!(
            inspection,
            json!({
                "before": base,
                "after": input,
                "nodes": [
                    {"path": ".", "root": input, "declarations": 3, "height": 2, "first_name": "a", "last_name": "c"},
                    {"path": "L", "root": base, "declarations": 2, "height": 1, "first_name": "a", "last_name": "b"},
                    {"path": "R", "root": Hex::from(cr), "declarations": 1, "height": 0, "first_name": "c", "last_name": "c"}
                ]
            })
        );

        fs::copy(dir.join("bases/base.vlist"), dir.join("sibling.vlist"))?;
        let all: Value =
            serde_json::from_str(&invoke(&dir, &["inspect", "input.vlean", "--json"], 0)?)?;
        assert_eq!(all["nodes"][2]["path"], "LL");
        assert_eq!(all["nodes"][3]["path"], "LR");
        assert_eq!(all["nodes"].as_array().unwrap().len(), 5);
        let output = invoke(&dir, &["inspect", "input.vlean", "--depth", "0"], 0)?;
        assert_eq!(
            output,
            format!(
                "Path  Root          Declarations  Height  Name\n.     {:.12}             3       2  a … c\n",
                input.to_string(),
            )
        );
        let full = invoke(
            &dir,
            &["inspect", "input.vlean", "--depth", "0", "--full"],
            0,
        )?;
        assert_eq!(
            full,
            format!(
                "Path  {:64}  Declarations  Height  Name\n.     {input}             3       2  a … c\n",
                "Root",
            )
        );

        fs::write(
            dir.join("layout.json"),
            serde_json::to_vec(&json!({
                "version": 1,
                "subtrees": {"third": {"path": "R"}, "first": {"digest": Hex::from(ar)}, "unused": "LR"},
                "tree": "balance( @third, @first, @first )"
            }))?,
        )?;
        let recipe: Value = serde_json::from_str(&invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--recipe",
                "layout.json",
                "--dry-run",
                "--json",
                "--work-dir",
                "unused",
                "-o",
                "result.vlean",
            ],
            0,
        )?)?;
        let direct: Value = serde_json::from_str(&invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                "((R,LL),LL)",
                "--dry-run",
                "--json",
            ],
            0,
        )?)?;
        let output: Hex = h::node(&h::node(&cr, &ar), &ar).into();
        assert_eq!(direct, recipe);
        assert_eq!(
            recipe,
            json!({
                "before": base,
                "input": {"root": input, "declarations": 3, "height": 2},
                "output": {"root": output, "declarations": 3, "height": 2},
                "selected_subtrees": 3,
                "removed": 1,
                "duplicated": 1,
                "rearrange_items": 5,
                "path_rows": 8,
                "opening_depth": 2,
                "capacity_check": "item_and_path_limits",
                "publishable": true
            })
        );
        assert!(!dir.join("unused").exists());
        assert!(!dir.join("result.vlean").exists());

        let (_, plan) = Layout::plan(
            &dir.join("input.vlean"),
            &[],
            None,
            Source::Tree("((R,LL),LL)"),
        )?;
        let mut roots = Vec::new();
        let mut stack = Vec::new();
        for item in plan.items {
            match item {
                Item::Open { root, path, .. } => {
                    let folded = path.iter().fold(root.digest(), |current, step| {
                        if step.current_on_right {
                            h::node(&step.sibling, &current)
                        } else {
                            h::node(&current, &step.sibling)
                        }
                    });
                    assert_eq!(folded, input.digest());
                    roots.push(root.digest());
                    stack.push(root.digest());
                }
                Item::Branch => {
                    let right = stack.pop().unwrap();
                    let left = stack.pop().unwrap();
                    stack.push(h::node(&left, &right));
                }
                Item::Empty => panic!("unexpected empty item"),
            }
        }
        assert_eq!(roots, [cr, ar, ar]);
        assert_eq!(stack, [output.digest()]);

        let unchanged: Value = serde_json::from_str(&invoke(
            &dir,
            &["rearrange", "input.vlean", "--dry-run", "--json"],
            0,
        )?)?;
        assert_eq!(unchanged["input"], unchanged["output"]);
        assert_eq!(unchanged["rearrange_items"], 1);
        let empty: Value = serde_json::from_str(&invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                "(empty,empty)",
                "--dry-run",
                "--json",
            ],
            0,
        )?)?;
        assert_eq!(
            empty["output"]["root"],
            json!(Hex::from(h::node(&h::empty(), &h::empty())))
        );
        assert_eq!(empty["removed"], 3);
        assert_eq!(empty["selected_subtrees"], 0);
        assert_eq!(empty["publishable"], false);
        Ok(())
    })
}

#[test]
fn inspect_displays_occurrences_and_empty_subtrees() -> Result<()> {
    support::in_scratch(|dir| {
        let duplicate = "Zulu'\n\t\r\u{1b}[31m\u{7f}\u{2028}\u{202e}";
        let escaped = r"Zulu'\n\t\r\u{1b}[31m\u{7f}\u{2028}\u{202e}";
        let (z, zr) = leaf(duplicate)?;
        let (a, ar) = leaf("α")?;
        // ((empty,(z,a)),((z,empty),(empty,empty)))
        let empty = h::empty();
        let left = h::node(&empty, &h::node(&zr, &ar));
        let right = h::node(&h::node(&zr, &empty), &h::node(&empty, &empty));
        let root = Hex::from(h::node(&left, &right));
        Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), root),
            set(),
            Record::Empty {},
            z.clone(),
            a,
            Record::Node {},
            Record::Node {},
            z,
            Record::Empty {},
            Record::Node {},
            Record::Empty {},
            Record::Empty {},
            Record::Node {},
            Record::Node {},
            Record::Node {},
        ])?
        .save(&dir.join("input.vlist"))?;

        let json = invoke(&dir, &["inspect", "input.vlist", "--json"], 0)?;
        assert_eq!(
            json,
            invoke(&dir, &["inspect", "input.vlist", "--json", "--full"], 0)?
        );
        let report: Value = serde_json::from_str(&json)?;
        let nodes = report["nodes"].as_array().unwrap();
        let names: Vec<_> = nodes
            .iter()
            .map(|n| {
                (
                    n["path"].as_str().unwrap(),
                    n["first_name"].as_str(),
                    n["last_name"].as_str(),
                )
            })
            .collect();
        assert_eq!(
            names,
            [
                (".", Some(duplicate), Some(duplicate)),
                ("L", Some(duplicate), Some("α")),
                ("LL", None, None),
                ("LR", Some(duplicate), Some("α")),
                ("LRL", Some(duplicate), Some(duplicate)),
                ("LRR", Some("α"), Some("α")),
                ("R", Some(duplicate), Some(duplicate)),
                ("RL", Some(duplicate), Some(duplicate)),
                ("RLL", Some(duplicate), Some(duplicate)),
                ("RLR", None, None),
                ("RR", None, None),
                ("RRL", None, None),
                ("RRR", None, None),
            ]
        );
        assert_eq!(nodes[10]["declarations"], 0);
        assert_eq!(nodes[10]["height"], 1);
        assert_eq!(nodes[10]["first_name"], Value::Null);
        assert_eq!(nodes[10]["last_name"], Value::Null);

        let terminal = invoke(&dir, &["inspect", "input.vlist"], 0)?;
        let mut lines = terminal.lines();
        let header = lines.next().unwrap();
        let name_column = header.find("Name").unwrap();
        let names: Vec<_> = lines.map(|line| &line[name_column..]).collect();
        let range = format!("{escaped} … {escaped}");
        let left_range = format!("{escaped} … α");
        assert_eq!(
            names,
            [
                range,
                format!("├── {left_range}"),
                "│   ├── empty".into(),
                format!("│   └── {left_range}"),
                format!("│       ├── {escaped}"),
                "│       └── α".into(),
                format!("└── {escaped}"),
                format!("    ├── {escaped}"),
                format!("    │   ├── {escaped}"),
                "    │   └── empty".into(),
                "    └── empty".into(),
                "        ├── empty".into(),
                "        └── empty".into(),
            ]
        );

        let empty = Hex::empty();
        Document::from_records(vec![Record::header(Kind::List, empty, empty)])?
            .save(&dir.join("empty.vlist"))?;
        let json = invoke(&dir, &["inspect", "empty.vlist", "--json"], 0)?;
        let report: Value = serde_json::from_str(&json)?;
        assert_eq!(
            report["nodes"],
            json!([{
                "path": ".", "root": empty, "declarations": 0, "height": 0,
                "first_name": null, "last_name": null
            }])
        );
        assert!(invoke(&dir, &["inspect", "empty.vlist"], 0)?.ends_with("  empty\n"));

        let help = invoke(&dir, &["inspect", "--help"], 0)?;
        assert!(help.contains("first and last declarations"));
        assert!(help.contains("--full"));
        assert!(help.contains("12 hex digits"));
        assert!(help.contains("--module-map <FILE>"));
        assert!(help.contains("first_module and last_module"));
        Ok(())
    })
}

#[test]
fn inspect_displays_modules_from_an_optional_map() -> Result<()> {
    support::in_scratch(|dir| {
        let (first, first_root) = leaf("Subtype.mk")?;
        let (unmapped, unmapped_root) = leaf("Other.unmapped")?;
        let (last, last_root) = leaf("Other.last'")?;
        let empty = h::empty();
        let root = Hex::from(h::node(
            &h::node(&first_root, &unmapped_root),
            &h::node(&last_root, &empty),
        ));
        Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), root),
            set(),
            first,
            unmapped,
            Record::Node {},
            last,
            Record::Empty {},
            Record::Node {},
            Record::Node {},
        ])?
        .save(&dir.join("input.vlist"))?;

        let last_module = "Init.Other\n\u{1b}[31m\u{202e}";
        fs::write(
            dir.join("modules.json"),
            serde_json::to_vec(&json!({
                "Subtype.mk": "Init.Prelude",
                "unmapped": "Ignored",
                "Other.last'": last_module,
                "": "Ignored"
            }))?,
        )?;

        let mut args = vec!["inspect", "input.vlist", "--module-map", "modules.json"];
        let terminal = invoke(&dir, &args, 0)?;
        let mut lines = terminal.lines();
        let name_column = lines.next().unwrap().find("Name").unwrap();
        let names: Vec<_> = lines.map(|line| &line[name_column..]).collect();
        assert_eq!(
            names,
            [
                r"Init.Prelude - Subtype.mk … Init.Other\n\u{1b}[31m\u{202e} - Other.last'",
                "├── Init.Prelude - Subtype.mk … Other.unmapped",
                "│   ├── Init.Prelude - Subtype.mk",
                "│   └── Other.unmapped",
                r"└── Init.Other\n\u{1b}[31m\u{202e} - Other.last'",
                r"    ├── Init.Other\n\u{1b}[31m\u{202e} - Other.last'",
                "    └── empty",
            ],
        );

        let plain: Value =
            serde_json::from_str(&invoke(&dir, &["inspect", "input.vlist", "--json"], 0)?)?;
        args.push("--json");
        let mapped: Value = serde_json::from_str(&invoke(&dir, &args, 0)?)?;
        let mut expected = plain;
        for (node, (first, last)) in expected["nodes"].as_array_mut().unwrap().iter_mut().zip([
            (Some("Init.Prelude"), Some(last_module)),
            (Some("Init.Prelude"), None),
            (Some("Init.Prelude"), Some("Init.Prelude")),
            (None, None),
            (Some(last_module), Some(last_module)),
            (Some(last_module), Some(last_module)),
            (None, None),
        ]) {
            node["first_module"] = json!(first);
            node["last_module"] = json!(last);
        }
        assert_eq!(mapped, expected);

        fs::write(dir.join("modules.json"), br#"{"Subtype.mk":42}"#)?;
        assert!(invoke(&dir, &args, 1)?.contains("reading module map modules.json"));
        fs::remove_file(dir.join("modules.json"))?;
        assert!(invoke(&dir, &args, 2)?.contains("modules.json"));
        Ok(())
    })
}

#[test]
fn digest_bindings_prefer_the_shortest_then_leftmost_opening() -> Result<()> {
    support::in_scratch(|dir| {
        let (a, ar) = leaf("a")?;
        // (((a,a),a),(a,a)) has multiple paths to both a and (a,a).
        let pair = h::node(&ar, &ar);
        let root = h::node(&h::node(&pair, &ar), &pair);
        let input = dir.join("input.vlean");
        Document::from_records(vec![
            Record::header(Kind::Publication, Hex::empty(), root.into()),
            set(),
            a.clone(),
            a.clone(),
            Record::Node {},
            a.clone(),
            Record::Node {},
            a.clone(),
            a,
            Record::Node {},
            Record::Node {},
            Record::proof(&[]),
        ])?
        .save(&input)?;
        let recipe = dir.join("recipe.json");
        fs::write(
            &recipe,
            serde_json::to_vec(&json!({
                "version": 1,
                "subtrees": {"one": {"digest": Hex::from(ar)}, "two": {"digest": Hex::from(pair)}},
                "tree": "(@one,@two)"
            }))?,
        )?;
        let (_, plan) = Layout::plan(&input, &[], None, Source::Recipe(&recipe))?;
        // LR precedes RL and RR, and R is shallower than LL.
        assert_eq!(plan.report.duplicated, 0);
        assert_eq!(plan.report.removed, 2);
        assert_eq!(plan.report.path_rows, 5);
        let preview: Value = serde_json::from_str(&invoke(
            &dir,
            &["prune", "input.vlean", "a", "--dry-run", "--json"],
            0,
        )?)?;
        assert_eq!(preview["opening_depth"], 2);
        assert_eq!(preview["output"]["root"], Hex::from(ar).to_string());
        Ok(())
    })
}

#[test]
fn validate_paths_recipes_and_rearrange_limits() -> Result<()> {
    support::in_scratch(|dir| {
        let (a, ar) = leaf("a")?;
        let mut records = vec![set(), a];
        let mut root = ar;
        for _ in 0..257 {
            records.extend([Record::Empty {}, Record::Node {}]);
            root = h::node(&root, &h::empty());
        }
        records.insert(
            0,
            Record::header(Kind::Publication, Hex::empty(), root.into()),
        );
        records.push(Record::proof(&[]));
        Document::from_records(records)?.save(&dir.join("input.vlean"))?;

        let deep = "L".repeat(256);
        let plan: Value = serde_json::from_str(&invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                &deep,
                "--dry-run",
                "--json",
            ],
            0,
        )?)?;
        assert_eq!(plan["opening_depth"], 256);
        assert_eq!(plan["path_rows"], 257);
        assert_eq!(plan["output"]["declarations"], 1);
        assert!(invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                &format!("{deep}L"),
                "--dry-run"
            ],
            1,
        )?
        .contains("exceeds 256 levels"));
        let oversized = format!("balance({}{deep})", format!("{deep},").repeat(2040));
        assert!(
            invoke(&dir, &["rearrange", "input.vlean", "--tree", "."], 2,)?.contains("--output")
        );
        fs::write(
            dir.join("wide.json"),
            serde_json::to_vec(&json!({"version": 1, "tree": oversized}))?,
        )?;
        assert!(invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--recipe",
                "wide.json",
                "--dry-run"
            ],
            1,
        )?
        .contains("path table limit"));

        for (tree, error) in [
            ("RL", "terminal node"),
            ("@notInRecipe", "unknown recipe subtree"),
        ] {
            assert!(invoke(
                &dir,
                &["rearrange", "input.vlean", "--tree", tree, "--dry-run"],
                1,
            )?
            .contains(error));
        }
        assert!(invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                ".",
                "--recipe",
                "wide.json",
                "--dry-run"
            ],
            2,
        )?
        .contains("cannot be used with"));

        let cases = [
            (
                json!({"version": 2, "tree": "."}),
                "unsupported recipe version",
            ),
            (
                json!({"version": 1, "subtrees": {"bad": {"path": "L", "digest": Hex::empty()}}, "tree": "@bad"}),
                "read recipe",
            ),
            (
                json!({"version": 1, "subtrees": {"bad": {"digest": Hex::from(h::ZERO)}}, "tree": "@bad"}),
                "absent from input",
            ),
        ];
        for (recipe, error) in cases {
            fs::write(dir.join("bad.json"), serde_json::to_vec(&recipe)?)?;
            assert!(invoke(
                &dir,
                &[
                    "rearrange",
                    "input.vlean",
                    "--recipe",
                    "bad.json",
                    "--dry-run"
                ],
                1,
            )?
            .contains(error));
        }
        fs::write(
            dir.join("bad.json"),
            r#"{"version":1,"subtrees":{"x":"L","x":"R"},"tree":"@x"}"#,
        )?;
        assert!(invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--recipe",
                "bad.json",
                "--dry-run"
            ],
            1,
        )?
        .contains("duplicate subtree"));
        Ok(())
    })
}

#[test]
fn rearrange_refusals_preserve_inputs_and_output() -> Result<()> {
    support::in_scratch(|dir| {
        let (a, ar) = leaf("a")?;
        let (b, br) = leaf("b")?;
        let base = Hex::from(ar);
        Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), base),
            set(),
            a,
        ])?
        .save(&dir.join("base.vlist"))?;
        Document::from_records(vec![
            Record::header(Kind::Publication, base, h::node(&ar, &br).into()),
            Record::Base { root: base },
            set(),
            b,
            Record::Node {},
            Record::proof(&[]),
        ])?
        .save(&dir.join("input.vlean"))?;
        fs::hard_link(dir.join("input.vlean"), dir.join("alias.vlean"))?;
        fs::write(dir.join("recipe.json"), r#"{"version":1,"tree":"."}"#)?;
        for output in ["input.vlean", "alias.vlean", "base.vlist", "recipe.json"] {
            let original = fs::read(dir.join(output))?;
            let error = invoke(
                &dir,
                &[
                    "rearrange",
                    "input.vlean",
                    "--recipe",
                    "recipe.json",
                    "-o",
                    output,
                ],
                2,
            )?;
            assert!(error.contains("is input"), "{error}");
            assert_eq!(fs::read(dir.join(output))?, original);
        }

        for work in ["output.vlean", "./output.vlean/scratch"] {
            let error = invoke(
                &dir,
                &[
                    "rearrange",
                    "input.vlean",
                    "--work-dir",
                    work,
                    "-o",
                    "output.vlean",
                ],
                2,
            )?;
            assert!(error.contains("--work-dir"), "{error}");
            assert!(!dir.join("output.vlean").exists());
        }
        fs::write(dir.join("output.vlean"), b"previous publication")?;
        let error = invoke(
            &dir,
            &[
                "rearrange",
                "input.vlean",
                "--tree",
                "(empty,empty)",
                "-o",
                "output.vlean",
            ],
            1,
        )?;
        assert!(
            error.contains("requires at least one declaration"),
            "{error}"
        );
        assert_eq!(fs::read(dir.join("output.vlean"))?, b"previous publication");
        assert!(!dir.join("output.vlean.work").exists());
        Ok(())
    })
}

#[test]
#[ignore = "production K, Link, Join and Rearrange proofs in systemd scopes"]
fn rearrange_publication_e2e() -> Result<()> {
    support::in_scratch(|dir| {
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        let base_export = fixtures.join("PhaseBase.ndjson");
        let export = fixtures.join("PhaseA.ndjson");
        let cli = |args: &[&str]| invoke(&dir, args, 0);
        cli(&[
            "prove",
            base_export.to_str().unwrap(),
            "--work-dir",
            "base.work",
            "--rows",
            "256",
            "--memory-mib",
            "4096",
            "-o",
            "base.vlean",
        ])?;
        cli(&[
            "prove",
            export.to_str().unwrap(),
            "--work-dir",
            "extension.work",
            "--rows",
            "4096",
            "--memory-mib",
            "4096",
            "--initial",
            "base.vlean",
            "-o",
            "input.vlean",
        ])?;
        let tree = "(R,(empty,(LL,LL)))";
        let planned: Value = serde_json::from_str(&cli(&[
            "rearrange",
            "input.vlean",
            "--tree",
            tree,
            "--dry-run",
            "--json",
        ])?)?;
        assert_eq!(planned["removed"], 1);
        assert_eq!(planned["duplicated"], 1);
        fs::write(
            dir.join("layout.json"),
            serde_json::to_vec(&json!({
                "version": 1,
                "subtrees": {"extension": {"path": "R"}, "premise": "LL"},
                "tree": "(@extension,(empty,(@premise,@premise)))"
            }))?,
        )?;
        fs::write(dir.join("result.vlean"), b"previous publication")?;
        let result: Value = serde_json::from_str(&cli(&[
            "rearrange",
            "input.vlean",
            "--recipe",
            "layout.json",
            "--work-dir",
            "scratch",
            "-o",
            "result.vlean",
            "--json",
        ])?)?;
        let doc = Document::load(&dir.join("result.vlean"))?;
        assert_eq!(
            result,
            json!({
                "file": "result.vlean", "before": planned["before"], "after": planned["output"]["root"],
                "removed": 1, "duplicated": 1
            })
        );
        assert_ne!(doc.before, Hex::empty());
        assert!(!doc
            .records()
            .iter()
            .any(|r| matches!(r, Record::Base { .. })));
        assert!(fs::read_dir(dir.join("scratch"))?.next().is_none());
        assert!(!dir.join("result.vlean.work").exists());

        fs::create_dir(dir.join("moved"))?;
        fs::rename(dir.join("base.vlean"), dir.join("moved/base.vlean"))?;
        cli(&["open", "result.vlean", "useAxiom", "-o", "result.vclaim"])?;
        let address = cli(&["hash", "useAxiom", "--export", export.to_str().unwrap()])?;
        let verdict: Value = serde_json::from_str(&cli(&[
            "verify",
            "result.vclaim",
            "--initial",
            "moved/base.vlean",
            "--allow-any-axioms",
            "--address",
            address.trim(),
            "--json",
        ])?)?;
        assert_eq!(verdict["result"], "accepted");
        assert_eq!(verdict["conditional"], true);
        assert_eq!(verdict["before"], planned["before"]);
        assert_eq!(verdict["after"], planned["output"]["root"]);
        assert!(!verdict["proven"][0]["axioms"]
            .as_array()
            .unwrap()
            .is_empty());

        let original = fs::read(dir.join("result.vlean"))?;
        let input = Document::load(&dir.join("input.vlean"))?;
        let mut tampered = input.records().to_vec();
        tampered[0] = Record::header(Kind::Publication, Hex::empty(), input.after);
        Document::from_records(tampered)?.save(&dir.join("tampered.vlean"))?;
        let error = invoke(
            &dir,
            &[
                "rearrange",
                "tampered.vlean",
                "--base",
                "moved/base.vlean",
                "-o",
                "result.vlean",
            ],
            1,
        )?;
        assert!(error.contains("before root mismatch"), "{error}");
        assert_eq!(fs::read(dir.join("result.vlean"))?, original);
        Ok(())
    })
}
