//! Bus arguments supplied by ordinary recorder rows. Rank is supplied by the indexed provider.
pub(super) fn projection(rule: &str) -> Option<(&'static str, &'static [&'static str])> {
    Some(match rule {
        "get-last" | "get-prev" => ("Get", &["a", "i", "e"]),
        "lget-last" | "lget-prev" => ("LGet", &["a", "i", "e"]),
        "linstl-skip" | "linstl-zero" => ("LInstL", &["l", "us", "l"]),
        "linstl-param" => ("LInstL", &["l", "us", "u"]),
        "linstl-succ" | "linstl-max" | "linstl-imax" => ("LInstL", &["l", "us", "l_prime"]),
        "linsta-nil" | "linsta-snoc" => ("LInstA", &["vs", "us", "vs_prime"]),
        "linst-skip" => ("LInst", &["e", "us", "e"]),
        "linst-sort" | "linst-const" | "linst-app" | "linst-lam" | "linst-pi" | "linst-proj"
        | "linst-let" => ("LInst", &["e", "us", "e_prime"]),
        "linsts-skip" => ("LInstS", &["e", "us", "e"]),
        "linsts-sort" | "linsts-const" | "linsts-app" | "linsts-lam" | "linsts-pi"
        | "linsts-proj" | "linsts-let" => ("LInstS", &["e", "us", "e_prime"]),
        "linstls-skip" => ("LInstLS", &["l", "us", "l"]),
        "linstls-param" => ("LInstLS", &["l", "us", "u"]),
        "linstls-succ" | "linstls-max" | "linstls-imax" => ("LInstLS", &["l", "us", "l_prime"]),
        "linstas-nil" | "linstas-snoc" => ("LInstAS", &["vs", "us", "vs_prime"]),
        "loffset-base" => ("LOffset", &["l", "l", "0"]),
        "loffset-succ" => ("LOffset", &["l", "base", "k+1"]),
        "lmax-explicit" | "lmax-offset" | "lmax-plain" => ("LMaxS", &["a", "b", "out"]),
        "lmax-same" => ("LMaxS", &["a", "a", "a"]),
        "lmax-zero-l" | "lmax-absorb-r" => ("LMaxS", &["a", "b", "b"]),
        "lmax-zero-r" | "lmax-absorb-l" => ("LMaxS", &["a", "b", "a"]),
        "limax-pos" | "limax-plain" => ("LIMaxS", &["a", "b", "out"]),
        "limax-zero-r" | "limax-zero-l" | "limax-one-l" => ("LIMaxS", &["a", "b", "b"]),
        "limax-same" => ("LIMaxS", &["a", "a", "a"]),
        "inst-skip" => ("Inst", &["e", "s", "k", "e"]),
        "inst-var" => ("Inst", &["e", "s", "k", "x"]),
        "abs-skip" | "abs-keep" => ("Abs", &["e", "s", "d", "k", "e"]),
        "abs-hit" | "abs-app" | "abs-lam" | "abs-pi" | "abs-proj" | "abs-let" => {
            ("Abs", &["e", "s", "d", "k", "e_prime"])
        }
        "inst-app" | "inst-lam" | "inst-pi" | "inst-proj" | "inst-let" => {
            ("Inst", &["e", "s", "k", "e_prime"])
        }
        "spine-app" => ("Spine", &["e", "h", "as_prime"]),
        "spine-head" => ("Spine", &["e", "e", "as"]),
        "lz-zero" | "lz-max" | "lz-imax" => ("LZero", &["l"]),
        "lp-succ" | "lp-max-l" | "lp-max-r" | "lp-imax" => ("LPos", &["l"]),
        r if r.starts_with("geq-") => ("LvlLeq", &["u", "0", "v", "0"]),
        r if r.starts_with("llt-") => ("LLt", &["a", "b"]),
        "lflat-leaf" => ("LFlat", &["t", "t"]),
        "lflat-l" | "lflat-r" => ("LFlat", &["m", "t"]),
        "lnorm-atom" => ("LNorm", &["l", "l"]),
        "lnorm-imax" | "lnorm-max" => ("LNorm", &["l", "n"]),
        "lnorm-arg" => ("LArg", &["r", "x"]),
        "lnlist-one" => ("LNList", &["r", "k", "args", "out", "x", "kx"]),
        "lnlist-snoc" => ("LNList", &["r", "k", "args", "out", "x", "maxoff"]),
        "ldom-max" => ("LDom", &["m", "args"]),
        "ldom-leaf" => ("LDom", &["t", "args"]),
        "ldomn-max" => ("LDomN", &["m", "args"]),
        "ldomn-leaf" => ("LDomN", &["a", "args"]),
        "lvleqa-nil" | "lvleqa-snoc" => ("LvlEqA", &["us", "vs"]),
        "check-fvar" => ("Check", &["e", "A"]),
        "check-string" | "check-nat" | "check-sort" | "check-const" | "check-let" | "check-pi"
        | "check-proj" => ("Check", &["e", "T"]),
        "check-app" | "check-app-open" => ("Check", &["e", "R"]),
        "check-lam" => ("Check", &["e", "P"]),
        "infer-fvar" => ("Infer", &["e", "A"]),
        "infer-string" | "infer-nat" | "infer-sort" | "infer-const" | "infer-let" | "infer-pi"
        | "infer-check" | "infer-proj" => ("Infer", &["e", "T"]),
        "infer-app" => ("Infer", &["e", "R"]),
        "infer-lam" => ("Infer", &["e", "P"]),
        "proj-cursor-nil" | "proj-cursor-param" | "proj-cursor-field" | "proj-cursor-proof" => (
            "ProjCursor",
            &["c", "x", "np", "prop", "t", "args", "cursor"],
        ),
        "proj-result-data" | "proj-result-proof" => {
            ("ProjResult", &["c", "x", "family", "t", "args", "np", "T"])
        }
        "red-nat-zero"
        | "red-nat-succ"
        | "red-nat-ble-true"
        | "red-nat-ble-false"
        | "red-nat-succ-lit"
        | "red-nat-beq-true"
        | "red-nat-beq-less"
        | "red-nat-beq-greater"
        | "red-nat-sub"
        | "red-nat-sub-trunc"
        | "red-nat-mul"
        | "red-nat-div"
        | "red-nat-div-zero"
        | "red-nat-mod"
        | "red-nat-mod-zero"
        | "red-nat-gcd-left"
        | "red-nat-gcd-right"
        | "red-nat-land"
        | "red-nat-lor"
        | "red-nat-xor"
        | "red-nat-pow-base"
        | "red-nat-pow"
        | "red-nat-shift-left"
        | "red-nat-shift-right"
        | "red-nat-shift-left-zero"
        | "red-nat-shift-right-zero"
        | "red-nat-add"
        | "red-proj"
        | "red-beta"
        | "red-zeta"
        | "red-delta"
        | "red-delta-nat-left"
        | "red-delta-nat-right"
        | "red-iota"
        | "red-iota-succ"
        | "red-iota-k"
        | "red-iota-eta"
        | "red-app"
        | "red-quot-lift"
        | "red-quot-ind"
        | "red-proj-string"
        | "red-iota-string" => ("Red", &["e", "e_prime"]),
        "nat-product-start" | "nat-product-step" => ("NatProductPrefix", &["a", "b", "i", "v"]),
        "nat-product-inner-start" => ("NatProductInner", &["b", "u", "v", "da", "0", "0"]),
        "nat-product-inner-step" => ("NatProductInner", &["b", "u", "v", "da", "j+1", "next"]),
        "nat-product-complete" | "nat-product-small" => ("NatProduct", &["a", "b", "v"]),
        "nat-logic-nil" => ("NatLogic", &["a", "b", "v", "kind", "0"]),
        "nat-logic-step" => ("NatLogic", &["a", "b", "v", "kind", "i+1"]),
        "nat-power-zero" => ("NatPower", &["a", "0", "0", "v"]),
        "nat-power-odd" | "nat-power-even" => ("NatPower", &["a", "lo", "hi", "v"]),
        "nat-shift-nil" => ("NatShift", &["a", "v", "q", "s", "dir", "0"]),
        "nat-shift-left" => ("NatShift", &["a", "v", "q", "s", "0", "i+1"]),
        "nat-shift-right" => ("NatShift", &["a", "v", "q", "s", "1", "i+1"]),
        "red-trans" => ("Red", &["e", "e2"]),
        "stuck-fvar" | "stuck-const" | "stuck-proj" | "stuck-rec" | "stuck-rec-one"
        | "stuck-rec-opaque" | "stuck-quot" => ("Stuck", &["w", "1"]),
        "stuck-succ" => ("Stuck", &["w", "0"]),
        "nat-safe-red" | "nat-safe-stuck" => ("NatSafe", &["e", "w"]),
        "shape-const" | "shape-other" => ("Shape", &["e"]),
        "normal-shape"
        | "normal-stuck"
        | "normal-partial-rec"
        | "normal-partial-quot"
        | "normal-proj" => ("Normal", &["e", "l"]),
        // A strict row's fact holds in both modes; the projection keeps the row's own mode.
        "defeq-symm" | "defeq-red" | "defeq-red-ev" | "defeq-app" | "defeq-app-ev"
        | "defeq-delta-nat" | "defeq-lam" | "defeq-pi" | "defeq-sort" | "defeq-const"
        | "defeq-irrel" | "defeq-proj" | "defeq-struct" | "defeq-unit" | "defeq-string" => {
            ("DefEq", &["a", "b", "strict"])
        }
        "defeq-eta" => ("DefEq", &["a", "f", "strict"]),
        "eta-fields-nil" | "eta-fields-snoc" => ("EtaFields", &["c", "a", "fields", "exact"]),
        "parameter-pairs-nil" | "parameter-pairs-snoc" => ("ParameterPairs", &["xs", "ys"]),
        "projection-guard-former" | "projection-guard-fields" => {
            ("ProjectionGuard", &["c", "k", "us", "np", "i"])
        }
        "field-prefix-start" => ("FieldPrefix", &["raw", "np", "0", "raw"]),
        "field-prefix-param" | "field-prefix-independent" | "field-prefix-proof" => {
            ("FieldPrefix", &["raw", "np", "d+1", "opened"])
        }
        "iota-certificate" | "iota-certificate-indexed" => (
            "IotaCertificate",
            &[
                "r",
                "us",
                "before_major",
                "k",
                "family_slot",
                "ctor_levels",
                "ctor_prefix",
                "ctor_args",
                "indices",
                "premise_0_rank",
            ],
        ),
        "peel-start" => ("PeelArgs", &["checked", "t", "args", "t"]),
        "peel-step" => ("PeelArgs", &["0", "t", "args", "opened"]),
        "peel-checked" => ("PeelArgs", &["1", "t", "args", "opened"]),
        "former-positive" => ("FormerPositive", &["c"]),
        "eta-major" => ("EtaMajor", &["a", "b"]),
        "eta-data" => ("EtaData", &["family"]),
        "ind-member-nil" => ("Member", &["c", "block", "0"]),
        "ind-member-snoc" => ("Member", &["c", "block", "bit"]),
        "occurs-app" | "occurs-const" | "occurs-lam" | "occurs-proj" | "occurs-let"
        | "occurs-pi" => ("Occurs", &["e", "block", "bit"]),
        "occurs-leaf" => ("Occurs", &["e", "block", "0"]),
        "lparams-nil" | "lparams-snoc" => ("LevelParams", &["us", "start"]),
        "lam-prefix-nil" => ("LamPrefix", &["t", "e", "0", "e"]),
        "lam-prefix-step" => ("LamPrefix", &["t", "e", "n", "tail"]),
        "bvar-app-nil" => ("BvarApp", &["head", "head", "index", "0"]),
        "bvar-app-snoc" => ("BvarApp", &["e", "head", "index", "n"]),
        "nat-add-nil" => ("NatAdd", &["a", "b", "sum", "0", "0"]),
        "nat-add-snoc" => ("NatAdd", &["a", "b", "sum", "i+1", "next"]),
        "block-type" => ("BlockType", &["specs", "u", "params", "count", "i", "c"]),
        "pi-tail-nil" => ("PiTail", &["t", "0", "t"]),
        "pi-tail-step" => ("PiTail", &["t", "n", "tail"]),
        "lam-tail-nil" => ("LamTail", &["t", "0", "t"]),
        "lam-tail-step" => ("LamTail", &["t", "n", "tail"]),
        "nested-copy-type" => ("NestedCopy", &["c", "c", "us", "args", "params", "out"]),
        "nested-copy-ctor" => ("NestedCopy", &["c", "k", "us", "args", "params", "out"]),
        "nested-miss-head" | "nested-miss-constant" | "nested-site-short" | "nested-site-clear" => {
            ("NestedMiss", &["e", "block"])
        }
        "nested-site-replace" => (
            "NestedSite",
            &["e", "block", "c", "head", "params", "indices"],
        ),
        "nested-expand-leaf"
        | "nested-expand-const"
        | "nested-expand-shadow"
        | "nested-expand-app"
        | "nested-expand-lam"
        | "nested-expand-pi"
        | "nested-expand-let"
        | "nested-expand-proj"
        | "nested-expand-reuse"
        | "nested-expand-new" => (
            "NestedExpand",
            &[
                "block",
                "shadows",
                "templates",
                "params",
                "levels",
                "e",
                "out",
                "before",
                "after",
            ],
        ),
        "template-absent-nil" => ("TemplateAbsent", &["templates", "nparams", "0", "D"]),
        "template-absent-step" => ("TemplateAbsent", &["templates", "nparams", "i+1", "D"]),
        "nested-group-nil" => (
            "NestedTypeGroup",
            &[
                "block",
                "shadows",
                "templates",
                "params",
                "args",
                "us",
                "start",
                "u",
                "np",
                "count",
                "root",
                "0",
            ],
        ),
        "nested-group-step" => (
            "NestedTypeGroup",
            &[
                "block",
                "shadows",
                "templates",
                "params",
                "args",
                "us",
                "start",
                "u",
                "np",
                "count",
                "root",
                "i+1",
            ],
        ),
        "nested-ctors-nil" => (
            "NestedCtorCopies",
            &["c", "us", "args", "params", "raw", "ctors", "0"],
        ),
        "nested-ctors-step" => (
            "NestedCtorCopies",
            &["c", "us", "args", "params", "raw", "ctors", "j+1"],
        ),
        "nested-ctors-seal" => ("NestedCtorList", &["recipe", "raw", "ctors"]),
        "nested-visit-nil" => (
            "NestedVisit",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "parent",
                "raw",
                "start",
                "offset",
                "original",
                "shadow_offset",
                "local_sources",
                "recipe",
                "0",
                "start",
            ],
        ),
        "nested-visit-step" => (
            "NestedVisit",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "parent",
                "raw",
                "start",
                "offset",
                "original",
                "shadow_offset",
                "local_sources",
                "recipe",
                "j+1",
                "after",
            ],
        ),
        "nested-scan-nil" => (
            "NestedScan",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "0",
                "0",
                "0",
                "0",
            ],
        ),
        "nested-scan-original" => (
            "NestedScan",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "i+1",
                "after",
                "offset+count",
                "shadow_offset+count",
            ],
        ),
        "nested-scan-aux" => (
            "NestedScan",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "i+1",
                "after",
                "offset",
                "shadow_offset+count",
            ],
        ),
        "nested-scan-finish" => (
            "NestedCompiled",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
            ],
        ),
        "nested-restore-plain"
        | "nested-restore-alias"
        | "nested-restore-type"
        | "nested-restore-ctor"
        | "nested-restore-app"
        | "nested-restore-lam"
        | "nested-restore-pi"
        | "nested-restore-let"
        | "nested-restore-proj" => (
            "NestedRestore",
            &[
                "aliases",
                "targets",
                "aux_types",
                "templates",
                "aux_ctors",
                "ctor_sources",
                "ctor_recipes",
                "shifted",
                "params",
                "e",
                "out",
            ],
        ),
        "nested-restore-rec" | "nested-restore-rule" => (
            "NestedRestored",
            &[
                "aliases",
                "targets",
                "aux_types",
                "templates",
                "aux_ctors",
                "ctor_sources",
                "ctor_recipes",
                "shifted",
                "np",
                "e",
                "out",
            ],
        ),
        "nested-template-nil" | "nested-template-snoc" => {
            ("NestedTemplatesChecked", &["templates", "hidden"])
        }
        "nested-recursor-type" => (
            "NestedRecType",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "aliases",
                "targets",
                "aux_types",
                "templates",
                "aux_ctors",
                "ctor_sources",
                "ctor_recipes",
                "shifted",
                "shadow_recs",
                "public_recs",
                "u",
                "count",
                "nminors",
                "is_rec",
                "large",
                "private_rank",
                "hidden",
                "i",
                "r",
                "ni",
                "nctors",
            ],
        ),
        "nested-recursor-rule" => (
            "NestedRecRule",
            &[
                "block",
                "shadows",
                "templates",
                "public_ctors",
                "levels",
                "np",
                "shadow_ctors",
                "source_ctors",
                "ctor_recipes",
                "aliases",
                "targets",
                "aux_types",
                "templates",
                "aux_ctors",
                "ctor_sources",
                "ctor_recipes",
                "shifted",
                "shadow_recs",
                "public_recs",
                "u",
                "count",
                "nminors",
                "is_rec",
                "large",
                "private_rank",
                "hidden",
                "i",
                "r",
                "j",
                "source",
                "nfields",
                "rhs",
            ],
        ),
        "ctor-field" => ("CtorField", &["c", "k", "A"]),
        "bldigest" => ("BlockDigest", &["e", "block", "D"]),
        "ind-args-base" => ("IndArgs", &["params", "params", "block"]),
        "ind-args-snoc" => ("IndArgs", &["args", "params", "block"]),
        "ind-app" => ("IndApp", &["e", "block", "i", "levels", "params", "nidx"]),
        "concat-nil" => ("Concat", &["a", "b", "a"]),
        "concat-snoc" => ("Concat", &["a", "b", "out"]),
        "apps-nil" => ("Apps", &["f", "xs", "f"]),
        "apps-snoc" => ("Apps", &["f", "xs", "out"]),
        "close-pi-nil" => ("ClosePi", &["e", "xs", "e"]),
        "close-pi-snoc" => ("ClosePi", &["e", "xs", "out"]),
        "close-lam-nil" => ("CloseLam", &["e", "xs", "e"]),
        "close-lam-snoc" => ("CloseLam", &["e", "xs", "out"]),
        "locals-after-nil" | "locals-after-snoc" => ("LocalsAfter", &["xs", "d"]),
        "family-fields-nil" => (
            "FamilyFields",
            &["block", "fields", "domains", "result_indices", "l", "1"],
        ),
        "family-fields-prop" | "family-fields-snoc" => (
            "FamilyFields",
            &[
                "block",
                "fields",
                "domains",
                "result_indices",
                "l",
                "erasable",
            ],
        ),
        "contains-nil" => ("Contains", &["xs", "x", "0"]),
        "contains-snoc" => ("Contains", &["xs", "x", "bit"]),
        "family-hyps-nil" => (
            "FamilyHyps",
            &[
                "block",
                "rec_entries",
                "params",
                "shifted",
                "prefix",
                "motives",
                "min_depth",
                "fields",
                "domains",
                "hyps",
                "calls",
                "recursive_fields",
                "0",
            ],
        ),
        "family-hyps-plain" => (
            "FamilyHyps",
            &[
                "block",
                "rec_entries",
                "params",
                "shifted",
                "prefix",
                "motives",
                "min_depth",
                "fields",
                "domains",
                "hyps",
                "calls",
                "recursive_fields",
                "prior_rec",
            ],
        ),
        "family-hyps-rec" | "family-hyps-erased" => (
            "FamilyHyps",
            &[
                "block",
                "rec_entries",
                "params",
                "shifted",
                "prefix",
                "motives",
                "min_depth",
                "fields",
                "domains",
                "hyps",
                "calls",
                "recursive_fields",
                "1",
            ],
        ),
        "open-tele-nil" => (
            "OpenTele",
            &[
                "t",
                "block",
                "params",
                "raw",
                "index_start",
                "xs",
                "domains",
                "t",
            ],
        ),
        "open-tele-snoc" => (
            "OpenTele",
            &[
                "t",
                "block",
                "params",
                "raw",
                "index_start",
                "xs",
                "domains",
                "result",
            ],
        ),
        "uniform-plain" | "uniform-target" | "uniform-app" | "uniform-lam" | "uniform-pi"
        | "uniform-proj" | "uniform-let" => ("Uniform", &["e", "block", "params", "levels"]),
        "annotation-leaf" | "annotation-const" => ("Annotation", &["e", "e"]),
        "annotation-step" => ("Annotation", &["e", "out"]),
        "array-occurs-nil" => ("ArrayOccurs", &["xs", "block", "0"]),
        "array-occurs-snoc" => ("ArrayOccurs", &["xs", "block", "bit"]),
        "local-absent" => ("LocalAbsent", &["d", "e"]),
        "local-array-absent" => ("LocalArrayAbsent", &["d", "xs"]),
        "locals-array-absent" => ("LocalsArrayAbsent", &["locals", "xs"]),
        "reverse-nil" => ("ArrayReverse", &["xs", "xs"]),
        "reverse-snoc" => ("ArrayReverse", &["xs", "out"]),
        "scope-clear" => ("ScopeClear", &["e", "hidden"]),
        "string-list-nil" | "string-list-cons" => ("StringList", &["s", "i", "xs"]),
        "string-expand" => ("StringExpansion", &["s", "expanded"]),
        _ => return None,
    })
}
