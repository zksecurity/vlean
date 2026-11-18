use super::*;

pub(crate) fn target_key(row: &RuleInstance) -> [u64; 6] {
    [
        "block",
        "rec_entries",
        "params",
        "shifted",
        "prefix",
        "motives",
    ]
    .map(|key| number(&row.fields, key))
}

pub(super) fn hyp_context(row: &RuleInstance) -> [u64; 7] {
    let [block, recs, params, shifted, prefix, motives] = target_key(row);
    [
        block,
        recs,
        params,
        shifted,
        prefix,
        motives,
        number(&row.fields, "min_depth"),
    ]
}

impl Structural {
    pub(super) fn validate_family_hyps(
        &self,
        row: &RuleInstance,
        stores: &Stores<'_>,
    ) -> Result<()> {
        use Fact::*;
        let n = |key| number(&row.fields, key);
        let key = hyp_context(row);
        let (fields, hyps, calls) = (n("fields"), n("hyps"), n("calls"));
        let is_nil = |a| Ok::<_, Error>(stores.expression_arrays.get(a)?.node == ArrayNode::Nil);
        let snoc = |array, prefix, entry| {
            require(
                stores.expression_arrays.get(array)?.node == (ArrayNode::Snoc { prefix, entry }),
                "recursive field fold does not match the recorded array",
            )
        };
        if row.rule == "family-hyps-nil" {
            return require(
                is_nil(fields)? && is_nil(hyps)? && is_nil(calls)?,
                "expected empty induction hypothesis fold",
            );
        }
        let (previous, x) = (n("previous_fields"), n("x"));
        snoc(fields, previous, x)?;
        let ExprNode::Fvar { ty, .. } = stores.expressions.get(x)?.node else {
            return Err(Error("constructor field is not a local".into()));
        };
        let (prev_hyps, prev_calls) = if row.rule == "family-hyps-plain" {
            self.premise(Occurs(ty, n("block"), 0))?;
            (hyps, calls)
        } else {
            let (h, call) = (n("h"), n("recur_call"));
            let (prev_hyps, prev_calls) = (n("previous_hyps"), n("previous_calls"));
            snoc(hyps, prev_hyps, h)?;
            snoc(calls, prev_calls, call)?;
            require(ty == n("domain"), "recursive field domain mismatch")?;
            self.validate_family_hyp(row, stores)?;
            (prev_hyps, prev_calls)
        };
        self.premise(FamilyHyps(key, previous, prev_hyps, prev_calls))
    }

    fn validate_family_hyp(&self, row: &RuleInstance, stores: &Stores<'_>) -> Result<()> {
        use Fact::*;
        let n = |key| number(&row.fields, key);
        let need = |fact| self.premise(fact);
        let expr = |key| Ok::<_, Error>(&stores.expressions.get(n(key))?.node);
        let (args, terminal) = (n("args"), n("terminal"));
        need(LocalsAfter(args, n("min_depth")))?;
        need(ClosePi(terminal, args, n("domain")))?;
        let ExprNode::Sort { level } = *expr("erase_sort")? else {
            return Err(Error("argument domain check must end in a sort".into()));
        };
        require(
            stores.levels.get(level)?.node == LevelNode::Zero,
            "argument domain check must end in Prop",
        )?;
        need(ClosePi(n("erase_sort"), args, n("erased")))?;
        need(Occurs(n("erased"), n("block"), 0))?;

        let target = n("target");
        need(FamilyTarget(
            target_key(row),
            target,
            n("ind_const"),
            n("motive"),
            n("rec_applied"),
            n("nidx"),
        ))?;
        let ExprNode::Const { levels, .. } = *expr("ind_const")? else {
            return Err(Error("recursive field target is not a constant".into()));
        };
        let indices = n("recursive_indices");
        need(Concat(n("params"), indices, n("full_recursive_indices")))?;
        need(Apps(n("ind_const"), n("full_recursive_indices"), terminal))?;
        need(IndApp(
            terminal,
            n("block"),
            target,
            levels,
            n("params"),
            n("nidx"),
        ))?;

        let argument = n("argument");
        need(Apps(n("x"), args, argument))?;
        need(Apps(n("motive"), indices, n("motive_at_ix")))?;
        require(
            *expr("hyp_body")?
                == (ExprNode::App {
                    function: n("motive_at_ix"),
                    argument,
                })
                && matches!(*expr("h")?, ExprNode::Fvar { ty, .. } if ty == n("hyp_ty")),
            "induction hypothesis has incorrect type or argument",
        )?;
        need(ClosePi(n("hyp_body"), args, n("hyp_ty")))?;

        need(Apps(n("rec_applied"), indices, n("rec_at_ix")))?;
        require(
            *expr("call_body")?
                == (ExprNode::App {
                    function: n("rec_at_ix"),
                    argument,
                }),
            "recursive call has incorrect indices or argument",
        )?;
        need(CloseLam(n("call_body"), args, n("recur_call")))
    }
}
