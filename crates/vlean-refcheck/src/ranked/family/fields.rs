use super::*;
use crate::structural::target_key;

impl Replay<'_, '_> {
    pub(in crate::ranked) fn family_hyps(&self) -> Result<Fact> {
        let row = self.row;
        let stores = self.stores;
        let n = |key| self.n(key);
        let [block, recs, params, shifted, prefix, motives] = target_key(row);
        let key = [
            block,
            recs,
            params,
            shifted,
            prefix,
            motives,
            n("min_depth"),
        ];
        let (fields, domains, hyps, calls) = (n("fields"), n("domains"), n("hyps"), n("calls"));
        let recursive_fields = n("recursive_fields");
        let is_nil = |a| Ok::<_, Error>(stores.expression_arrays.get(a)?.node == ArrayNode::Nil);
        let snoc = |array, prefix, entry| {
            require(
                stores.expression_arrays.get(array)?.node == (ArrayNode::Snoc { prefix, entry }),
                "recursive field fold does not match the recorded array",
            )
        };
        let recur = if row.rule == "family-hyps-nil" {
            require(
                is_nil(fields)?
                    && is_nil(domains)?
                    && is_nil(hyps)?
                    && is_nil(calls)?
                    && is_nil(recursive_fields)?,
                "expected empty induction hypothesis fold",
            )?;
            0
        } else {
            let (previous, x, prior) = (n("previous_fields"), n("x"), n("prior_rec"));
            snoc(fields, previous, x)?;
            require(
                matches!(stores.expressions.get(x)?.node, ExprNode::Fvar { .. }),
                "constructor field is not a local",
            )?;
            let (ty, previous_domains) = (n("domain"), n("previous_domains"));
            snoc(domains, previous_domains, ty)?;
            let prior_recursive = if row.rule == "family-hyps-rec" {
                let prior_recursive = n("previous_recursive_fields");
                snoc(recursive_fields, prior_recursive, x)?;
                prior_recursive
            } else {
                recursive_fields
            };
            let walked = if row.rule == "family-hyps-plain" {
                ty
            } else {
                self.structural
                    .locals_absent(stores, prior_recursive, n("argument_domains"))?;
                n("terminal")
            };
            require(
                is_nil(n("nil"))?,
                "walked field must start with an empty array",
            )?;
            snoc(n("subject"), n("nil"), walked)?;
            self.structural
                .locals_absent(stores, prior_recursive, n("subject"))?;
            let (prev_hyps, prev_calls, recur) = match row.rule.as_str() {
                "family-hyps-plain" => {
                    self.structural
                        .premise(StructuralFact::Occurs(ty, block, 0))?;
                    (hyps, calls, prior)
                }
                "family-hyps-erased" => {
                    self.check_field_view()?;
                    self.structural
                        .premise(StructuralFact::Occurs(n("terminal"), block, 0))?;
                    (hyps, calls, 1)
                }
                "family-hyps-rec" => {
                    self.check_field_view()?;
                    let (prev_hyps, prev_calls) = (n("previous_hyps"), n("previous_calls"));
                    snoc(hyps, prev_hyps, n("h"))?;
                    snoc(calls, prev_calls, n("recur_call"))?;
                    self.validate_family_hyp()?;
                    (prev_hyps, prev_calls, 1)
                }
                _ => return Err(Error("invalid recursive field fold".into())),
            };
            self.premise(
                0,
                Fact::FamilyHyps(
                    key,
                    previous,
                    previous_domains,
                    prev_hyps,
                    prev_calls,
                    prior_recursive,
                    prior,
                ),
            )?;
            recur
        };
        Ok(Fact::FamilyHyps(
            key,
            fields,
            domains,
            hyps,
            calls,
            recursive_fields,
            recur,
        ))
    }

    fn check_field_view(&self) -> Result<()> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let (block, args, cursor, terminal) = (n("block"), n("args"), n("cursor"), n("terminal"));
        let ty = n("domain");
        need(Occurs(ty, block, 1))?;
        need(Uniform(ty, block, n("params"), n("shifted")))?;
        require(
            self.stores.expression_arrays.get(n("nil"))?.node == ArrayNode::Nil,
            "recursive field telescope must start empty",
        )?;
        self.premise(
            1,
            Fact::OpenTele(
                ty,
                block,
                n("nil"),
                0,
                0,
                args,
                n("argument_domains"),
                cursor,
            ),
        )?;
        self.optional_red(2, cursor, terminal)?;
        need(LocalsAfter(args, n("min_depth")))?;
        need(ArrayOccurs(n("argument_domains"), block, 0))
    }

    fn validate_family_hyp(&self) -> Result<()> {
        use StructuralFact::*;
        let n = |key| self.n(key);
        let need = |fact| self.structural.premise(fact);
        let expr = |key| Ok::<_, Error>(&self.stores.expressions.get(n(key))?.node);
        let (args, terminal) = (n("args"), n("terminal"));
        let target = n("target");
        need(FamilyTarget(
            target_key(self.row),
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
