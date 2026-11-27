use super::*;

pub(super) struct ExpandedMajor {
    pub literal: E,
    pub expanded: E,
    pub ctor: E,
    pub expansion_rank: u64,
    pub reduction: Option<u64>,
}

impl Recording {
    pub(super) fn string_expansion(&mut self, tc: &mut TypeChecker<'_>, s: E) -> R<(E, u64)> {
        let expanded = tc.string_lit_to_constructor(s)?;
        let ExprNode::App(_, list) = tc.env.store.node(expanded) else {
            unreachable!()
        };
        let ExprNode::StrLit(index) = tc.env.store.node(s) else {
            unreachable!()
        };
        let value = tc.env.store.strs[index as usize].clone();
        let p = &tc.env.prims;
        let binding =
            |name: Option<N>| {
                self.constant_fact_rank(name.and_then(|n| tc.env.get(n)).ok_or_else(|| {
                    KernelError::not_applicable("String primitive is unavailable")
                })?)
            };
        let nil_rank = binding(p.list_nil)?;
        let char_rank = binding(p.char)?;
        let cons_rank = binding(p.list_cons)?;
        let of_nat_rank = binding(p.char_of_nat)?;
        let of_list_rank = binding(p.string_of_list)?;
        let mut cells = Vec::new();
        let mut xs = list;
        for scalar in value.chars() {
            let ExprNode::App(_, tail) = tc.env.store.node(xs) else {
                unreachable!("expanded string list")
            };
            cells.push((xs, tail, scalar));
            xs = tail;
        }
        let mut rank = self.push(
            tc,
            "string-list-nil",
            &[
                ("s", s as u64),
                ("xs", xs as u64),
                ("i", cells.len() as u64),
            ],
            &[(0, nil_rank), (1, char_rank)],
            true,
        )?;
        for (i, (xs, tail, scalar)) in cells.into_iter().enumerate().rev() {
            rank = self.push(
                tc,
                "string-list-cons",
                &[
                    ("s", s as u64),
                    ("xs", xs as u64),
                    ("tail", tail as u64),
                    ("i", i as u64),
                    ("scalar", scalar as u64),
                ],
                &[(0, rank), (1, cons_rank), (2, char_rank), (3, of_nat_rank)],
                true,
            )?;
        }
        let (ty, checked) = self.infer(tc, s, false)?;
        rank = self.push(
            tc,
            "string-expand",
            &[
                ("s", s as u64),
                ("expanded", expanded as u64),
                ("list", list as u64),
                ("T", ty as u64),
            ],
            &[(0, rank), (1, of_list_rank), (2, checked)],
            true,
        )?;
        Ok((expanded, rank))
    }
    pub(super) fn string_major(
        &mut self,
        tc: &mut TypeChecker<'_>,
        literal: E,
        mode: Reduction,
    ) -> R<ExpandedMajor> {
        let (expanded, expansion_rank) = self.string_expansion(tc, literal)?;
        let (ctor, reduction) = self.reduce_mode(tc, expanded, mode, &mut Refusal::Other)?;
        Ok(ExpandedMajor {
            literal,
            expanded,
            ctor,
            expansion_rank,
            reduction,
        })
    }
    pub(super) fn string_equality(&mut self, tc: &mut TypeChecker<'_>, a: E, b: E) -> R<u64> {
        let (expanded, rank) = self.string_expansion(tc, a)?;
        let (normalized, red) = self.reduce(tc, expanded, true)?;
        let ExprNode::Const(c, _) = tc.env.store.node(tc.env.store.app_fn(b)) else {
            return Self::unsupported("string equality has no constant head");
        };
        let info = tc
            .env
            .get(c)
            .ok_or_else(|| KernelError::not_applicable("String.ofList is unavailable"))?;
        let mut ps = vec![(0, rank), (3, self.constant_fact_rank(info)?)];
        self.optional_red(expanded, normalized, red, 1, &mut ps)?;
        self.optional_eq(tc, normalized, b, 2, &mut ps)?;
        self.push_defeq(
            tc,
            "defeq-string",
            (a, b),
            vec![
                ("a", a as u64),
                ("b", b as u64),
                ("expanded", expanded as u64),
                ("normalized", normalized as u64),
            ],
            &ps,
            &[(2, normalized, b)],
            false,
        )
    }
}
