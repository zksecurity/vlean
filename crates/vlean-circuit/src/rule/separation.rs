use super::*;

impl Rule<'_> {
    pub(super) fn need_locals_absent(&mut self, locals: E, xs: E) {
        let [has_locals, ..] = self.ea(locals.clone());
        let [has_terms, ..] = self.ea(xs.clone());
        let both = self.s.and(has_locals, has_terms);
        let gate = self.s.and(self.g.clone(), both);
        self.s.lookup(Bus::LocalsArrayAbsent, [locals, xs], gate);
    }

    pub(super) fn local_absence(&mut self, rule: &str) {
        match rule {
            "local-absent" => {
                let (d, e) = (self.n("d"), self.n("e"));
                let node = expression(&mut self.s, &self.g, e.clone());
                let [a, b, z] = node.fields;
                let below = self.s.less_than(&self.g, d.clone(), node.fvb);
                let visit = self.s.and(self.g.clone(), below);
                let mut binary = c(0);
                let mut third = c(0);
                for kind in [FVAR, APP, LAM, PI, LET, PROJ] {
                    let is_kind = self.s.is_zero(&visit, node.kind.clone() - c(kind));
                    let gate = self.s.and(visit.clone(), is_kind);
                    match kind {
                        FVAR => {
                            let hit = self.s.is_zero(&gate, a.clone() - d.clone());
                            self.s.eq(gate, hit, c(0));
                        }
                        PROJ => third = third + gate,
                        LET => {
                            binary = binary + gate.clone();
                            third = third + gate;
                        }
                        _ => binary = binary + gate,
                    }
                }
                self.s
                    .lookup(Bus::LocalAbsent, [d.clone(), a], binary.clone());
                self.s.lookup(Bus::LocalAbsent, [d.clone(), b], binary);
                self.s.lookup(Bus::LocalAbsent, [d.clone(), z], third);
                self.give(Bus::LocalAbsent, [d, e]);
            }
            "local-array-absent" => {
                let (d, xs) = (self.n("d"), self.n("xs"));
                let [more, prefix, entry, ..] = self.ea(xs.clone());
                let gate = self.s.and(self.g.clone(), more);
                self.s
                    .lookup(Bus::LocalArrayAbsent, [d.clone(), prefix], gate.clone());
                self.s.lookup(Bus::LocalAbsent, [d.clone(), entry], gate);
                self.give(Bus::LocalArrayAbsent, [d, xs]);
            }
            "locals-array-absent" => {
                let (locals, xs) = (self.n("locals"), self.n("xs"));
                let [more, prefix, entry, ..] = self.ea(locals.clone());
                let gate = self.s.and(self.g.clone(), more);
                let var = expression(&mut self.s, &gate, entry);
                self.s.eq(gate.clone(), var.kind, c(FVAR));
                self.s
                    .lookup(Bus::LocalsArrayAbsent, [prefix, xs.clone()], gate.clone());
                self.s.lookup(
                    Bus::LocalArrayAbsent,
                    [var.fields[0].clone(), xs.clone()],
                    gate,
                );
                self.give(Bus::LocalsArrayAbsent, [locals, xs]);
            }
            _ => unreachable!("local absence rule"),
        }
    }
}
