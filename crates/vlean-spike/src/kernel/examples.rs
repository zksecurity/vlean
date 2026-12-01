use super::witness::{Builder, RedFact};

pub struct Terms {
    pub t: u32,
    pub id: u32,
    pub y: u32,
    pub c0: u32,
}

pub fn base(b: &mut Builder) -> Terms {
    let t = b.cnst(9);
    let v0 = b.bvar(0);
    let id = b.lam(t, v0);
    let y = b.cnst(1);
    let c0 = b.cnst(0);
    b.import(0, id);
    Terms { t, id, y, c0 }
}

pub fn full() -> Builder {
    let mut b = Builder::new();
    let Terms { t, y, c0, .. } = base(&mut b);
    let e = b.app(c0, y);
    let d = b.delta(c0);
    let h = b.head(e, d);
    let be = b.beta(h.out);
    let tr = b.trans(h, be);
    b.export(tr);

    let v0 = b.bvar(0);
    let v1 = b.bvar(1);
    let body = b.app(v1, v0);
    let inner = b.lam(t, body);
    let k = b.lam(t, inner);
    let e2 = b.app(k, y);
    let r2 = b.beta(e2);
    b.export(r2);
    b
}

pub fn beta_only(arg_slot: u32) -> Builder {
    let mut b = Builder::new();
    let Terms { id, .. } = base(&mut b);
    let y = b.cnst(arg_slot);
    let e = b.app(id, y);
    let r = b.beta(e);
    b.export(r);
    b
}

pub fn omega(b: &mut Builder, t: u32) -> (u32, RedFact) {
    let v0 = b.bvar(0);
    let body = b.app(v0, v0);
    let w = b.lam(t, body);
    let om = b.app(w, w);
    let f = b.beta(om);
    assert_eq!(f.out, om);
    (om, f)
}
