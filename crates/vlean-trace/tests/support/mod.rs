use vlean_cert::Certificate;

pub fn check_ranked_premises(cert: &Certificate) {
    vlean_refcheck::check(cert).expect("recorded certificate must replay");
}
