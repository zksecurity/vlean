import Spec.ArithmeticCertificate.Accepted
import Spec.StringCertificate.Data

set_option autoImplicit false
namespace VLean.TermAdmission.StringCertificate

def run : Except (ConLeche.CheckError × Nat) ConLeche.Env :=
  ConLeche.Cached.checkDecls .verified [ArithmeticCertificateData.pin] 4096
    (ArithmeticCertificateData.declarations ++ StringCertificateData.declarations)

/-- The verified-mode checker accepts the arithmetic prelude and its string extension. -/
def Accepted : Prop := run.isOk = true

end VLean.TermAdmission.StringCertificate
