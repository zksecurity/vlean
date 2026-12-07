import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
namespace VLean.TermAdmission.ArithmeticCertificate

def run : Except (ConLeche.CheckError × Nat) ConLeche.Env :=
  ConLeche.Cached.checkDecls .verified
    [ArithmeticCertificateData.pin] 4096 ArithmeticCertificateData.declarations

/-- The verified-mode checker accepts the generated v4.36 prelude. -/
def Accepted : Prop := run.isOk = true

end VLean.TermAdmission.ArithmeticCertificate
