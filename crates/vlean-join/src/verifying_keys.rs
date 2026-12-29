//! The keys of the final verifier: both join verifying keys and the pins they check.
use super::*;

/// Both join verifying keys, with the pins derived from the same key generation.
#[derive(Clone, Serialize, Deserialize)]
pub struct VerifyingKeys {
    pub(crate) first: Vk,
    pub(crate) recursive: Vk,
    pub(crate) pins: ExpectedKeys,
}

/// The keys of this crate's circuits. The test `embedded_keys_match_the_circuits` compares them
/// with generated keys. Run it with `VLEAN_BLESS` set to write them.
static EMBEDDED: &[u8] = include_bytes!("verifying_keys.bin");

impl VerifyingKeys {
    pub fn derive(first: &JoinKey, recursive: &JoinKey) -> Result<Self> {
        Ok(Self {
            first: first.pk.get_vk(),
            recursive: recursive.pk.get_vk(),
            pins: generated_pins(first, recursive)?,
        })
    }

    pub fn embedded() -> Result<Self> {
        Ok(bincode::deserialize(EMBEDDED)?)
    }

    /// The first join key. Both layers share its proof frame.
    pub fn first(&self) -> &Vk {
        &self.first
    }

    pub fn to_bytes(&self) -> Result<Vec<u8>> {
        Ok(bincode::serialize(self)?)
    }

    pub fn is_embedded(&self) -> Result<bool> {
        Ok(self.to_bytes()? == EMBEDDED)
    }
}
