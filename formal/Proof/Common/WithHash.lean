module

public import Reductions.Sponge.Basic

/-!
# Keccak-256 over the model's random permutation
-/

@[expose] public section

open OracleComp OracleSpec

namespace Common

open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **Keccak-256 in the model**: the sponge over `π` (`keccak256With`), one call of `π` per block
of the padded message (`⌊n / 136⌋ + 1` for `n` bytes), its digest's 32 bytes. -/
def keccak256OverPermutation (m : List UInt8) : OracleComp RandomPermutationOracles DigestBytes :=
  Digest256.toBytes <$> keccak256With queryPermutation m

end Common

end
