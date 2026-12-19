module

public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import VCVio.OracleComp.Constructions.SampleableType
public import Mathlib.Algebra.Algebra.ZMod
public import Scheme.Spec
public import Proof.Common.FieldLaws

/-!
# Algebraic setting for EIP-8479 LeanDA

The base field `K = GF(2^64)` as a `GF(2)`-algebra, the embedding `ι : K →+* F` into
`F = GF(2^128) = K[Y] / (Y^2 + t*Y + 1)`, and the standard `GF(2)`-basis `e_c = t^c` (`c < 16`)
for CompPoly's additive NTT novel polynomial basis.
-/

namespace LeanDa

@[expose] public section

instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; exact Nat.prime_two⟩

instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩

/-- `K` is a `GF(2)`-algebra, being of characteristic two. -/
instance : Algebra (ZMod 2) K := ZMod.algebra K 2

/-- The embedding `K ↪ F` as the constant limb (`ofK`). -/
abbrev ι : K →+* F := algebraMap K F

/-- `e_c = t^c` for `c < 16`, the standard polynomial basis of the additive domain. -/
def basis (c : Fin 16) : K := K.ofBits (2 ^ (c : ℕ))

end

end LeanDa
