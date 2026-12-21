import Scheme.Spec

/-!
# Known-answer tests for `K = GF(2^64)`, `E = GF(2^192)`, and subspace polynomials
-/

namespace leanDA.Tests

open LeanDa LeanVM.Parameters

-- `K` multiplicative inverse and characteristic 2
private def sampleK : K := ⟨0x9e3779b97f4a7c15⟩
#guard sampleK + sampleK == (0 : K)
#guard sampleK * sampleK⁻¹ == (1 : K)

-- `E = K[y] / (y^3 + y + 1)` defining relation, characteristic 2, and inverse
private def yGen : E := E.ofLimbs 0 1 0
#guard yGen * yGen * yGen == E.ofLimbs 1 1 0

private def sampleE : E := E.ofLimbs ⟨0x9e3779b97f4a7c15⟩ ⟨0xf39cc0605cedc835⟩ ⟨0x0f1e2d3c4b5a6978⟩
#guard sampleE + sampleE == (0 : E)
#guard sampleE * sampleE⁻¹ == (1 : E)
#guard yGen * yGen⁻¹ == (1 : E)
#guard (0 : E)⁻¹ == (0 : E)
-- The Frobenius is `a ↦ a^(2^64)`
#guard E.frobenius sampleE == sampleE ^ (2 ^ 64)

-- Normalized subspace polynomials `Ŵ_j(x)` for small `j`
#guard normalizedSubspacePolynomial ⟨0, by decide⟩ (point 5) == ⟨0x0000000000000005⟩
#guard normalizedSubspacePolynomial ⟨1, by decide⟩ (point 7) == ⟨0x0000000000000007⟩
#guard normalizedSubspacePolynomial ⟨3, by decide⟩ (point 19) == ⟨0x0000000000000116⟩
#guard normalizedSubspacePolynomial ⟨7, by decide⟩ (point 300) == ⟨0x0000000100010048⟩

-- `Ŵ_j` vanishes on `0 .. 2^j - 1` and equals `1` at `2^j`
#guard normalizedSubspacePolynomial ⟨4, by decide⟩ (point 15) == (0 : K)
#guard normalizedSubspacePolynomial ⟨4, by decide⟩ (point 16) == (1 : K)

end leanDA.Tests
