module

public import Model.Quantum.Adversary
public import Scheme.Spec

/-! # EIP-8479 security games with quantum permutation queries

The adversary returns classical data. The verifier is deterministic, so we evaluate it directly
at the same sampled permutation rather than measure a separate oracle program. Only adversary
rounds count towards `q`; each round acts coherently on `P` slots.
-/

@[expose] public section

namespace leanDA.Model.Quantum

open LeanDa LeanVM.Protocol
open scoped ENNReal

abbrev PositionOutput := Digest256 × Fin cellsPerRow × Cell × CellOpening × Cell × CellOpening
abbrev MembershipOutput (r : ℕ) := (Fin r → Digest256) × (Fin r → Row)

/-- Two distinct cells at the same column verify against the same commitment. -/
def positionWin (σ : KeccakState → KeccakState) (out : PositionOutput) : Bool :=
  let (root, col, cell, opening, cell', opening') := out
  decide (cell ≠ cell') &&
    Id.run (verifyCellWith (fun x ↦ pure (σ x)) root col cell opening) &&
    Id.run (verifyCellWith (fun x ↦ pure (σ x)) root col cell' opening')

/-- The batch relation accepts although at least one extended blob is not a codeword or the
recomputed per-blob Merkle roots differ from the declared root list. -/
noncomputable def membershipWin (σ : KeccakState → KeccakState) {r : ℕ}
    (out : MembershipOutput r) : Bool := by
  classical
  let res := Id.run (relationWithRoots (fun x ↦ pure (σ x)) out.1 out.2)
  exact res.1 && decide (¬ IsCodewordBatch out.2 ∨ res.2 ≠ List.ofFn out.1)

noncomputable def positionBindingGame {P : ℕ} (a : Adversary P PositionOutput) : ℝ≥0∞ :=
  runAdversary a fun σ ↦ positionWin σ

noncomputable def membershipGame {P r : ℕ} (a : Adversary P (MembershipOutput r)) : ℝ≥0∞ :=
  runAdversary a fun σ ↦ membershipWin σ

def PositionBinding (P q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Adversary P PositionOutput, QueryBound a q → positionBindingGame a ≤ bound

def MembershipSound (r P q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Adversary P (MembershipOutput r), QueryBound a q → membershipGame a ≤ bound

/-- `T` bounds the total compressed queries, `n` the bad digest count for one new message,
and `l` the verifier's permutation calls. The terms charge exceptional permutations,
compressed database transitions, and reading the verifier transcript, respectively. -/
noncomputable def qrpmBound (T n l : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 777 +
    6 * (T : ℝ≥0∞) ^ 2 * (((54 * (T + 1) ^ 3 + n * 2 ^ 256 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
    2 * ((l : ℝ≥0∞) / 2 ^ 1088 + 2 * (l : ℝ≥0∞) / 2 ^ 512)

end leanDA.Model.Quantum
