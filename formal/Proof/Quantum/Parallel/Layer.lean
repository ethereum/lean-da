module

public import Model.Quantum.RandomPermutationModel
public import Proof.Quantum.Parallel.Slot

/-! Run the slots in succession on a fixed register, leaving the caller's frame untouched. -/

public section

namespace leanDA.Proof.Quantum.Parallel

open _root_.Quantum QuantumRuntime IPFunctor QuantumBridge Model.Quantum LeanVM.Semantics

variable {P : ℕ} {A : QReg}

private theorem encode_xor (x y : KeccakState) :
    keccakStateEquiv (x.zipWith (· ^^^ ·) y) = keccakStateEquiv x + keccakStateEquiv y := by
  have lane (i : ℕ) (hi : i < 25) :
      Keccak.lane (x.zipWith (· ^^^ ·) y) i = Keccak.lane x i ^^^ Keccak.lane y i := by
    simp only [lane_eq_getElem _ i hi, Vector.getElem_zipWith]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  all_goals
    change laneEquiv (Keccak.lane (x.zipWith (· ^^^ ·) y) _) _ = _
    rw [lane _ (by omega), laneEquiv_xor]
    rfl

private def encode : Slot ≃ Wire :=
  (Equiv.refl Bool).prodCongr (keccakStateEquiv.prodCongr keccakStateEquiv)

private theorem encode_oracle (φ : Equiv.Perm State) (s : Fin P → Slot) (j : Fin P) :
    encode (permutationOracle P (keccakStateEquiv.permCongr.symm φ) s j) =
      (let (b,x,y) := encode (s j); (b,x,y + if b then φ.symm x else φ x)) := by
  rcases h : s j with ⟨_ | _, x, y⟩ <;>
    simp [encode, permutationOracle, h, encode_xor, Equiv.permCongr_def]

abbrev Register (P : ℕ) (E : QReg) := QReg.of ((Fin P → Slot) × E)

variable (E : QReg)

private abbrev Others (j : Fin P) := QReg.of (({i : Fin P // i ≠ j} → Slot) × E)

private def layout (j : Fin P) : Register P E ≃ Wire × Others E j :=
  ((Equiv.piSplitAt j (fun _ ↦ Slot)).prodCongr (Equiv.refl E)).trans
    ((Equiv.prodAssoc _ _ _).trans (encode.prodCongr (Equiv.refl _)))

private def first (σ : Equiv.Perm KeccakState) (k : ℕ) (a : Register P E) : Register P E :=
  (fun i ↦ if i.val < k then permutationOracle P σ a.1 i else a.1 i, a.2)

private noncomputable def serial : (k : ℕ) → k ≤ P → Block (Register P E)
  | 0, _ => QuantumComp₂.pure ()
  | k+1, hk => (serial k (Nat.le_of_succ_le hk)).bind fun _ ↦ slot (layout E ⟨k,hk⟩)

private theorem serial_bound (k : ℕ) (hk : k ≤ P) :
    QuantumComp.IsTotalQueryBound (serial E k hk) (4 * k) := by
  induction k with
  | zero => exact IFreeM.isChargeBound_pure _ _
  | succ k ih =>
    rw [Nat.mul_succ]
    exact FreeM₂.isChargeBound_bind (ih (Nat.le_of_succ_le hk)) fun _ ↦ slot_bound (layout E ⟨k,hk⟩)

private theorem serial_correct (φ : Equiv.Perm State) (k : ℕ) (hk : k ≤ P) :
    Implements φ (serial E k hk) (Equiv.refl _) (first E (keccakStateEquiv.permCongr.symm φ) k) := by
  induction k with
  | zero =>
    refine ⟨Equiv.refl _, ?_, fun a ↦ by simp [first]⟩
    rw [SubInstrument.relabel_refl, SubInstrument.frame_pure]
    exact run₂_pure _ _ _
  | succ k ih =>
    let j : Fin P := ⟨k,hk⟩
    obtain ⟨p,hp,ep⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨q,hq,eq⟩ := slot_correct (layout E j) φ
    refine ⟨p.trans q, ?_, ?_⟩
    · rw [serial, run₂_bind, hp, hq, ← SubInstrument.frame_bind, SubInstrument.relabel_bind_relabel]
    · intro a
      apply (layout E j).injective
      have epa : p a = first E (keccakStateEquiv.permCongr.symm φ) k a := ep a
      rw [Equiv.refl_apply, Equiv.trans_apply, eq, epa]
      refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) rfl)
      · symm
        let σ := keccakStateEquiv.permCongr.symm φ
        change encode ((first E σ (k+1) a).1 j) =
          (let (b,x,y) := encode ((first E σ k a).1 j); (b,x,y + if b then φ.symm x else φ x))
        simp only [first, show ¬ j.val < k from Nat.lt_irrefl k,
          show j.val < k+1 from Nat.lt_succ_self k, ↓reduceIte]
        exact encode_oracle φ a.1 j
      · have hi : i.val.val ≠ k := fun h ↦ i.property (Fin.ext h)
        change (first E _ k a).1 i.val = (first E _ (k+1) a).1 i.val
        simp only [first, show i.val.val < k+1 ↔ i.val.val < k by omega]

/-- The serial implementation of a single query, including the adversary's chosen layout. -/
noncomputable def layer (ℓ : A ≃ (Fin P → Slot) × E) : QComp Scalar A (Register P E) Unit :=
  (QComp.act (B := Register P E) (SubInstrument.relabel ℓ)).bind fun _ ↦ serial E P le_rfl

theorem layer_bound (ℓ : A ≃ (Fin P → Slot) × E) :
    QuantumComp.IsTotalQueryBound (layer E ℓ) (4 * P) :=
  ⟨Nat.zero_le _, fun _ ↦ serial_bound E P le_rfl⟩

theorem run_layer (φ : Equiv.Perm State) (ℓ : A ≃ (Fin P → Slot) × E) :
    (_root_.Quantum.permutationRuntime φ).run₂ .instruments (layer E ℓ) =
      (adversaryRuntime P (keccakStateEquiv.permCongr.symm φ)).queryStep () E ℓ := by
  let σ := keccakStateEquiv.permCongr.symm φ
  obtain ⟨p,hp,ep⟩ := serial_correct E φ P le_rfl
  have h : p = (permutationOracle P σ).prodCongr (Equiv.refl E) := by
    apply Equiv.ext
    intro a
    refine (ep a).trans (Prod.ext (funext fun i ↦ ?_) rfl)
    simp only [Equiv.refl_apply, first, ite_eq_left i.isLt]
    rfl
  have step : (adversaryRuntime P σ).step () =
      (SubInstrument.relabel (permutationOracle P σ)).frame (adversaryRuntime P σ).D := rfl
  have hout {X Y : Type} [Fintype X] [Fintype Y] (out : SubInstrument X Y Unit) (r : Unit) :
      (out.bind fun _ ↦ SubInstrument.pure r) = out := by
    cases r
    exact SubInstrument.bind_pure _
  rw [layer, run₂_act_bind, hp, h, queryStep, step]
  simp only [hout, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
  congr 1

end leanDA.Proof.Quantum.Parallel
