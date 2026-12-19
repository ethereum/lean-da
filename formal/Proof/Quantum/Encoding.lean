module

public import Proof.Quantum.Sponge.Keccak
public import Proof.Quantum.Sponge.Hash
public import Proof.LeanDa.Subspace

/-! # Keccak-256 on byte strings as the bit-register sponge -/

@[expose] public section

namespace leanDA.Proof.Quantum

open _root_.Quantum.Sponge leanDA.QuantumBridge Finset
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Common (DigestBytes)

/-- Pack the first 17 lanes of the rate, least significant bits first. -/
def packRate (w : ℕ → UInt64) : KeccakRate :=
  fun j ↦ laneEquiv (w (j / 64)) ⟨j % 64, Nat.mod_lt _ (by decide)⟩

def rateLane (x : KeccakRate) (i : Fin 17) : UInt64 :=
  laneEquiv.symm fun b ↦ x ⟨64 * i + b, by omega⟩

private theorem rateLane_packRate (w : ℕ → UInt64) (i : Fin 17) :
    rateLane (packRate w) i = w i := by
  rw [rateLane, Equiv.symm_apply_eq]
  funext b
  simp only [packRate, show (64 * i.val + b.val) / 64 = i.val by omega,
    show (64 * i.val + b.val) % 64 = b.val by omega]

/-! ## Input blocks -/

def blockOf (data : List UInt8) : KeccakRate := packRate (littleEndianLane data)

/-- Absorb `n` whole blocks and always include the padded final block. -/
def blocksAux : ℕ → List UInt8 → List KeccakRate
  | 0, data => [blockOf (padBlock data)]
  | n + 1, data => blockOf (data.take rate) :: blocksAux n (data.drop rate)

def blocks (m : List UInt8) : List KeccakRate := blocksAux (m.length / rate) m

private theorem length_blocksAux (n : ℕ) (data : List UInt8) :
    (blocksAux n data).length = n + 1 := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp [blocksAux, ih]

theorem length_blocks (m : List UInt8) : (blocks m).length = m.length / 136 + 1 :=
  length_blocksAux _ _

theorem blocks_ne_nil (m : List UInt8) : blocks m ≠ [] := by
  intro h
  have := length_blocks m
  rw [h, List.length_nil] at this
  omega

private theorem blockOf_inj {a b : List UInt8} (ha : a.length = 136) (hb : b.length = 136)
    (h : blockOf a = blockOf b) : a = b := by
  have he : (fun i : Fin 17 ↦ littleEndianLane a i) = (fun i : Fin 17 ↦ littleEndianLane b i) := by
    funext i
    have e := congrArg (fun x ↦ rateLane x i) h
    simpa only [blockOf, rateLane_packRate] using e
  rw [← LeanVM.RpmVcv.lanesBytes_ofFn_leLane a 17 ha, he,
    LeanVM.RpmVcv.lanesBytes_ofFn_leLane b 17 hb]

private theorem blocksAux_inj : ∀ (n : ℕ) {a b : List UInt8}, a.length / 136 = n →
    b.length / 136 = n → blocksAux n a = blocksAux n b → a = b
  | 0, a, b, ha, hb, h => by
    have la : a.length < 136 := by omega
    have lb : b.length < 136 := by omega
    simp only [blocksAux, List.cons.injEq, and_true] at h
    have he := blockOf_inj (LeanVM.RpmVcv.length_padBlock a la)
      (LeanVM.RpmVcv.length_padBlock b lb) h
    rw [← LeanVM.RpmVcv.keccakPadBytes_eq_padBlock a la,
      ← LeanVM.RpmVcv.keccakPadBytes_eq_padBlock b lb] at he
    simpa only [Common.stripPad_keccakPadBytes] using congrArg Common.stripPad he
  | n + 1, a, b, ha, hb, h => by
    simp only [blocksAux, List.cons.injEq, rate] at h
    have h₁ : a.take 136 = b.take 136 :=
      blockOf_inj (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) h.1
    have h₂ : a.drop 136 = b.drop 136 :=
      blocksAux_inj n (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) h.2
    rw [← List.take_append_drop 136 a, ← List.take_append_drop 136 b, h₁, h₂]

theorem blocks_injective : Function.Injective blocks := by
  intro a b h
  have he := congrArg List.length h
  rw [length_blocks, length_blocks, Nat.add_right_cancel_iff] at he
  unfold blocks rate at h
  rw [he] at h
  exact blocksAux_inj _ he rfl h

/-! ## Digest truncation -/

/-- The first four lanes of the rate, serialized in the protocol's digest format. -/
def output (x : KeccakRate) : DigestBytes :=
  Digest256.toBytes (Vector.ofFn fun i : Fin 4 ↦ rateLane x ⟨i, by omega⟩)

private def digestBits (y : DigestBytes) (j : Fin 256) : ZMod 2 :=
  laneEquiv ((LeanDa.digestOfBytes y)[j.val / 64]'(by omega)) ⟨j % 64, by omega⟩

private theorem output_bits (x : KeccakRate) (j : Fin 256) :
    digestBits (output x) j = keccakOut x j := by
  rw [digestBits, output, LeanDa.digestOfBytes_toBytes, Vector.getElem_ofFn, rateLane,
    Equiv.apply_symm_apply]
  unfold keccakOut
  congr 1
  ext
  simp only [Fin.val_castAdd]
  omega

theorem card_output_fiber_le (y : DigestBytes) :
    #(univ.filter fun x ↦ output x = y) ≤ 2 ^ 832 := by
  refine (card_le_card ?_).trans_eq (card_keccakOut_fiber (digestBits y))
  refine monotone_filter_right _ fun x _ hx ↦ ?_
  funext j
  rw [← output_bits x j, hx]

/-- Copy the capacity into the first 512 bits of the rate, setting the rest to zero. -/
def mask (z : KeccakCapacity) : KeccakRate :=
  fun j ↦ if h : j.val < 512 then z ⟨j, h⟩ else 0

private def lowBits (y : KeccakCapacity) : Fin 256 → ZMod 2 :=
  fun j ↦ y (Fin.castAdd 256 j)

private theorem card_lowBits_fiber (b : Fin 256 → ZMod 2) :
    #(univ.filter fun y : KeccakCapacity ↦ lowBits y = b) = 2 ^ 256 := by
  calc _ = #(univ.filter fun p : (Fin 256 → ZMod 2) × (Fin 256 → ZMod 2) ↦ p.1 = b) :=
        card_equiv (Fin.appendEquiv (α := ZMod 2) 256 256).symm fun y ↦ by
          simp only [mem_filter, mem_univ, true_and]
          rfl
    _ = Fintype.card (Fin 256 → ZMod 2) := card_filter_fst_eq b
    _ = 2 ^ 256 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For a fixed rate and capacity offset, the digest fixes the low 256 bits of the mask. -/
theorem card_mask_fiber_le (x : KeccakRate) (z : KeccakCapacity) (d : DigestBytes) :
    #(univ.filter fun y ↦ output (x + mask (z + y)) = d) ≤ 2 ^ 256 := by
  refine (card_le_card ?_).trans_eq
    (card_lowBits_fiber (digestBits d - (keccakOut x + lowBits z)))
  refine monotone_filter_right _ fun y _ hy ↦ ?_
  funext j
  rw [← hy, Pi.sub_apply, output_bits, eq_sub_iff_add_eq', Pi.add_apply, add_assoc]
  simp only [keccakOut, Pi.add_apply, mask, Fin.val_castAdd, show j.val < 512 by omega,
    ↓reduceDIte, lowBits]
  rfl

private theorem output_state (s : KeccakState) :
    output (keccakStateEquiv s).1 = Digest256.toBytes
      #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] := by
  change output (packRate (Keccak.lane s)) = _
  simp only [output, rateLane_packRate]
  rfl

/-! ## Absorption in bit coordinates -/

private theorem keccakStateEquiv_zero : keccakStateEquiv (Vector.replicate 25 0) = (0, 0) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show 17 + (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]

private theorem keccakStateEquiv_xorBlock (s : KeccakState) (block : List UInt8) :
    keccakStateEquiv (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      ((keccakStateEquiv s).1 + blockOf block, (keccakStateEquiv s).2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega), ite_eq_left (by simp only; omega), laneEquiv_xor]
    rfl
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (17 + j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega), ite_eq_right (by simp only; omega)]
    rfl

private theorem keccakStateEquiv_absorbBlockWith (σ : Equiv.Perm KeccakState) (s : KeccakState)
    (block : List UInt8) :
    keccakStateEquiv (absorbBlockWith (m := Id) (fun x ↦ pure (σ x)) s block) =
      absorbStep (keccakStateEquiv.permCongr σ) (keccakStateEquiv s) (blockOf block) := by
  rw [absorbStep, Equiv.permCongr_apply, ← keccakStateEquiv_xorBlock, Equiv.symm_apply_apply]
  rfl

private theorem keccakStateEquiv_absorbWith (σ : Equiv.Perm KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
      keccakStateEquiv (absorbWith (m := Id) (fun x ↦ pure (σ x)) n s data) =
        (blocksAux n data).foldl (absorbStep (keccakStateEquiv.permCongr σ)) (keccakStateEquiv s)
  | 0, s, data => keccakStateEquiv_absorbBlockWith σ s (padBlock data)
  | n + 1, s, data => by
    rw [blocksAux, List.foldl_cons, ← keccakStateEquiv_absorbBlockWith,
      ← keccakStateEquiv_absorbWith σ n]
    rfl

theorem keccak256With_eq_spongeHash (σ : Equiv.Perm KeccakState) (m : List UInt8) :
    (Id.run (keccak256With (fun x ↦ pure (σ x)) m)).toBytes =
      output (spongeHash (keccakStateEquiv.permCongr σ) (blocks m)) := by
  let s := absorbWith (m := Id) (fun x ↦ pure (σ x)) (m.length / rate) (Vector.replicate 25 0) m
  refine (output_state s).symm.trans ?_
  unfold s
  rw [keccakStateEquiv_absorbWith, keccakStateEquiv_zero]
  rfl

end leanDA.Proof.Quantum

end
