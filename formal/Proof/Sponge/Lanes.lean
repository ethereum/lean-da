module

public import Reductions.Sponge.Lanes
public import Proof.Bytes
public import Proof.Common.Sponge

@[expose] public section

/-!
# SHAKE256 as the generic sponge, on lanes

The split state and SHAKE256's padding into blocks of lanes are defined in
`Reductions/Sponge/Lanes.lean`. The split is a bijection of the `25` lanes and the split state
(`stateEquiv`) for `d ≤ 17`. Absorbing a message with `absorbWith` is the generic
sponge's `absorbAll` of its padding (`absorbWith_eq`), so the hash (`hashWith`, `d = 5`) and the
first `d ≤ 17` lanes of SHAKE256 (`shake256With`) are the generic sponge's output
(`hashWith_eq`, `shake256With_eq`). The padding is injective (`shakePad_injective`), so it has a
decoder that makes it lawful.
-/

open OracleComp OracleSpec

namespace leanDA.Sponge

open Common
open LeanVM.Semantics (KeccakState)
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol.KeccakHash (littleEndianLane absorbBlockWith padBlock absorbWith hashWith
  squeezeWith shake256With rate padFirst padLast wordBytes)
open LeanDa.Bytes (bytesLane bytes8_or wordBytes_injective)

/-! ## Lanes XOR lanewise -/

instance (n : ℕ) : XorCancel (Vector UInt64 n) where
  xor_cancel a b := by
    apply Vector.ext
    intro i hi
    change (Vector.zipWith (· ^^^ ·) a (Vector.zipWith (· ^^^ ·) a b))[i] = b[i]
    simp only [Vector.getElem_zipWith]
    rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

theorem getElem_xor {n : ℕ} (a b : Vector UInt64 n) (i : ℕ) (h : i < n) :
    (a ^^^ b)[i] = a[i] ^^^ b[i] := by
  change (Vector.zipWith (· ^^^ ·) a b)[i] = _
  simp

/-! ## The state, split -/

variable {d : ℕ}

theorem lane_eq (s : KeccakState) (i : ℕ) (h : i < 25) : lane s i = s[i] := by
  simp [lane, Array.getD_eq_getD_getElem?, h]

theorem ofState_toState (s : KeccakState) : ofState d (toState d s) = s := by
  apply Vector.ext
  intro i hi
  simp only [ofState, toState, Vector.getElem_ofFn]
  split_ifs with h1 h2
  · exact lane_eq s i hi
  · rw [lane_eq _ _ (by omega)]; congr 1; omega
  · rw [lane_eq _ _ (by omega)]; congr 1; omega

theorem toState_ofState (hd : d ≤ 17) (x : State d) : toState d (ofState d x) = x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  simp only [toState, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply Vector.ext <;> intro i hi <;>
    simp only [Vector.getElem_ofFn] <;> rw [lane_eq _ _ (by omega)] <;>
    simp only [ofState, Vector.getElem_ofFn]
  · simp [hi]
  · simp only [show ¬(d + i < d) by omega, show d + i < 17 by omega, ↓reduceDIte]
    congr 1; omega
  · simp only [show ¬(17 + i < d) by omega, show ¬(17 + i < 17) by omega, ↓reduceDIte]
    congr 1; omega

/-- The bijection of the `25` lanes and the split state. -/
def stateEquiv (hd : d ≤ 17) : KeccakState ≃ State d where
  toFun := toState d
  invFun := ofState d
  left_inv := ofState_toState
  right_inv := toState_ofState hd

/-! ## Blocks -/

/-- Absorbing a block of bytes is absorbing its lanes into the split state. -/
theorem toState_absorb (hd : d ≤ 17) (s : KeccakState) (block : List UInt8) :
    toState d (Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then lane s i ^^^ littleEndianLane block i else lane s i) =
      absorb (toState d s) (laneBlock d block) := by
  simp only [toState, absorb, rxor, laneBlock, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply Vector.ext <;> intro i hi
  · rw [getElem_xor]
    simp only [Vector.getElem_ofFn]
    rw [lane_eq _ _ (by omega), Vector.getElem_ofFn]
    split <;> first | rfl | (exfalso; simp at *; omega)
  · rw [getElem_xor]
    simp only [Vector.getElem_ofFn]
    rw [lane_eq _ _ (by omega), Vector.getElem_ofFn]
    split <;> first | rfl | (exfalso; simp at *; omega)
  · simp only [Vector.getElem_ofFn]
    rw [lane_eq _ _ (by omega), Vector.getElem_ofFn]
    split <;> first | rfl | (exfalso; simp at *)

/-! ## Absorbing -/

section Absorb

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **Absorbing is the generic sponge's absorbing of the padding.** -/
theorem absorbWith_eq (hd : d ≤ 17) (π : KeccakState → m KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
      toState d <$> absorbWith π n s data = absorbAll (splitPerm π) (toState d s) (padBlocks d n data)
  | 0, s, data => by
    simp only [absorbWith, absorbBlockWith, padBlocks, absorbAll_cons, absorbAll_nil, bind_pure,
      splitPerm, ← toState_absorb hd, ofState_toState]
  | n + 1, s, data => by
    simp only [absorbWith, absorbBlockWith, padBlocks, absorbAll_cons, map_bind, splitPerm,
      ← toState_absorb hd, ofState_toState, bind_map_left]
    refine bind_congr fun y ↦ ?_
    exact absorbWith_eq hd π n y _

/-- **The hash is the generic sponge's output**, with the digest the first `5` lanes. -/
theorem hashWith_eq (π : KeccakState → m KeccakState) (data : List UInt8) :
    hashWith π data = spongeWith ⟨shakePad 5, fun _ ↦ none⟩ iv (splitPerm π) data := by
  rw [spongeWith]
  change _ = SpState.out <$> absorbAll _ _ (padBlocks 5 (data.length / rate) data)
  unfold iv
  rw [← absorbWith_eq (by norm_num), hashWith, map_eq_bind_pure_comp, bind_map_left]
  refine bind_congr fun st ↦ ?_
  simp only [Function.comp_apply, SpState.out, toState]
  congr 1

/-- **The first `d ≤ 17` lanes of SHAKE256 are the generic sponge's output.** -/
theorem shake256With_eq (hd : d ≤ 17) (π : KeccakState → m KeccakState) (data : List UInt8) :
    shake256With π d data =
      (fun out : Out d ↦ out.toList) <$>
        spongeWith ⟨shakePad d, fun _ ↦ none⟩ iv (splitPerm π) data := by
  rw [spongeWith]
  change _ = _ <$> (SpState.out <$> absorbAll _ _ (padBlocks d (data.length / rate) data))
  unfold iv
  rw [← absorbWith_eq hd, shake256With, Functor.map_map, Functor.map_map,
    map_eq_bind_pure_comp]
  refine bind_congr fun st ↦ ?_
  rw [show (d - 1) / 17 = 0 by omega]
  simp only [squeezeWith, pure_bind, Function.comp_apply, SpState.out, toState]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp

end Absorb

end leanDA.Sponge

end
