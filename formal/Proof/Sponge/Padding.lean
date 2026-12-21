module

public import Proof.Sponge.Lanes

@[expose] public section

/-!
# SHAKE256's padding is injective

A block of `136` bytes is determined by its `17` lanes (`laneBlock_injective`), and the padded last
block by the `0` to `135` bytes it holds (`padBlock_injective`); so a message is determined by its
padding (`shakePad_injective`). The padding with the decoder that inverts it on its image
(`shakePadding`) is lawful.
-/

open OracleComp OracleSpec

namespace leanDA.Sponge

open Common
open LeanVM.Protocol.KeccakHash (littleEndianLane padBlock rate padFirst padLast wordBytes)
open LeanDa.Bytes (bytesLane bytes8_or)

/-! ## Lanes and bytes -/

/-- `littleEndianLane` reads the eight bytes from `8i` as `bytesLane` does. -/
theorem leLane_eq_bytesLane (bs : List UInt8) (i : ℕ) :
    littleEndianLane bs i = bytesLane (bs.drop (8 * i)) := by
  apply UInt64.toNat_inj.mp
  have hb : ∀ k, (bs[8 * i + k]?.getD 0).toNat < 256 := fun k ↦ UInt8.toNat_lt _
  have e : ∀ k, (bs.drop (8 * i)).getD k 0 = bs.getD (8 * i + k) 0 := fun k ↦ by
    simp [List.getD_eq_getElem?_getD]
  simp only [littleEndianLane, bytesLane, e, List.range_succ, List.range_zero, List.nil_append,
    List.foldl_append, List.foldr_append, List.foldl_cons, List.foldl_nil, List.foldr_cons,
    List.foldr_nil, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    List.getD_eq_getElem?_getD, UInt64.zero_or]
  have h0 := hb 0
  simp only [Nat.add_zero] at h0
  have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have h6 := hb 6; have h7 := hb 7
  generalize (bs[8 * i]?.getD 0).toNat = x0 at *
  generalize (bs[8 * i + 1]?.getD 0).toNat = x1 at *
  generalize (bs[8 * i + 2]?.getD 0).toNat = x2 at *
  generalize (bs[8 * i + 3]?.getD 0).toNat = x3 at *
  generalize (bs[8 * i + 4]?.getD 0).toNat = x4 at *
  generalize (bs[8 * i + 5]?.getD 0).toNat = x5 at *
  generalize (bs[8 * i + 6]?.getD 0).toNat = x6 at *
  generalize (bs[8 * i + 7]?.getD 0).toNat = x7 at *
  simp only [Nat.shiftLeft_eq, Nat.mul_zero, Nat.add_zero]
  norm_num
  exact bytes8_or h0 h1 h2 h3 h4 h5 h6 h7

/-- The bytes of `bytesLane b` are the first eight of `b`, missing ones `0`. -/
theorem wordBytes_bytesLane (b : List UInt8) :
    wordBytes (bytesLane b) = (List.range 8).map fun k ↦ b.getD k 0 := by
  have hb : ∀ k, (b.getD k 0).toNat < 256 := fun k ↦ UInt8.toNat_lt _
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
  have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  simp only [wordBytes, bytesLane, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.cons_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;>
    generalize (b.getD 0 0).toNat = x0 at * <;>
    generalize (b.getD 1 0).toNat = x1 at * <;>
    generalize (b.getD 2 0).toNat = x2 at * <;>
    generalize (b.getD 3 0).toNat = x3 at * <;>
    generalize (b.getD 4 0).toNat = x4 at * <;>
    generalize (b.getD 5 0).toNat = x5 at * <;>
    generalize (b.getD 6 0).toNat = x6 at * <;>
    generalize (b.getD 7 0).toNat = x7 at * <;>
    norm_num <;> omega

/-- The bytes of `littleEndianLane bs i` are bytes `8i` to `8i + 7` of `bs`, missing ones `0`. -/
theorem wordBytes_leLane (bs : List UInt8) (i : ℕ) :
    wordBytes (littleEndianLane bs i) = (List.range 8).map fun k ↦ bs.getD (8 * i + k) 0 := by
  rw [leLane_eq_bytesLane, wordBytes_bytesLane]
  refine List.map_congr_left fun k _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

/-- Byte `j` of a list is byte `j % 8` of its lane `j / 8`. -/
theorem getD_eq_lane (bs : List UInt8) (j : ℕ) :
    bs.getD j 0 = (wordBytes (littleEndianLane bs (j / 8))).getD (j % 8) 0 := by
  rw [wordBytes_leLane]
  have hk : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  rw [show 8 * (j / 8) + j % 8 = j by omega]

/-- Two lists of one length with the same bytes are equal. -/
theorem eq_of_getD {l l' : List UInt8} (hlen : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j 0 = l'.getD j 0) : l = l' := by
  apply List.ext_getElem hlen
  intro j h1 h2
  have := h j h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-! ## Blocks -/

variable {d : ℕ}

/-- **A block of `136` bytes is determined by its lanes.** -/
theorem laneBlock_injective (hd : d ≤ 17) {bs bs' : List UInt8} (hl : bs.length = 136)
    (hl' : bs'.length = 136) (h : laneBlock d bs = laneBlock d bs') : bs = bs' := by
  have hlane : ∀ i < 17, littleEndianLane bs i = littleEndianLane bs' i := by
    intro i hi
    by_cases hid : i < d
    · have := congrArg (fun B : Block d ↦ B.1[i]) h
      simpa [laneBlock] using this
    · have := congrArg (fun B : Block d ↦ B.2[i - d]'(by omega)) h
      simp only [laneBlock, Vector.getElem_ofFn] at this
      rwa [show d + (i - d) = i by omega] at this
  refine eq_of_getD (hl.trans hl'.symm) fun j hj ↦ ?_
  rw [getD_eq_lane, getD_eq_lane bs', hlane _ (by omega)]

theorem length_padBlock {r : List UInt8} (hr : r.length ≤ rate) : (padBlock r).length = rate := by
  simp [padBlock, List.length_modify]
  omega

/-- Byte `j < 136` of the padded last block. -/
theorem getD_padBlock (r : List UInt8) (hr : r.length < rate) (j : ℕ) (hj : j < rate) :
    (padBlock r).getD j 0 =
      (if j = rate - 1 then (· ^^^ padLast) else id)
        ((if j = r.length then (· ^^^ padFirst) else id) (r.getD j 0)) := by
  have hlen : (r ++ List.replicate (rate - r.length) 0).length = rate := by simp; omega
  have hbase : (r ++ List.replicate (rate - r.length) (0 : UInt8)).getD j 0 = r.getD j 0 := by
    by_cases hjr : j < r.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjr]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      simp [List.getElem?_replicate, show ¬ j < r.length from hjr]
      split <;> rfl
  simp only [padBlock, List.getD_eq_getElem?_getD]
  rw [List.getElem?_modify, List.getElem?_modify]
  rw [List.getD_eq_getElem?_getD] at hbase
  rcases hx : (r ++ List.replicate (rate - r.length) 0)[j]? with _ | x
  · exfalso
    rw [List.getElem?_eq_none_iff] at hx
    omega
  · rw [hx] at hbase
    simp only [Option.getD_some] at hbase
    subst hbase
    by_cases h1 : j = rate - 1 <;> by_cases h2 : j = r.length <;>
      simp [h1, h2, List.getD_eq_getElem?_getD, eq_comm] <;> split_ifs <;> rfl

/-- **The padded last block is determined by the bytes it holds.** -/
theorem padBlock_injective {r r' : List UInt8} (hr : r.length < rate) (hr' : r'.length < rate)
    (h : padBlock r = padBlock r') : r = r' := by
  have hb : ∀ j < rate, (padBlock r).getD j 0 = (padBlock r').getD j 0 := fun j _ ↦ by rw [h]
  have hrate : rate = 136 := rfl
  -- the two lengths are equal: at the larger one, `padFirst` stands in one block only
  have hlen : r.length = r'.length := by
    by_contra hne
    wlog hlt : r.length < r'.length generalizing r r'
    · exact this hr' hr h.symm (fun j hj ↦ (hb j hj).symm) (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have e := hb r'.length hr'
    rw [getD_padBlock r hr _ hr', getD_padBlock r' hr' _ hr'] at e
    have h0 : r.getD r'.length 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show r.length ≤ r'.length by omega)]
    have h0' : r'.getD r'.length 0 = 0 := by simp [List.getD_eq_getElem?_getD]
    rw [h0, h0', ite_eq_right (by omega : ¬ r'.length = r.length), ite_eq_left rfl] at e
    by_cases h135 : r'.length = rate - 1
    · simp only [h135, ite_true, id] at e
      revert e; decide
    · simp only [h135, ite_false, id] at e
      revert e; decide
  refine eq_of_getD hlen fun j hj ↦ ?_
  have e := hb j (by omega)
  rw [getD_padBlock r hr _ (by omega), getD_padBlock r' hr' _ (by omega),
    ite_eq_right (by omega : ¬ j = rate - 1), ite_eq_right (by omega : ¬ j = r.length),
    ite_eq_right (by omega : ¬ j = r'.length)] at e
  exact e

/-! ## The padding -/

theorem length_padBlocks : ∀ (n : ℕ) (data : List UInt8), (padBlocks d n data).length = n + 1
  | 0, _ => rfl
  | n + 1, data => by rw [padBlocks, List.length_cons, length_padBlocks n]

theorem padBlocks_injective (hd : d ≤ 17) : ∀ (n : ℕ) (data data' : List UInt8),
    data.length / rate = n → data'.length / rate = n →
      padBlocks d n data = padBlocks d n data' → data = data'
  | 0, data, data', h, h', e => by
    simp only [padBlocks, List.cons.injEq, and_true] at e
    have hr : data.length < rate := by
      have : data.length / 136 = 0 := h
      change data.length < 136; omega
    have hr' : data'.length < rate := by
      have : data'.length / 136 = 0 := h'
      change data'.length < 136; omega
    exact padBlock_injective hr hr'
      (laneBlock_injective hd (length_padBlock hr.le) (length_padBlock hr'.le) e)
  | n + 1, data, data', h, h', e => by
    simp only [padBlocks, List.cons.injEq] at e
    have hge : rate ≤ data.length := by
      have : data.length / 136 = n + 1 := h
      change 136 ≤ data.length; omega
    have hge' : rate ≤ data'.length := by
      have : data'.length / 136 = n + 1 := h'
      change 136 ≤ data'.length; omega
    have htake := laneBlock_injective hd (by rw [List.length_take]; exact Nat.min_eq_left hge)
      (by rw [List.length_take]; exact Nat.min_eq_left hge') e.1
    have hdrop := padBlocks_injective hd n _ _
      (by rw [List.length_drop]; change (data.length - 136) / 136 = n
          have : data.length / 136 = n + 1 := h; omega)
      (by rw [List.length_drop]; change (data'.length - 136) / 136 = n
          have : data'.length / 136 = n + 1 := h'; omega) e.2
    rw [← List.take_append_drop rate data, ← List.take_append_drop rate data', htake, hdrop]

/-- **SHAKE256's padding is injective.** -/
theorem shakePad_injective (hd : d ≤ 17) : Function.Injective (shakePad d) := by
  intro data data' e
  have hn : data.length / rate = data'.length / rate := by
    have := congrArg List.length e
    simp only [shakePad, length_padBlocks] at this
    omega
  exact padBlocks_injective hd _ data data' rfl hn.symm (by simpa [shakePad, hn] using e)

variable (d)

open Classical in
/-- **SHAKE256's padding**, with the decoder that inverts it on its image. -/
noncomputable def shakePadding : Padding (List UInt8) (Block d) :=
  ⟨shakePad d, fun β ↦ if h : ∃ data, shakePad d data = β then some h.choose else none⟩

variable {d}

theorem shakePadding_pad : (shakePadding d).pad = shakePad d := rfl

/-- SHAKE256's padding is lawful. -/
theorem shakePadding_lawful (hd : d ≤ 17) : (shakePadding d).Lawful where
  unpad_eq_some_iff β data := by
    simp only [shakePadding]
    constructor
    · intro h
      split at h
      · rename_i hex
        obtain rfl := Option.some.inj h
        exact hex.choose_spec
      · cases h
    · rintro rfl
      have hex : ∃ x, shakePad d x = shakePad d data := ⟨data, rfl⟩
      rw [dite_eq_left hex]
      exact congrArg some (shakePad_injective hd hex.choose_spec)
  pad_ne_nil data := by
    intro h
    rw [shakePadding_pad, shakePad] at h
    have := congrArg List.length h
    rw [length_padBlocks] at this
    simp at this

end leanDA.Sponge

end
