module

public import Reductions.CodeBinding
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The byte encodings are injective

A word, a digest, an element of `E` and a cell have fixed-length byte encodings, each injective; so
are the hash inputs of a Merkle leaf and of a Merkle node.
-/

namespace LeanDa.Bytes

open LeanVM.Parameters (K E K.toBytes E.toBytes)
open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (digestBytes wordBytes)

/-! ## Words -/

theorem or_mul_two_pow {a n : ℕ} (b : ℕ) (ha : a < 2 ^ n) : a ||| b * 2 ^ n = a + b * 2 ^ n := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt ha]; ring

theorem bytes8_or {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ} (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (h4 : x4 < 256) (h5 : x5 < 256) (h6 : x6 < 256) (h7 : x7 < 256) :
    (x0 % 18446744073709551616 ||| x1 * 256 % 18446744073709551616 |||
      x2 * 65536 % 18446744073709551616 ||| x3 * 16777216 % 18446744073709551616 |||
      x4 * 4294967296 % 18446744073709551616 ||| x5 * 1099511627776 % 18446744073709551616 |||
      x6 * 281474976710656 % 18446744073709551616 |||
      x7 * 72057594037927936 % 18446744073709551616) =
    (x0 + 256 * (x1 + 256 * (x2 + 256 * (x3 + 256 * (x4 + 256 * (x5 + 256 * (x6 + 256 * x7))))))) %
      18446744073709551616 := by
  rw [Nat.mod_eq_of_lt (by omega : x0 < _), Nat.mod_eq_of_lt (by omega : x1 * 256 < _),
    Nat.mod_eq_of_lt (by omega : x2 * 65536 < _), Nat.mod_eq_of_lt (by omega : x3 * 16777216 < _),
    Nat.mod_eq_of_lt (by omega : x4 * 4294967296 < _),
    Nat.mod_eq_of_lt (by omega : x5 * 1099511627776 < _),
    Nat.mod_eq_of_lt (by omega : x6 * 281474976710656 < _),
    Nat.mod_eq_of_lt (by omega : x7 * 72057594037927936 < _), Nat.mod_eq_of_lt (by omega)]
  rw [show (256 : ℕ) = 2 ^ 8 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (65536 : ℕ) = 2 ^ 16 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (16777216 : ℕ) = 2 ^ 24 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (4294967296 : ℕ) = 2 ^ 32 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (1099511627776 : ℕ) = 2 ^ 40 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (281474976710656 : ℕ) = 2 ^ 48 by rfl, or_mul_two_pow _ (by omega)]
  rw [show (72057594037927936 : ℕ) = 2 ^ 56 by rfl, or_mul_two_pow _ (by omega)]
  ring

/-- The 64-bit word of eight little-endian bytes. -/
def bytesLane (b : List UInt8) : UInt64 :=
  UInt64.ofNat ((List.range 8).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0)

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := rfl

/-- A word is read back from its eight bytes. -/
theorem bytesLane_wordBytes (w : UInt64) : bytesLane (wordBytes w) = w := by
  apply UInt64.toNat_inj.mp
  have hw := w.toNat_lt
  simp only [bytesLane, wordBytes, List.range_succ, List.range_zero, List.nil_append,
    List.getD_eq_getElem?_getD]
  norm_num
  omega

theorem wordBytes_injective : Function.Injective wordBytes := fun a b h ↦ by
  rw [← bytesLane_wordBytes a, h, bytesLane_wordBytes]

/-! ## Concatenations of fixed-length encodings -/

/-- Concatenating the encodings of the elements of a list, each `n > 0` bytes long and injective,
is injective. -/
theorem flatMap_injective {α β : Type} {f : α → List β} {n : ℕ} (hn : 0 < n)
    (hlen : ∀ a, (f a).length = n) (hf : Function.Injective f) :
    Function.Injective fun l : List α ↦ l.flatMap f := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b bs =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        hlen] at this
      omega
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil =>
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        hlen] at this
      omega
    | cons b bs =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hlen, hlen])
      rw [hf h1, ih h2]

theorem digestBytes_length (d : Digest) : (digestBytes d).length = 40 := by
  simp [digestBytes, List.length_flatMap, wordBytes_length]

theorem digestBytes_injective : Function.Injective digestBytes := fun a b h ↦
  Vector.toList_inj.mp (flatMap_injective (by decide) wordBytes_length wordBytes_injective h)

theorem K.toBytes_length (a : K) : (K.toBytes a).length = 8 := rfl

theorem K.toBytes_injective : Function.Injective K.toBytes := by
  rintro ⟨a⟩ ⟨b⟩ h
  rw [show a = b from wordBytes_injective h]

theorem E.toBytes_length (a : E) : (E.toBytes a).length = 24 := rfl

theorem E.toBytes_injective : Function.Injective E.toBytes := by
  rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
  simp only [E.toBytes] at h
  obtain ⟨h01, h2⟩ := List.append_inj h (by simp [K.toBytes_length])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by rw [K.toBytes_length, K.toBytes_length])
  rw [K.toBytes_injective h0, K.toBytes_injective h1, K.toBytes_injective h2]

theorem cellBytes_injective : Function.Injective cellBytes := fun _ _ h ↦
  List.ofFn_injective (flatMap_injective (by decide) E.toBytes_length E.toBytes_injective h)

/-! ## Merkle hash inputs -/

theorem leafInput_injective : Function.Injective leafInput := fun _ _ h ↦
  cellBytes_injective (List.append_cancel_left h)

theorem nodeInput_inj {l r l' r' : Digest} (h : nodeInput l r = nodeInput l' r') :
    l = l' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [digestBytes_length])
  exact ⟨digestBytes_injective (List.append_cancel_left h1), digestBytes_injective h2⟩

end LeanDa.Bytes

end
