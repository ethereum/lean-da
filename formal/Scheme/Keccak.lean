module

/-!
# Keccak

Keccak-f[1600] and SHAKE256 over any permutation of its state, in any monad (`shake256With`), its
first `40` bytes the hash (`hashWith`, over Keccak-f[1600] `hashKeccak`). Every party hashes with
SHAKE256 over the permutation it is given (`π` in `Model/RandomPermutationModel.lean`). The
permutation's state is one type throughout, `KeccakState`: `25` lanes of `64` bits, lane `x + 5y`
at index `x + 5y`.

SHAKE256 is FIPS 202's: rate `136` bytes (capacity `512` bits), the message padded with
`0x1F ‖ 0^* ‖ 0x80`. A hash is its first `320` bits, for `160`-bit collision resistance.
-/

@[expose] public section

namespace LeanVM.Parameters

def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of each lane, by index `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane permutation: where lane `i = x + 5y` lands,
`⌊i/5⌋ + 5 · ((2 · (i % 5) + 3 · ⌊i/5⌋) % 5)`. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

end LeanVM.Parameters

namespace LeanVM.Semantics

open LeanVM.Parameters

/-! ### Keccak-f[1600] -/

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

namespace Keccak

def lane (a : KeccakState) (i : Nat) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- A round's linear part: θ, then ρ and π (`b[keccakPi i] = rot a[i] keccakRho[i]`). -/
def linear (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  -- θ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  -- ρ and π
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- One round of Keccak-f[1600] with the round constant `rc`: the linear part, then χ and ι. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let b := linear a
  -- χ
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  -- ι
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

end Keccak

def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl Keccak.round a

end LeanVM.Semantics

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics

/-- A digest: the first `40` bytes (`320` bits) of SHAKE256's output, as five little-endian 64-bit
words, the first five lanes of the last state. -/
abbrev Digest := Vector UInt64 5

namespace KeccakHash

/-! ### SHAKE256 -/

/-- The rate: a block is `136` bytes, `17` lanes. -/
def rate : Nat := 136

/-- The first padding byte: SHAKE256's domain bits `1111` and the first bit of `pad10*1`. -/
def padFirst : UInt8 := 0x1F

def padLast : UInt8 := 0x80

def littleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k ↦ acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def absorbBlockWith (state : KeccakState) (block : List UInt8) : m KeccakState :=
  π (Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i)

/-- The last block: the remaining `0` to `135` bytes, `padFirst` after them, zeros, and
`padLast` XORed into the block's last byte (one byte `0x81` when `135` bytes remain). -/
def padBlock (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ padFirst)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the
padded last block, which holds the remaining `0` to `135` bytes. -/
def absorbWith : (wholeBlockCount : Nat) → KeccakState → List UInt8 → m KeccakState
  | 0, state, data => absorbBlockWith π state (padBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    absorbWith wholeBlockCount state (data.drop rate)

/-- **The hash**: the first `40` bytes of SHAKE256 on `data`, the first five lanes of the state
after absorbing `data`. -/
def hashWith (data : List UInt8) : m Digest := do
  let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3,
    Keccak.lane state 4]

/-- The output lanes of the sponge from `state`, in `blockCount + 1` blocks: each block is the first
`17` lanes of the state (the rate), and `π` permutes the state between two blocks. -/
def squeezeWith : (blockCount : Nat) → KeccakState → m (List UInt64)
  | 0, state => pure ((List.range 17).map (Keccak.lane state))
  | blockCount + 1, state => do
    let next ← π state
    let rest ← squeezeWith blockCount next
    pure ((List.range 17).map (Keccak.lane state) ++ rest)

/-- **SHAKE256**: the first `laneCount` output lanes (`8 * laneCount` bytes) on `data`. The first
five lanes are `hashWith π data`; each further `17` lanes cost one more call of `π`. -/
def shake256With (laneCount : Nat) (data : List UInt8) : m (List UInt64) := do
  let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
  let lanes ← squeezeWith π ((laneCount - 1) / 17) state
  pure (lanes.take laneCount)

end With

/-- The hash over Keccak-f[1600]. -/
def hashKeccak (data : List UInt8) : Digest :=
  Id.run (hashWith (fun s ↦ pure (keccakF1600 s)) data)

/-! ### Bytes of words and digests -/

def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

def digestBytes (digest : Digest) : List UInt8 := digest.toList.flatMap wordBytes

end KeccakHash

end LeanVM.Protocol
