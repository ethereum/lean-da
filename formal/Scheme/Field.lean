module

public import Scheme.Keccak
-- Its `@[csimp]` lemma compiles Keccak-f[1600] scalar wherever the statement is compiled.
public import Scheme.Fast.Keccak
-- `K` and its product (`FieldK.lean`), with the `@[csimp]` lemma that compiles the product four
-- bits at a time: every definition below compiles on it.
public import Scheme.Fast.Field

/-!
# The fields (EIP-8479)

`K = GF(2^64)` and `F = GF(2^128)` as specified in EIP-8479 (Post-Quantum PeerDAS):

```text
K = GF(2)[t] / (t^64 + t^4 + t^3 + t + 1)    a 64-bit lane, bit i the coefficient of t^i
F = K[Y] / (Y^2 + t*Y + 1)                   two K limbs: lo (constant) and hi (coefficient of Y)
```

`K` adds by `xor` and multiplies by the carry-less product reduced modulo `t^64 + t^4 + t^3 + t + 1`
(`FieldK.lean`); `F` multiplies by `Y^2 = t*Y + 1` (characteristic two). `K` inverts by Fermat
(`a⁻¹ = a^(2^64 - 2)` via Itoh–Tsujii's chain), and `F` by its norm `N(a0 + a1·Y) = a0^2 + t·a0·a1 + a1^2`
in `K`; both send `0` to `0`. Negation is the identity and subtraction is addition.

Every 16-byte string encodes a unique element of `F` (`lo` in bytes `0..7` little-endian, `hi` in
bytes `8..15` little-endian).
-/

@[expose] public section

namespace LeanVM.Parameters

/-! ## Powers by squaring -/

/-- `acc · b^n` by squaring, `n`'s bits from the lowest. `fuel` bounds the steps; `n` steps
suffice. -/
def powBySquaring {α : Type} [Mul α] : (fuel : Nat) → α → Nat → α → α
  | 0, _, _, acc => acc
  | fuel + 1, b, n, acc =>
    if n = 0 then acc
    else powBySquaring fuel (b * b) (n / 2) (if n % 2 = 1 then acc * b else acc)

/-! ## `K = GF(2^64)` -/

instance : Zero K := ⟨⟨0⟩⟩
instance : One K := ⟨⟨1⟩⟩

/-- The sum: the lanes' `xor`. -/
def K.add (a b : K) : K := ⟨a.lane ^^^ b.lane⟩

instance : Add K := ⟨K.add⟩

/-- In characteristic two, `-a = a`. -/
instance : Neg K := ⟨fun a ↦ a⟩

/-- In characteristic two, `a - b = a + b`. -/
instance : Sub K := ⟨fun a b ↦ a + b⟩

instance : Mul K := ⟨K.mul⟩

/-- Powers by squaring, rebuilt from the lane so that unfolding a power stops at the constructor. -/
def K.pow (a : K) (n : Nat) : K := ⟨(powBySquaring n a n 1).lane⟩

instance : Pow K Nat := ⟨K.pow⟩

/-- `a^(2^k)`, by `k` squarings. -/
def K.powTwoPow (a : K) : Nat → K
  | 0 => a
  | k + 1 => K.powTwoPow (a * a) k

/-- The inverse, `a^(2^64 - 2)` (Fermat), and `0` at `0`, computed by Itoh and Tsujii's addition
chain: with `u_n = a^(2^n - 1)`, `u_(m+n) = u_m^(2^n) · u_n` climbs from `u_1 = a` to `u_63`, and
`a^(2^64 - 2) = u_63^2`. -/
def K.inv (a : K) : K :=
  if a = 0 then 0 else
    let u1 := a
    let u2 := K.powTwoPow u1 1 * u1
    let u3 := K.powTwoPow u2 1 * u1
    let u6 := K.powTwoPow u3 3 * u3
    let u7 := K.powTwoPow u6 1 * u1
    let u14 := K.powTwoPow u7 7 * u7
    let u15 := K.powTwoPow u14 1 * u1
    let u30 := K.powTwoPow u15 15 * u15
    let u31 := K.powTwoPow u30 1 * u1
    let u62 := K.powTwoPow u31 31 * u31
    let u63 := K.powTwoPow u62 1 * u1
    u63 * u63

instance : Inv K := ⟨K.inv⟩

/-- The generator `t` of `K = GF(2)[t] / (t^64 + t^4 + t^3 + t + 1)`. -/
def K.t : K := K.ofLane 2

/-- A natural number's low 64 bits as an element of `K`: `Σ_(i<64) bit_i(n) · t^i`. -/
def K.ofBits (n : Nat) : K := K.ofLane (UInt64.ofNat n)

/-- A `K` element as its eight little-endian bytes. -/
def K.toBytes (a : K) : List UInt8 := LeanVM.Protocol.KeccakHash.wordBytes a.lane

/-! ## `F = GF(2^128) = K[Y] / (Y^2 + t*Y + 1)` -/

/-- An element of `F = K[Y] / (Y^2 + t*Y + 1)`: `lo + hi·Y`, encoded as 16 little-endian bytes
(`lo` in bytes `0..7`, `hi` in bytes `8..15`). -/
structure F where
  ofLimbs ::
  lo : K
  hi : K
  deriving DecidableEq, Inhabited

/-- Embed `K` into `F` as the constant limb (`a ↦ a + 0·Y`). -/
def ofK (a : K) : F := F.ofLimbs a 0

def F.zero : F := F.ofLimbs 0 0
def F.one : F := F.ofLimbs 1 0

instance : Zero F := ⟨F.zero⟩
instance : One F := ⟨F.one⟩

def F.add (a b : F) : F := F.ofLimbs (a.lo + b.lo) (a.hi + b.hi)

instance : Add F := ⟨F.add⟩
instance : Neg F := ⟨fun a ↦ a⟩
instance : Sub F := ⟨fun a b ↦ a + b⟩

/-- Multiplication in `K[Y] / (Y^2 + t*Y + 1)`:
`(a0 + a1·Y)(b0 + b1·Y) = (a0·b0 + a1·b1) + (a0·b1 + a1·b0 + t·a1·b1)·Y`. -/
def F.mul (a b : F) : F :=
  let p11 := a.hi * b.hi
  F.ofLimbs (a.lo * b.lo + p11) (a.lo * b.hi + a.hi * b.lo + K.t * p11)

instance : Mul F := ⟨F.mul⟩

def F.pow (a : F) (n : Nat) : F :=
  let r := powBySquaring n a n 1
  F.ofLimbs r.lo r.hi

instance : Pow F Nat := ⟨F.pow⟩

/-- The norm `N(a0 + a1·Y) = a0^2 + t·a0·a1 + a1^2` in `K`. -/
def F.norm (a : F) : K := a.lo * a.lo + K.t * (a.lo * a.hi) + a.hi * a.hi

/-- The conjugate `a0 + a1·(Y + t) = (a0 + t·a1) + a1·Y`. -/
def F.conj (a : F) : F := F.ofLimbs (a.lo + K.t * a.hi) a.hi

/-- Inverse in `F`: `a⁻¹ = conj(a) / N(a)`, sending `0` to `0`. -/
def F.inv (a : F) : F :=
  let ni := a.norm⁻¹
  F.ofLimbs ((a.lo + K.t * a.hi) * ni) (a.hi * ni)

instance : Inv F := ⟨F.inv⟩

/-- Scalar multiplication by `K`, limb by limb. -/
def F.smulK (w : K) (a : F) : F := F.ofLimbs (w * a.lo) (w * a.hi)

/-- The 16 little-endian bytes of an element of `F`: `lo` in bytes `0..7`, `hi` in bytes `8..15`. -/
def F.toBytes (a : F) : List UInt8 := K.toBytes a.lo ++ K.toBytes a.hi

end LeanVM.Parameters

end
