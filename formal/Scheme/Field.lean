module

public import Scheme.Keccak
-- Its `@[csimp]` lemma compiles Keccak-f[1600] scalar wherever the statement is compiled.
public import Scheme.Fast.Keccak
-- `K` and its product (`FieldK.lean`), with the `@[csimp]` lemma that compiles the product four
-- bits at a time: every definition below compiles on it.
public import Scheme.Fast.Field

/-!
# The fields

`K = GF(2^64)` and `E = GF(2^192)`, the fields of leanVM:

```text
K = GF(2)[t] / (t^64 + t^4 + t^3 + t + 1)    a 64-bit lane, bit i the coefficient of t^i
E = K[y] / (y^3 + y + 1)                     three K limbs, limb i the coefficient of y^i
```

`K` adds by `xor` and multiplies by the carry-less product reduced modulo `t^64 + t^4 + t^3 + t + 1`
(`FieldK.lean`); `E` multiplies by `y^3 = y + 1` (characteristic two). `K` inverts by Fermat
(`a⁻¹ = a^(2^64 - 2)` via Itoh–Tsujii's chain), and `E` by its norm to `K`; both send `0` to `0`.
Negation is the identity and subtraction is addition. (`y^3 + y + 1` is irreducible over `GF(2)`,
and stays irreducible over `K` as `3` and `64` are coprime.)

Every 24-byte string encodes a unique element of `E` (`c0`, `c1`, `c2` in bytes `0..7`, `8..15`,
`16..23`, each little-endian).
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

/-! ## `E = GF(2^192) = K[y] / (y^3 + y + 1)` -/

/-- An element of `E = K[y] / (y^3 + y + 1)`: `c0 + c1·y + c2·y^2`, encoded as 24 little-endian
bytes (`c0` in bytes `0..7`, `c1` in bytes `8..15`, `c2` in bytes `16..23`). -/
structure E where
  ofLimbs ::
  c0 : K
  c1 : K
  c2 : K
  deriving DecidableEq, Inhabited

/-- Embed `K` into `E` as the constant limb (`a ↦ a + 0·y + 0·y^2`). -/
def ofK (a : K) : E := E.ofLimbs a 0 0

def E.zero : E := E.ofLimbs 0 0 0
def E.one : E := E.ofLimbs 1 0 0

instance : Zero E := ⟨E.zero⟩
instance : One E := ⟨E.one⟩

def E.add (a b : E) : E := E.ofLimbs (a.c0 + b.c0) (a.c1 + b.c1) (a.c2 + b.c2)

instance : Add E := ⟨E.add⟩
instance : Neg E := ⟨fun a ↦ a⟩
instance : Sub E := ⟨fun a b ↦ a + b⟩

/-- Multiplication in `K[y] / (y^3 + y + 1)`: the coefficients `d0, …, d4` of `y^0, …, y^4` of the
product, then `y^3 = y + 1` and `y^4 = y^2 + y` fold `d3` and `d4` back. -/
def E.mul (a b : E) : E :=
  let d0 := a.c0 * b.c0
  let d1 := a.c0 * b.c1 + a.c1 * b.c0
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let d3 := a.c1 * b.c2 + a.c2 * b.c1
  let d4 := a.c2 * b.c2
  E.ofLimbs (d0 + d3) (d1 + d3 + d4) (d2 + d4)

instance : Mul E := ⟨E.mul⟩

def E.pow (a : E) (n : Nat) : E :=
  let r := powBySquaring n a n 1
  E.ofLimbs r.c0 r.c1 r.c2

instance : Pow E Nat := ⟨E.pow⟩

/-- The Frobenius `a ↦ a^(2^64)`: it fixes `K` and sends `y` to `y^2`, so
`c0 + c1·y + c2·y^2 ↦ c0 + c2·y + (c1 + c2)·y^2`. -/
def E.frobenius (a : E) : E := E.ofLimbs a.c0 a.c2 (a.c1 + a.c2)

/-- Inverse in `E` by the norm to `K`: with `m = σ(a)·σ²(a)` the product of `a`'s two conjugates,
`a·m` lies in `K`, and `a⁻¹ = m · (a·m)⁻¹`; `0⁻¹ = 0`. -/
def E.inv (a : E) : E :=
  let s := E.frobenius a
  let m := s * E.frobenius s
  let n := (a * m).c0⁻¹
  E.ofLimbs (m.c0 * n) (m.c1 * n) (m.c2 * n)

instance : Inv E := ⟨E.inv⟩

/-- Scalar multiplication by `K`, limb by limb. -/
def E.smulK (w : K) (a : E) : E := E.ofLimbs (w * a.c0) (w * a.c1) (w * a.c2)

/-- The 24 little-endian bytes of an element of `E`: `c0`, then `c1`, then `c2`. -/
def E.toBytes (a : E) : List UInt8 := K.toBytes a.c0 ++ K.toBytes a.c1 ++ K.toBytes a.c2

end LeanVM.Parameters

end
