module

public import Reductions.Sponge.Basic

@[expose] public section

/-!
# SHAKE256 as the generic sponge, on lanes

The generic sponge of `Reductions/Sponge/Basic.lean` runs over a state `(Dg × E) × C`: a digest
part, the rest of the rate, and the capacity. SHAKE256's state is `25` lanes, the rate the first
`17`, the capacity the last `8`. For a digest of `d ≤ 17` lanes, the state is split as `d` lanes of
digest, `17 - d` of the rest of the rate and `8` of capacity (`State d`, `toState`, `ofState`); a
message is padded into blocks of `17` lanes (`shakePad`), and the padding has a decoder that
inverts it on its image (`shakePadding`). A permutation of the `25` lanes is a permutation of the
split state (`splitPerm`). That the padding is lawful and that SHAKE256 is this sponge are proved
in `Proof/Sponge/`.
-/

open OracleComp OracleSpec

namespace leanDA.Sponge

open Common
open LeanVM.Semantics (KeccakState)
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol.KeccakHash (littleEndianLane padBlock rate)

/-! ## Lanes XOR lanewise -/

/-- Lane vectors XOR lanewise: absorbing a block XORs it into the state. -/
instance (n : ℕ) : XorOp (Vector UInt64 n) where
  xor a b := Vector.zipWith (· ^^^ ·) a b

/-! ## The state, split -/

variable (d : ℕ)

/-- The digest part: the first `d` lanes. -/
abbrev Out := Vector UInt64 d

/-- The rest of the rate: lanes `d` to `16`. -/
abbrev Rest := Vector UInt64 (17 - d)

/-- The capacity: lanes `17` to `24`. -/
abbrev Cap := Vector UInt64 8

/-- The state, split. -/
abbrev State := SpState (Out d) (Rest d) Cap

/-- A block: the `17` lanes of the rate, split. -/
abbrev Block := Out d × Rest d

/-- The split state of `25` lanes. -/
def toState (s : KeccakState) : State d :=
  ((Vector.ofFn fun i : Fin d ↦ lane s i, Vector.ofFn fun i : Fin (17 - d) ↦ lane s (d + i)),
    Vector.ofFn fun i : Fin 8 ↦ lane s (17 + i))

/-- The `25` lanes of a split state. -/
def ofState (x : State d) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if h : i.val < d then x.1.1[i.val]
    else if h' : i.val < 17 then x.1.2[i.val - d]'(by omega)
    else x.2[i.val - 17]'(by omega)

/-! ## Blocks and the padding -/

/-- The block of `136` bytes: lane `i` the little-endian word of bytes `8i` to `8i + 7`. -/
def laneBlock (bytes : List UInt8) : Block d :=
  (Vector.ofFn fun i : Fin d ↦ littleEndianLane bytes i,
    Vector.ofFn fun i : Fin (17 - d) ↦ littleEndianLane bytes (d + i))

/-- The blocks absorbed by `absorbWith wholeBlockCount`: the whole blocks, then the padded last. -/
def padBlocks : ℕ → List UInt8 → List (Block d)
  | 0, data => [laneBlock d (padBlock data)]
  | n + 1, data => laneBlock d (data.take rate) :: padBlocks n (data.drop rate)

/-- **SHAKE256's padding of a message into blocks of lanes.** -/
def shakePad (data : List UInt8) : List (Block d) := padBlocks d (data.length / rate) data

open Classical in
/-- **SHAKE256's padding**, with the decoder that inverts it on its image. -/
noncomputable def shakePadding : Padding (List UInt8) (Block d) :=
  ⟨shakePad d, fun β ↦ if h : ∃ data, shakePad d data = β then some h.choose else none⟩

variable {d}

/-! ## The permutation on the split state -/

/-- A permutation of the `25` lanes as a permutation of the split state. -/
def splitPerm {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (x : State d) :
    m (State d) :=
  toState d <$> π (ofState d x)

/-- The all-zero initial state, split. -/
def iv : State d := toState d (Vector.replicate 25 0)

end leanDA.Sponge

end
