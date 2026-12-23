module

public import Mathlib.Data.Finset.Card

/-!
# Erasure codes

An erasure code encodes a message into a codeword, which has a symbol at each position (Foundations
of Data Availability Sampling, eprint 2023/1079, Definition 8). The binding notions of an erasure
code commitment (`Model/PositionBinding.lean`, `Model/CodeBinding.lean`) use only the encoding; the
reception efficiency (`RecoversFrom`) says from how many positions the message is determined.

## External dependencies

This module depends on:
- **Mathlib**: `Finset` and its cardinality.
-/

@[expose] public section

namespace leanDA.Model

/-- An erasure code: the encoding of a message into a codeword, the symbol of the codeword at each
position. -/
structure ErasureCode (Message Position Symbol : Type) where
  encode : Message → Position → Symbol

namespace ErasureCode

variable {Message Position Symbol : Type} (code : ErasureCode Message Position Symbol)

/-- A word, a symbol at each position, is a codeword when it is the encoding of a message. -/
def IsCodeword (word : Position → Symbol) : Prop :=
  ∃ message, code.encode message = word

/-- A list of positions with symbols is consistent with the code when one codeword has all of
them: for each pair `(position, symbol)` of the list, the codeword's symbol at `position` is
`symbol`. A list that names one position twice, with two different symbols, is not consistent. -/
def Consistent (symbols : List (Position × Symbol)) : Prop :=
  ∃ message, ∀ entry ∈ symbols, code.encode message entry.1 = entry.2

/-- The code determines the message from any `t` positions (reception efficiency `t`): two
messages whose codewords agree at `t` or more positions are equal. -/
def RecoversFrom (t : ℕ) : Prop :=
  ∀ (message message' : Message) (positions : Finset Position), t ≤ positions.card →
    (∀ position ∈ positions, code.encode message position = code.encode message' position) →
      message = message'

end ErasureCode

end leanDA.Model

end
