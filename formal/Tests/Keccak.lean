import Scheme.Keccak

/-!
# Known-answer tests for Keccak-256

Covers the empty message, a short message (`"abc"`), and the two rate-136 padding boundaries:
- 135 bytes (`0, 1, …, 134`): `padFirst` and `padLast` collide in one byte (`0x01 ^^^ 0x80 = 0x81`).
- 136 bytes (`0, 1, …, 135`): exact rate multiple requiring a second full padding block.
-/

namespace leanDA.Tests

open LeanVM.Protocol.KeccakHash

#guard keccak256 [] == #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]
#guard keccak256 "abc".toUTF8.toList == #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec]
#guard keccak256 ((List.range 135).map UInt8.ofNat) ==
  #v[0x38adfae5ded9dfcb, 0xfd19a2956fb0d618, 0x2ea8f606170e0b29, 0x62cafae99c5b595a]
#guard keccak256 ((List.range 136).map UInt8.ofNat) ==
  #v[0xe49c7fabf159e77c, 0x660a6bc270997137, 0xf87de1383efe11ff, 0x7e807f7d9cd2f59c]

end leanDA.Tests
