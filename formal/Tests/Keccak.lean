import Scheme.Keccak

/-!
# Known-answer tests for Keccak-256
-/

namespace leanDA.Tests

open LeanVM.Protocol.KeccakHash

#guard keccak256 [] == #v[0x3c23f7860146d2c5, 0xc003c7dcb27d7e92, 0x3b2782ca53b600e5, 0x70a4855d04d8fa7b]
#guard keccak256 "abc".toUTF8.toList == #v[0x4fa945ea7a65034e, 0x67d6c826a87bd4c7, 0x36a0643ae3e6d1c0, 0x456c2da18ff544ec]

end leanDA.Tests
