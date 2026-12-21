import Scheme.Keccak

/-!
# Known-answer tests for SHAKE256 and the hash (its first 40 bytes)

Covers the empty message, a short message (`"abc"`), the two rate-136 padding boundaries, and an
output longer than one block, against Python's `hashlib.shake_256`:
- 135 bytes (`0, 1, …, 134`): `padFirst` and `padLast` collide in one byte (`0x1F ^^^ 0x80 = 0x9F`).
- 136 bytes (`0, 1, …, 135`): exact rate multiple requiring a second full padding block.
- 40 output lanes (`320` bytes) of `"abc"`: three output blocks of `17` lanes.
-/

namespace leanDA.Tests

open LeanVM.Protocol.KeccakHash

#guard hashKeccak [] ==
  #v[0x138da80b2bddb946, 0x24eb3e74eb3f3b23, 0x821bb862ea52cd3f, 0x2f76d56e64270cb5, 0x00f2c0d8ddc45dd7]
#guard hashKeccak "abc".toUTF8.toList ==
  #v[0x77a8601360663348, 0x4d11c40c0863681c, 0xeee1f1f83045b48d, 0x39578be737ea944f, 0x86536a18ef5ba1d5]
#guard hashKeccak ((List.range 135).map UInt8.ofNat) ==
  #v[0xf5a2d84a62ae5dc4, 0x7f7357759dac7baa, 0xbea670dbee961cd9, 0xe0ad4e847ad57455, 0x98101a08bf56407f]
#guard hashKeccak ((List.range 136).map UInt8.ofNat) ==
  #v[0xeaa8f5b37340ffb7, 0x76f6a75c70176ebd, 0xa681f79d8f05311a, 0x7ad6b963303a7ea4, 0x48ac3d04bf8d7e75]

private def abcLanes : List UInt64 :=
  Id.run (shake256With (fun s ↦ pure (LeanVM.Semantics.keccakF1600 s)) 40 "abc".toUTF8.toList)

#guard abcLanes.length == 40
#guard [abcLanes[0]!, abcLanes[16]!, abcLanes[17]!, abcLanes[33]!, abcLanes[34]!, abcLanes[39]!] ==
  [0x77a8601360663348, 0x29cca771ecd7a2e8, 0x581affee10a60ecf, 0x4a38df2db126e030,
    0x39361dea604533f3, 0x5f3e4014b30e4a12]

end leanDA.Tests
