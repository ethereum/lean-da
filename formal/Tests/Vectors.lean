import Scheme.Spec

/-!
# Known-answer tests for LeanDA (`verifyCellKeccak`, `batchCommitmentKeccak`,
`challengesKeccak`, `publicInputHashKeccak`, `blobCommitmentToVersionedHash`, `dualCodewordAt`)

Vectors cross-checked against the independent Python reference (`scripts/leanda.py`).
-/

namespace leanDA.Tests

open LeanDa LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

private def katRoot0 : Digest :=
  #v[0x846464fc8b4efcb5, 0x994410ee1ec96312, 0xca18638495dbf320, 0xc3ec366714b0ca24, 0xe0cb35b9dd01998e]

private def katRoot1 : Digest :=
  #v[0x658c1567d0388c23, 0x0818502fd8e3a0e9, 0x79a3421fd667eaab, 0x1c1d98f868f48930, 0xdb19846c50a53154]

private def katBatchCommitment : Digest :=
  #v[0x4f4966ab79b412b3, 0x02f5b0312b0ae0d5, 0x56eda2ea33f064f3, 0x05b98bc02732bd9f, 0xeb9c1754a8fe80e7]

private def katChallengeSeed : Digest :=
  #v[0x7745e8c0da6f752b, 0xd246a529c1ce8113, 0x49b1080bcbee8013, 0xdeb0cd67b5da869b, 0x06a6d4d42785779d]

private def katChallenge0 : E :=
  E.ofLimbs ⟨0x7745e8c0da6f752b⟩ ⟨0xd246a529c1ce8113⟩ ⟨0x49b1080bcbee8013⟩

private def katChallenge1 : E :=
  E.ofLimbs ⟨0xdeb0cd67b5da869b⟩ ⟨0x06a6d4d42785779d⟩ ⟨0xdc35288466b69956⟩

private def katPublicInputHash : Digest :=
  #v[0x2740da2e0462ee87, 0x66dd94830795993d, 0xfea201cc235e1415, 0xb296a1cf0aec0b9d, 0x425666dae37d0f21]

private def katVersionedHash0 : List UInt8 :=
  [0x02, 0xfc, 0x4e, 0x8b, 0xfc, 0x64, 0x64, 0x84, 0x12, 0x63, 0xc9, 0x1e, 0xee, 0x10, 0x44, 0x99, 0x20, 0xf3, 0xdb, 0x95, 0x84, 0x63, 0x18, 0xca, 0x24, 0xca, 0xb0, 0x14, 0x67, 0x36, 0xec, 0xc3, 0x8e, 0x99, 0x01, 0xdd, 0xb9, 0x35, 0xcb, 0xe0]

#guard batchCommitmentKeccak [katRoot0, katRoot1] == katBatchCommitment
#guard Id.run (challengeSeedWith (fun x ↦ pure (LeanVM.Semantics.keccakF1600 x)) [katRoot0, katRoot1]) == katChallengeSeed
#guard challengesKeccak 2 [katRoot0, katRoot1] 0 == katChallenge0
#guard challengesKeccak 2 [katRoot0, katRoot1] 1 == katChallenge1
-- With more challenges, the first two are unchanged: the output of SHAKE256 only gets longer.
#guard challengesKeccak 20 [katRoot0, katRoot1] 0 == katChallenge0
#guard challengesKeccak 20 [katRoot0, katRoot1] 1 == katChallenge1
#guard publicInputHashKeccak [katRoot0, katRoot1] == katPublicInputHash
#guard blobCommitmentToVersionedHash katRoot0 == katVersionedHash0

/-- Cell `col = 77` of blob 0 (`128` symbols = 3 KiB). -/
private def katCellArray : Array Symbol := #[
  E.ofLimbs ⟨0x6bd067036e036f3d⟩ ⟨0xbb433337e53af5f0⟩ ⟨0xa185ecef64927d5b⟩,
  E.ofLimbs ⟨0xd41d59a6e043211a⟩ ⟨0x92125f774380f4ad⟩ ⟨0x2386779273c13803⟩,
  E.ofLimbs ⟨0x078eb1e0845755b0⟩ ⟨0xab0f1920cafd3de6⟩ ⟨0x9c2966efb4edfea3⟩,
  E.ofLimbs ⟨0xa6fac7109511e89f⟩ ⟨0xef807901735bbb3b⟩ ⟨0xdc16068dfd072dc9⟩,
  E.ofLimbs ⟨0xb3ba2c18b303677b⟩ ⟨0xc9df7add5183a47c⟩ ⟨0x89c6cad577864a26⟩,
  E.ofLimbs ⟨0xeac3a57754ddcd47⟩ ⟨0x7f334c1dcf0f0dca⟩ ⟨0xb05c9c23271069ae⟩,
  E.ofLimbs ⟨0x4f2887dd44c4d9a2⟩ ⟨0x76378d6f2abb2fac⟩ ⟨0xb953cc03f9221dff⟩,
  E.ofLimbs ⟨0xf41a5a89f569666c⟩ ⟨0xf02428b323245b8e⟩ ⟨0xfe01cb95e2680246⟩,
  E.ofLimbs ⟨0x8b4cd929c488708b⟩ ⟨0xdda659f294a19897⟩ ⟨0x4787933b5751af72⟩,
  E.ofLimbs ⟨0x1223e7c780d727ab⟩ ⟨0xeac649146972add4⟩ ⟨0x7ca9e810ee0f0d54⟩,
  E.ofLimbs ⟨0xf5ce0cff7fbda4c4⟩ ⟨0xed7da4b7f278639b⟩ ⟨0x35a49e10c3c97897⟩,
  E.ofLimbs ⟨0x24554459247e1fc9⟩ ⟨0x10093c99614cb627⟩ ⟨0xfa6d0c0e9824e278⟩,
  E.ofLimbs ⟨0x686dc922c80355b6⟩ ⟨0xb681e7fc8677614c⟩ ⟨0xc4b7d06b02024baf⟩,
  E.ofLimbs ⟨0x74abd649a609dc28⟩ ⟨0x12c537f840622d5e⟩ ⟨0xf9ba9be03205eb50⟩,
  E.ofLimbs ⟨0x1131021877b88aba⟩ ⟨0xc2ef6953527f8c7f⟩ ⟨0xc528916166b918a3⟩,
  E.ofLimbs ⟨0xc32d97b73b0231f7⟩ ⟨0x860dd5b34cfd5827⟩ ⟨0x43ac507769ab317a⟩,
  E.ofLimbs ⟨0xc7fadecad56677c3⟩ ⟨0x2dbfd90cdb13a9b9⟩ ⟨0x124b8192ad57ddd3⟩,
  E.ofLimbs ⟨0x98895fe179561395⟩ ⟨0xc5a0a47b5041c1e9⟩ ⟨0xf8f0030a4f7bc74c⟩,
  E.ofLimbs ⟨0x7ab07ba2a1cd27ca⟩ ⟨0x50a1df755266c568⟩ ⟨0x64a8a59a41e4923a⟩,
  E.ofLimbs ⟨0x195f5bd8bf872b25⟩ ⟨0x7cc1f6be03a26945⟩ ⟨0xf501113c0bcc301f⟩,
  E.ofLimbs ⟨0xd7128b8a1a597ab9⟩ ⟨0x7829faa65ebc5a56⟩ ⟨0x5b76f82b77e0b81d⟩,
  E.ofLimbs ⟨0x782c02d8907d984c⟩ ⟨0x760053714f3e2e07⟩ ⟨0x05d05e35b069435b⟩,
  E.ofLimbs ⟨0x505d9394f02af89c⟩ ⟨0x8cc29a15628d4afe⟩ ⟨0xe86956f575844805⟩,
  E.ofLimbs ⟨0x27b411844f12a056⟩ ⟨0x7b7142eaf99f2b1c⟩ ⟨0x8b9c077b0bc1c103⟩,
  E.ofLimbs ⟨0xce7294597f644907⟩ ⟨0x4732109ad5a148a4⟩ ⟨0xb3d0a03bd977d75e⟩,
  E.ofLimbs ⟨0xa1275b4c91d425f9⟩ ⟨0xdd3a3f846d8ae459⟩ ⟨0xb57a56c4d87b726a⟩,
  E.ofLimbs ⟨0x6310c48f3bc4a53e⟩ ⟨0x25053d5101ad3bcf⟩ ⟨0x41003a8e8f7e1e38⟩,
  E.ofLimbs ⟨0xe4afdb6ffdeebfca⟩ ⟨0xc0cfddb8855af556⟩ ⟨0xf8852fdfb9aeec66⟩,
  E.ofLimbs ⟨0xef35e882f8c9707c⟩ ⟨0x724ac9a6aaf4f22b⟩ ⟨0xce00bdc13223ea59⟩,
  E.ofLimbs ⟨0x5fcc9c4c5b7c8f4b⟩ ⟨0xaaa4ef40d6e84a81⟩ ⟨0x2ac79f7178b24467⟩,
  E.ofLimbs ⟨0x4fe74d643d683db9⟩ ⟨0x27b5ab400301a594⟩ ⟨0x4fc4e4df232f8c74⟩,
  E.ofLimbs ⟨0x70ee66744cbe4829⟩ ⟨0x7976e3548f45a0a6⟩ ⟨0x377a706cc65eb177⟩,
  E.ofLimbs ⟨0xea8e3ebb3c6d9d54⟩ ⟨0xdb861dd037444903⟩ ⟨0xfb4279775d8f29d1⟩,
  E.ofLimbs ⟨0x5ae572e8a62f8e63⟩ ⟨0x5939571e542f6e2f⟩ ⟨0x7e280bf0a7d0dac3⟩,
  E.ofLimbs ⟨0x572532f62657f47c⟩ ⟨0xe14dd4a263b3b983⟩ ⟨0x9ad017f42fce5f83⟩,
  E.ofLimbs ⟨0x26209d1dc4e3d10f⟩ ⟨0xe1904e03f68e898b⟩ ⟨0xb5bb5156fc67e41b⟩,
  E.ofLimbs ⟨0x684d65e67ccadb46⟩ ⟨0x62d41e51528795fa⟩ ⟨0x9ecc453ab06de6ee⟩,
  E.ofLimbs ⟨0x0be1ea7902d2366f⟩ ⟨0x1c1999327f34f935⟩ ⟨0xd1362839287af3a3⟩,
  E.ofLimbs ⟨0x8b1f78ce6cb608ef⟩ ⟨0xe55e375e4221b416⟩ ⟨0xcc376d419d8d6b70⟩,
  E.ofLimbs ⟨0x5dd3c22e06d73281⟩ ⟨0x49d45bdf476f5e04⟩ ⟨0xf9b4993ce9a45fe8⟩,
  E.ofLimbs ⟨0x6b0f477efcd80feb⟩ ⟨0x5982bddfed607220⟩ ⟨0x5a1859f62163907b⟩,
  E.ofLimbs ⟨0x33e75b585fdb44c3⟩ ⟨0x4a9235894959164b⟩ ⟨0x8dc8ae1f5459a1f1⟩,
  E.ofLimbs ⟨0xb88f0ef83fad9db0⟩ ⟨0x65799740a6e38602⟩ ⟨0xbc4de4ce6eec2ff0⟩,
  E.ofLimbs ⟨0x4ef3b154a61c496c⟩ ⟨0xe316817033179b17⟩ ⟨0xacaaac0c4a772bea⟩,
  E.ofLimbs ⟨0xb69cc3d47f4b23bb⟩ ⟨0x4f5a8c4e5b6d178c⟩ ⟨0x7fb4ce742c6fadc7⟩,
  E.ofLimbs ⟨0xec98dcda0a15d778⟩ ⟨0xbc6dbab3abdc5010⟩ ⟨0x131902469146bb21⟩,
  E.ofLimbs ⟨0xeeabe2e881cca6b1⟩ ⟨0xccccedb42eb78f7f⟩ ⟨0x0b79e7b9c90be337⟩,
  E.ofLimbs ⟨0x0b5c4e9e48af6cb9⟩ ⟨0xd0120770e93a15a0⟩ ⟨0xbc56fbf10b0af944⟩,
  E.ofLimbs ⟨0x375d8a7640c85afb⟩ ⟨0xa441e0564197736d⟩ ⟨0xc6522fec38d3e8b5⟩,
  E.ofLimbs ⟨0xde7e690a5826c188⟩ ⟨0xc21ec91444620a74⟩ ⟨0x5ae664bf8a05019b⟩,
  E.ofLimbs ⟨0x592af9728f914d2b⟩ ⟨0xc1ee2ec5fbe98084⟩ ⟨0x4f077e4cb123e188⟩,
  E.ofLimbs ⟨0x102744e6484f9307⟩ ⟨0x07291062dd921e42⟩ ⟨0x1a536cc2ce37f4ad⟩,
  E.ofLimbs ⟨0x347b33eb9bf40ab8⟩ ⟨0xb90a318b8f601310⟩ ⟨0x24f29aa4bd40cefd⟩,
  E.ofLimbs ⟨0x47f02b29bbe4335d⟩ ⟨0x3fa0e14e90396bbe⟩ ⟨0x863a94b875e290df⟩,
  E.ofLimbs ⟨0x73a1f1a1e958db40⟩ ⟨0xdef670e56f127d30⟩ ⟨0xabeccb7f135e66e3⟩,
  E.ofLimbs ⟨0x474916ebf20b9acf⟩ ⟨0xfee48a9c1f69644d⟩ ⟨0xa90acc73403645a6⟩,
  E.ofLimbs ⟨0x71485618d9851b43⟩ ⟨0xcf6f2ef0d58e2ef1⟩ ⟨0x6bd833aa45569ba8⟩,
  E.ofLimbs ⟨0x9551f236ba1a6eca⟩ ⟨0x90d1ed615874806f⟩ ⟨0x95679697ea653c1d⟩,
  E.ofLimbs ⟨0x46685053ef7c6ff9⟩ ⟨0x16ce0cba8dedd38f⟩ ⟨0xeec957751547233f⟩,
  E.ofLimbs ⟨0xd112c4d3dff12f65⟩ ⟨0xd3993dcf4abacbef⟩ ⟨0x1da7bda7eb9b9c0f⟩,
  E.ofLimbs ⟨0x1dfc76d40bf93ee2⟩ ⟨0xda6e080e87c31d5b⟩ ⟨0xdb2465778b8392ac⟩,
  E.ofLimbs ⟨0x8282ec2533f2da03⟩ ⟨0xe087f2df39f811ce⟩ ⟨0x13101f11708e7f43⟩,
  E.ofLimbs ⟨0x4501fb8a43f0a48f⟩ ⟨0xade5dd529d154e20⟩ ⟨0x2fb165bb2458b5e2⟩,
  E.ofLimbs ⟨0xa2602680a1f15573⟩ ⟨0x30299c84aeb6cc03⟩ ⟨0x96f0faa6c02d1927⟩,
  E.ofLimbs ⟨0x7ff6e62955e12cd8⟩ ⟨0x0e58a970ad4b7d3f⟩ ⟨0x89396ccfdbcc40a1⟩,
  E.ofLimbs ⟨0xb5bc5f9bbd49cc92⟩ ⟨0x210494bf735130b6⟩ ⟨0xdf9db408bc7a4bff⟩,
  E.ofLimbs ⟨0x734508daabbaf7d3⟩ ⟨0xe8fa6a7319acf836⟩ ⟨0xd0e309588b01eed6⟩,
  E.ofLimbs ⟨0xded53fab62cc09ec⟩ ⟨0x74e37254366777cf⟩ ⟨0x94a4824d92f280ca⟩,
  E.ofLimbs ⟨0x5413fde4bfcd610a⟩ ⟨0x53b1b55b182f8b7e⟩ ⟨0x21ad24c00eeb6e9e⟩,
  E.ofLimbs ⟨0x13f533dbfadd2d74⟩ ⟨0x31b2034b8bf309c2⟩ ⟨0xd76f5dc9cd3d7342⟩,
  E.ofLimbs ⟨0xc6b915c7b2197b43⟩ ⟨0x00b9e7ae8954f3d5⟩ ⟨0x6ec3f5ea5d7d88e4⟩,
  E.ofLimbs ⟨0xa0cbe8e88b890496⟩ ⟨0x84a8d6c946139273⟩ ⟨0x0e77f8434e7f23f4⟩,
  E.ofLimbs ⟨0x1ce394e3ffa2673a⟩ ⟨0xec40dfa9cdc33c2b⟩ ⟨0xcda0b3dfe9f79c44⟩,
  E.ofLimbs ⟨0x0b9c6f21ed4d21e8⟩ ⟨0xa8e16686ff1edde3⟩ ⟨0xec6a9e2023de4e7c⟩,
  E.ofLimbs ⟨0xf24909cd37949b12⟩ ⟨0xf44c9703f6c5119b⟩ ⟨0x434c1019b56c7af7⟩,
  E.ofLimbs ⟨0x28081b9e2c6f18e9⟩ ⟨0xf6d97713768764ba⟩ ⟨0xbc0115039afe17b2⟩,
  E.ofLimbs ⟨0x2e667d8b6c34abb7⟩ ⟨0xc8685916c33e2d4d⟩ ⟨0x260cc23a57d5f03c⟩,
  E.ofLimbs ⟨0x6fbdf8e40dd7a9d1⟩ ⟨0xf7608e360a308a74⟩ ⟨0xcc73e89e234ec835⟩,
  E.ofLimbs ⟨0x738127599c609a31⟩ ⟨0x98cfe8ddea3e87b6⟩ ⟨0x1f9c8ef9625315e5⟩,
  E.ofLimbs ⟨0xd0efbe3c32bbb70c⟩ ⟨0xce317fbc01bf9b75⟩ ⟨0xf71582c682c0052e⟩,
  E.ofLimbs ⟨0x3d6ef099223fb6ba⟩ ⟨0x0d3fa1e6fedd0f1c⟩ ⟨0xe60ad7201ab90b3b⟩,
  E.ofLimbs ⟨0x5c18ac03aab9f356⟩ ⟨0xfc6310d18b1a1acf⟩ ⟨0x2b606a81b0436e21⟩,
  E.ofLimbs ⟨0xd052695df92960e5⟩ ⟨0x1f69140a20fb24a2⟩ ⟨0x6327be085b1121f3⟩,
  E.ofLimbs ⟨0x3963c9e7ecfe448b⟩ ⟨0x28c4328cb4060da7⟩ ⟨0x670f1135888f5218⟩,
  E.ofLimbs ⟨0x1d182c23141616b7⟩ ⟨0xa2c4a6ba35ea3485⟩ ⟨0xb4eeb94c25c75a8c⟩,
  E.ofLimbs ⟨0xb42b04d4586c2f13⟩ ⟨0x1a2e0db674400ce6⟩ ⟨0xf5a5c8a3d4dbd5fc⟩,
  E.ofLimbs ⟨0x67633b8394907b5c⟩ ⟨0x9366c06155553578⟩ ⟨0x5a1334490f521ea3⟩,
  E.ofLimbs ⟨0xf1fa4223aaa86760⟩ ⟨0x42b8ba3e62e5d690⟩ ⟨0xec0fd92c472f2a93⟩,
  E.ofLimbs ⟨0xafbac36ed039fe05⟩ ⟨0x8c0ebad5b8dcfdb9⟩ ⟨0x3db2f18c8756f2cc⟩,
  E.ofLimbs ⟨0x73fa2a3b6360f21b⟩ ⟨0xc93041e295dd3ec8⟩ ⟨0xa7e67167ae34e754⟩,
  E.ofLimbs ⟨0x1b67cd0e07fa3353⟩ ⟨0x5638327f5b5c656e⟩ ⟨0x962bf9a3de747faf⟩,
  E.ofLimbs ⟨0x66f43d47dc272b37⟩ ⟨0xc3dbe47ccb18b513⟩ ⟨0xd58444300426e7c5⟩,
  E.ofLimbs ⟨0x3c636f1b79d0dc57⟩ ⟨0x319f7889eecf4d8b⟩ ⟨0x8eefe3f81dc70ca9⟩,
  E.ofLimbs ⟨0xb1aa6ff3acd9427a⟩ ⟨0x1c71ba05bf545aac⟩ ⟨0x6eba27a03298e444⟩,
  E.ofLimbs ⟨0x6c1b8b9edf94623c⟩ ⟨0xdb6d75fbf5bb7774⟩ ⟨0xf532cda916525fde⟩,
  E.ofLimbs ⟨0xae33163382c28146⟩ ⟨0x4a396a8a5d2e3b40⟩ ⟨0xa96362f91feb12b0⟩,
  E.ofLimbs ⟨0x5153d05ea2882849⟩ ⟨0x08d7e0257df514b6⟩ ⟨0x6bc615e2275b2469⟩,
  E.ofLimbs ⟨0x6932b66bbdace8d2⟩ ⟨0xff02bea2c67e6c2f⟩ ⟨0x52b7a9dc934556b0⟩,
  E.ofLimbs ⟨0x6b4627da286b96f3⟩ ⟨0xec5ce4533effe7ad⟩ ⟨0x2eb781f39e8911cf⟩,
  E.ofLimbs ⟨0xe7b067a2f92854ab⟩ ⟨0x266fbb5531687f5c⟩ ⟨0xe02618479030360d⟩,
  E.ofLimbs ⟨0x50b06500486ba8fc⟩ ⟨0x4388b138b43bcbd9⟩ ⟨0x5ccbba945cd57e78⟩,
  E.ofLimbs ⟨0x69c33df5d014dfc2⟩ ⟨0xbddc398be8e381ef⟩ ⟨0x9d9bcabd1ada9ea6⟩,
  E.ofLimbs ⟨0xf5dd95692b85f8ac⟩ ⟨0xe43602e6fac4897b⟩ ⟨0x791f5a53ffa168e0⟩,
  E.ofLimbs ⟨0xbc8441901db3649c⟩ ⟨0x64e848597b6cd1aa⟩ ⟨0x3c9bbb9e6336d793⟩,
  E.ofLimbs ⟨0x10b105449bfe6f61⟩ ⟨0x34d277a4dd861e8e⟩ ⟨0x39b2b9f4aa856a44⟩,
  E.ofLimbs ⟨0x68f02cad9e1e0f8d⟩ ⟨0xb2b59dbf8fff1333⟩ ⟨0x3af284e3f5646d8e⟩,
  E.ofLimbs ⟨0xeb6826e0774a9fc4⟩ ⟨0x26dd66fb3afb2737⟩ ⟨0x1b56f31cae1b8968⟩,
  E.ofLimbs ⟨0x9f14ce54ba882788⟩ ⟨0x30d6516bd2c7d8c3⟩ ⟨0x2f889a98dec76484⟩,
  E.ofLimbs ⟨0xcc90cb595e2ab2d1⟩ ⟨0x2484c323c7f7f08d⟩ ⟨0x51ecd5f46ef86839⟩,
  E.ofLimbs ⟨0xbfee3c4b11f7f15e⟩ ⟨0x7a547adb8ed8d67b⟩ ⟨0xb3ddd8c83c8d3436⟩,
  E.ofLimbs ⟨0x8c7b846e84f00744⟩ ⟨0x6fbbe26ac778c531⟩ ⟨0xf5d83aa6870aed1f⟩,
  E.ofLimbs ⟨0xfec962586d106704⟩ ⟨0x56c0823918557277⟩ ⟨0xa131e39a931d3bc4⟩,
  E.ofLimbs ⟨0x879ecc01ff6f38c1⟩ ⟨0xbb15daf4e5574507⟩ ⟨0x6350495f87aa73a7⟩,
  E.ofLimbs ⟨0x512bb6cfe517927a⟩ ⟨0x2366e40bedbf3f7e⟩ ⟨0x781bdd341e75f119⟩,
  E.ofLimbs ⟨0xc31de2deed3dc7fd⟩ ⟨0xe8454fda4b00a197⟩ ⟨0x6677199cc2dc657d⟩,
  E.ofLimbs ⟨0x1445d1aaf6323c26⟩ ⟨0x5a6355350e9712d3⟩ ⟨0xafd3048714588b38⟩,
  E.ofLimbs ⟨0xf4871b6db59abfe2⟩ ⟨0x5f02b2d836e4f7e1⟩ ⟨0xa87a518e4af1b865⟩,
  E.ofLimbs ⟨0x31c9486da5509452⟩ ⟨0x9463ad5e714657b9⟩ ⟨0xef4f2ec88df9d5c6⟩,
  E.ofLimbs ⟨0x3ab192f663543777⟩ ⟨0xe1a310a638278a8d⟩ ⟨0x1bc149330f226f7c⟩,
  E.ofLimbs ⟨0x1634d59847d58bf0⟩ ⟨0xb27b5bc77da632d9⟩ ⟨0x65a4cbda2fd204bc⟩,
  E.ofLimbs ⟨0x17435941a006a024⟩ ⟨0xfa13e9983defd903⟩ ⟨0xdbc9af766e50cea9⟩,
  E.ofLimbs ⟨0x1e097be171b83d56⟩ ⟨0x7629e5cf97ba6176⟩ ⟨0x77976b0ae5f340c4⟩,
  E.ofLimbs ⟨0xa4b388a4b0c70be3⟩ ⟨0x93e55767d8d264f7⟩ ⟨0xa812c22ef785334c⟩,
  E.ofLimbs ⟨0x430906d7b19cf475⟩ ⟨0x8f7f5fb2d998c62e⟩ ⟨0x3c2718ef3ed95291⟩,
  E.ofLimbs ⟨0xdaa934cbc06934aa⟩ ⟨0x08a050444ec9f949⟩ ⟨0x18b541b13bc4fe3c⟩,
  E.ofLimbs ⟨0x3f8e2cfd5aad3def⟩ ⟨0xf22003f4fae278df⟩ ⟨0xe28944399c2e607a⟩,
  E.ofLimbs ⟨0x9def25b2a82f8c7f⟩ ⟨0x20c9f7b53726a3ec⟩ ⟨0x82ad234a1457be21⟩,
  E.ofLimbs ⟨0xaa43457b107d870e⟩ ⟨0x6666595d8b5e838f⟩ ⟨0xe18b5f431c2c32f7⟩,
]

private def katCell : Cell := fun i ↦ katCellArray[i.val]!

/-- 7-sibling Merkle path for cell `col = 77` of blob 0. -/
private def katOpening : CellOpening := ⟨[
  #v[0x0e13183a394261f7, 0x686476751a264678, 0x0071b082b204fdc4, 0x16615ce751319d10, 0x81db88026318eb5f],
  #v[0x44727ebe6a381a91, 0xc6570e66c345aa5c, 0xec65d76a29b786a2, 0x9ad0ca9e81478422, 0x1de621ae711f29e7],
  #v[0x51e16c478c6b9287, 0xaad23bd2df48055d, 0x138d7ebf6e29055e, 0x098bcd18ebf02c69, 0x3298b9213a4138df],
  #v[0xf58004eabc92ce03, 0xe407efde7d13f38c, 0x7434dcc22079a9a2, 0xc0bfbd4656c8ee33, 0x43ddb1657b36e656],
  #v[0x6b22d8bd3cb31354, 0x65b7cbed8cb62f42, 0x038189630508bbb1, 0x247ac1b618d5380d, 0x12fd3f383baacc34],
  #v[0x4bbf457720060229, 0xbbbe20d0184029e8, 0x3f368045eebdb441, 0x581865167beeaa79, 0xccf8313d657d4a24],
  #v[0xd10339e6a1ec028c, 0x1a35991e4530ac80, 0xedac79d4f82ce76e, 0x9faa8da2a63da568, 0x73c597ff50310de7],
]⟩

-- Valid cell opening verifies
#guard verifyCellKeccak katRoot0 ⟨77, by decide⟩ katCell katOpening == true

-- Tampered cell fails verification
private def katCellTampered : Cell := fun i ↦
  if i.val = 0 then katCell i + 1 else katCell i

#guard verifyCellKeccak katRoot0 ⟨77, by decide⟩ katCellTampered katOpening == false

-- Wrong column index fails verification
#guard verifyCellKeccak katRoot0 ⟨76, by decide⟩ katCell katOpening == false

-- Wrong path length fails verification
#guard verifyCellKeccak katRoot0 ⟨77, by decide⟩ katCell ⟨katOpening.path.take 6⟩ == false

-- Dual codeword evaluations at `katChallenge0` match Python additive NTT
#guard dualCodewordAt katChallenge0 ⟨0, by decide⟩ == E.ofLimbs ⟨0x0000000000000001⟩ ⟨0x0000000000000000⟩ ⟨0x0000000000000000⟩
#guard dualCodewordAt katChallenge0 ⟨1, by decide⟩ == E.ofLimbs ⟨0x7745e8c0da6f752a⟩ ⟨0xd246a529c1ce8113⟩ ⟨0x49b1080bcbee8013⟩
#guard dualCodewordAt katChallenge0 ⟨7, by decide⟩ == E.ofLimbs ⟨0x1efbc06951b82565⟩ ⟨0x1da6bbc8bd7fb0f1⟩ ⟨0x455fcaa3bbfd4024⟩
#guard dualCodewordAt katChallenge0 ⟨100, by decide⟩ == E.ofLimbs ⟨0xf2e40653f884d582⟩ ⟨0x4c11f2574a91558c⟩ ⟨0x6b1464cfea64b7e8⟩
#guard dualCodewordAt katChallenge0 ⟨8192, by decide⟩ == E.ofLimbs ⟨0x6560c679b230b7e5⟩ ⟨0x61d718cc7e48c2ac⟩ ⟨0xb2893afc0a3cb1b4⟩
#guard dualCodewordAt katChallenge0 ⟨16383, by decide⟩ == E.ofLimbs ⟨0xa1b93202e7a14f70⟩ ⟨0xf9d277d204e63e30⟩ ⟨0x9913f387fb4ab0c6⟩

end leanDA.Tests
