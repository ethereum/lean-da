import Scheme.Spec

/-!
# Known-answer tests for LeanDA (`verifyCellKeccak`, `batchCommitmentKeccak`,
`challengesKeccak`, `publicInputHashKeccak`, `blobCommitmentToVersionedHash`, `dualCodewordAt`)

Vectors cross-checked against the independent Python reference (`scripts/leanda.py`).
-/

namespace leanDA.Tests

open LeanDa LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

private def katRoot0 : Digest256 :=
  #v[0xd1aa61aaeaa4800b, 0xea67fe1c76286cd0, 0x3a2a939bc1b85d83, 0x62407a1bca05f224]

private def katRoot1 : Digest256 :=
  #v[0xa08ff1737de289d0, 0x63ca22e5039f60d3, 0xf34a9b12889cfeda, 0x5438a64a6c28469e]

private def katBatchCommitment : Digest256 :=
  #v[0x5656781a41ba3c41, 0x94c4f4dba6a069ab, 0xc6b4f7a4196ad695, 0xd80d1e7870d02b82]

private def katChallengeSeed : Digest256 :=
  #v[0x8ca1e4b5e0c69f45, 0x97d3e68075794f2a, 0x3270bb452476c28c, 0x4c548da004681985]

private def katChallenge0 : F :=
  F.ofLimbs ⟨0x8ca1e4b5e0c69f45⟩ ⟨0x97d3e68075794f2a⟩

private def katChallenge1 : F :=
  F.ofLimbs ⟨0x3270bb452476c28c⟩ ⟨0x4c548da004681985⟩

private def katPublicInputHash : Digest256 :=
  #v[0x8c775c98fc545ecd, 0x99a608ae5ad3ec2b, 0x05fe5cccc42a8799, 0x8350265c9f90d1dc]

private def katVersionedHash0 : List UInt8 :=
  [0x02, 0x80, 0xa4, 0xea, 0xaa, 0x61, 0xaa, 0xd1, 0xd0, 0x6c, 0x28, 0x76, 0x1c, 0xfe, 0x67, 0xea, 0x83, 0x5d, 0xb8, 0xc1, 0x9b, 0x93, 0x2a, 0x3a, 0x24, 0xf2, 0x05, 0xca, 0x1b, 0x7a, 0x40, 0x62]

#guard batchCommitmentKeccak [katRoot0, katRoot1] == katBatchCommitment
#guard Id.run (challengeSeedWith (fun x ↦ pure (LeanVM.Semantics.keccakF1600 x)) [katRoot0, katRoot1]) == katChallengeSeed
#guard challengesKeccak 2 [katRoot0, katRoot1] 0 == katChallenge0
#guard challengesKeccak 2 [katRoot0, katRoot1] 1 == katChallenge1
-- With more challenges, the first two are unchanged: the output of the sponge only gets longer.
#guard challengesKeccak 20 [katRoot0, katRoot1] 0 == katChallenge0
#guard challengesKeccak 20 [katRoot0, katRoot1] 1 == katChallenge1
#guard publicInputHashKeccak [katRoot0, katRoot1] == katPublicInputHash
#guard blobCommitmentToVersionedHash katRoot0 == katVersionedHash0

/-- Cell `col = 77` of blob 0 (`128` symbols = 2 KiB). -/
private def katCellArray : Array Symbol := #[
  F.ofLimbs ⟨0x6bd067036e036f3d⟩ ⟨0xbb433337e53af5f0⟩,
  F.ofLimbs ⟨0xd41d59a6e043211a⟩ ⟨0x92125f774380f4ad⟩,
  F.ofLimbs ⟨0x078eb1e0845755b0⟩ ⟨0xab0f1920cafd3de6⟩,
  F.ofLimbs ⟨0xa6fac7109511e89f⟩ ⟨0xef807901735bbb3b⟩,
  F.ofLimbs ⟨0xb3ba2c18b303677b⟩ ⟨0xc9df7add5183a47c⟩,
  F.ofLimbs ⟨0xeac3a57754ddcd47⟩ ⟨0x7f334c1dcf0f0dca⟩,
  F.ofLimbs ⟨0x4f2887dd44c4d9a2⟩ ⟨0x76378d6f2abb2fac⟩,
  F.ofLimbs ⟨0xf41a5a89f569666c⟩ ⟨0xf02428b323245b8e⟩,
  F.ofLimbs ⟨0x8b4cd929c488708b⟩ ⟨0xdda659f294a19897⟩,
  F.ofLimbs ⟨0x1223e7c780d727ab⟩ ⟨0xeac649146972add4⟩,
  F.ofLimbs ⟨0xf5ce0cff7fbda4c4⟩ ⟨0xed7da4b7f278639b⟩,
  F.ofLimbs ⟨0x24554459247e1fc9⟩ ⟨0x10093c99614cb627⟩,
  F.ofLimbs ⟨0x686dc922c80355b6⟩ ⟨0xb681e7fc8677614c⟩,
  F.ofLimbs ⟨0x74abd649a609dc28⟩ ⟨0x12c537f840622d5e⟩,
  F.ofLimbs ⟨0x1131021877b88aba⟩ ⟨0xc2ef6953527f8c7f⟩,
  F.ofLimbs ⟨0xc32d97b73b0231f7⟩ ⟨0x860dd5b34cfd5827⟩,
  F.ofLimbs ⟨0xc7fadecad56677c3⟩ ⟨0x2dbfd90cdb13a9b9⟩,
  F.ofLimbs ⟨0x98895fe179561395⟩ ⟨0xc5a0a47b5041c1e9⟩,
  F.ofLimbs ⟨0x7ab07ba2a1cd27ca⟩ ⟨0x50a1df755266c568⟩,
  F.ofLimbs ⟨0x195f5bd8bf872b25⟩ ⟨0x7cc1f6be03a26945⟩,
  F.ofLimbs ⟨0xd7128b8a1a597ab9⟩ ⟨0x7829faa65ebc5a56⟩,
  F.ofLimbs ⟨0x782c02d8907d984c⟩ ⟨0x760053714f3e2e07⟩,
  F.ofLimbs ⟨0x505d9394f02af89c⟩ ⟨0x8cc29a15628d4afe⟩,
  F.ofLimbs ⟨0x27b411844f12a056⟩ ⟨0x7b7142eaf99f2b1c⟩,
  F.ofLimbs ⟨0xce7294597f644907⟩ ⟨0x4732109ad5a148a4⟩,
  F.ofLimbs ⟨0xa1275b4c91d425f9⟩ ⟨0xdd3a3f846d8ae459⟩,
  F.ofLimbs ⟨0x6310c48f3bc4a53e⟩ ⟨0x25053d5101ad3bcf⟩,
  F.ofLimbs ⟨0xe4afdb6ffdeebfca⟩ ⟨0xc0cfddb8855af556⟩,
  F.ofLimbs ⟨0xef35e882f8c9707c⟩ ⟨0x724ac9a6aaf4f22b⟩,
  F.ofLimbs ⟨0x5fcc9c4c5b7c8f4b⟩ ⟨0xaaa4ef40d6e84a81⟩,
  F.ofLimbs ⟨0x4fe74d643d683db9⟩ ⟨0x27b5ab400301a594⟩,
  F.ofLimbs ⟨0x70ee66744cbe4829⟩ ⟨0x7976e3548f45a0a6⟩,
  F.ofLimbs ⟨0xea8e3ebb3c6d9d54⟩ ⟨0xdb861dd037444903⟩,
  F.ofLimbs ⟨0x5ae572e8a62f8e63⟩ ⟨0x5939571e542f6e2f⟩,
  F.ofLimbs ⟨0x572532f62657f47c⟩ ⟨0xe14dd4a263b3b983⟩,
  F.ofLimbs ⟨0x26209d1dc4e3d10f⟩ ⟨0xe1904e03f68e898b⟩,
  F.ofLimbs ⟨0x684d65e67ccadb46⟩ ⟨0x62d41e51528795fa⟩,
  F.ofLimbs ⟨0x0be1ea7902d2366f⟩ ⟨0x1c1999327f34f935⟩,
  F.ofLimbs ⟨0x8b1f78ce6cb608ef⟩ ⟨0xe55e375e4221b416⟩,
  F.ofLimbs ⟨0x5dd3c22e06d73281⟩ ⟨0x49d45bdf476f5e04⟩,
  F.ofLimbs ⟨0x6b0f477efcd80feb⟩ ⟨0x5982bddfed607220⟩,
  F.ofLimbs ⟨0x33e75b585fdb44c3⟩ ⟨0x4a9235894959164b⟩,
  F.ofLimbs ⟨0xb88f0ef83fad9db0⟩ ⟨0x65799740a6e38602⟩,
  F.ofLimbs ⟨0x4ef3b154a61c496c⟩ ⟨0xe316817033179b17⟩,
  F.ofLimbs ⟨0xb69cc3d47f4b23bb⟩ ⟨0x4f5a8c4e5b6d178c⟩,
  F.ofLimbs ⟨0xec98dcda0a15d778⟩ ⟨0xbc6dbab3abdc5010⟩,
  F.ofLimbs ⟨0xeeabe2e881cca6b1⟩ ⟨0xccccedb42eb78f7f⟩,
  F.ofLimbs ⟨0x0b5c4e9e48af6cb9⟩ ⟨0xd0120770e93a15a0⟩,
  F.ofLimbs ⟨0x375d8a7640c85afb⟩ ⟨0xa441e0564197736d⟩,
  F.ofLimbs ⟨0xde7e690a5826c188⟩ ⟨0xc21ec91444620a74⟩,
  F.ofLimbs ⟨0x592af9728f914d2b⟩ ⟨0xc1ee2ec5fbe98084⟩,
  F.ofLimbs ⟨0x102744e6484f9307⟩ ⟨0x07291062dd921e42⟩,
  F.ofLimbs ⟨0x347b33eb9bf40ab8⟩ ⟨0xb90a318b8f601310⟩,
  F.ofLimbs ⟨0x47f02b29bbe4335d⟩ ⟨0x3fa0e14e90396bbe⟩,
  F.ofLimbs ⟨0x73a1f1a1e958db40⟩ ⟨0xdef670e56f127d30⟩,
  F.ofLimbs ⟨0x474916ebf20b9acf⟩ ⟨0xfee48a9c1f69644d⟩,
  F.ofLimbs ⟨0x71485618d9851b43⟩ ⟨0xcf6f2ef0d58e2ef1⟩,
  F.ofLimbs ⟨0x9551f236ba1a6eca⟩ ⟨0x90d1ed615874806f⟩,
  F.ofLimbs ⟨0x46685053ef7c6ff9⟩ ⟨0x16ce0cba8dedd38f⟩,
  F.ofLimbs ⟨0xd112c4d3dff12f65⟩ ⟨0xd3993dcf4abacbef⟩,
  F.ofLimbs ⟨0x1dfc76d40bf93ee2⟩ ⟨0xda6e080e87c31d5b⟩,
  F.ofLimbs ⟨0x8282ec2533f2da03⟩ ⟨0xe087f2df39f811ce⟩,
  F.ofLimbs ⟨0x4501fb8a43f0a48f⟩ ⟨0xade5dd529d154e20⟩,
  F.ofLimbs ⟨0xa2602680a1f15573⟩ ⟨0x30299c84aeb6cc03⟩,
  F.ofLimbs ⟨0x7ff6e62955e12cd8⟩ ⟨0x0e58a970ad4b7d3f⟩,
  F.ofLimbs ⟨0xb5bc5f9bbd49cc92⟩ ⟨0x210494bf735130b6⟩,
  F.ofLimbs ⟨0x734508daabbaf7d3⟩ ⟨0xe8fa6a7319acf836⟩,
  F.ofLimbs ⟨0xded53fab62cc09ec⟩ ⟨0x74e37254366777cf⟩,
  F.ofLimbs ⟨0x5413fde4bfcd610a⟩ ⟨0x53b1b55b182f8b7e⟩,
  F.ofLimbs ⟨0x13f533dbfadd2d74⟩ ⟨0x31b2034b8bf309c2⟩,
  F.ofLimbs ⟨0xc6b915c7b2197b43⟩ ⟨0x00b9e7ae8954f3d5⟩,
  F.ofLimbs ⟨0xa0cbe8e88b890496⟩ ⟨0x84a8d6c946139273⟩,
  F.ofLimbs ⟨0x1ce394e3ffa2673a⟩ ⟨0xec40dfa9cdc33c2b⟩,
  F.ofLimbs ⟨0x0b9c6f21ed4d21e8⟩ ⟨0xa8e16686ff1edde3⟩,
  F.ofLimbs ⟨0xf24909cd37949b12⟩ ⟨0xf44c9703f6c5119b⟩,
  F.ofLimbs ⟨0x28081b9e2c6f18e9⟩ ⟨0xf6d97713768764ba⟩,
  F.ofLimbs ⟨0x2e667d8b6c34abb7⟩ ⟨0xc8685916c33e2d4d⟩,
  F.ofLimbs ⟨0x6fbdf8e40dd7a9d1⟩ ⟨0xf7608e360a308a74⟩,
  F.ofLimbs ⟨0x738127599c609a31⟩ ⟨0x98cfe8ddea3e87b6⟩,
  F.ofLimbs ⟨0xd0efbe3c32bbb70c⟩ ⟨0xce317fbc01bf9b75⟩,
  F.ofLimbs ⟨0x3d6ef099223fb6ba⟩ ⟨0x0d3fa1e6fedd0f1c⟩,
  F.ofLimbs ⟨0x5c18ac03aab9f356⟩ ⟨0xfc6310d18b1a1acf⟩,
  F.ofLimbs ⟨0xd052695df92960e5⟩ ⟨0x1f69140a20fb24a2⟩,
  F.ofLimbs ⟨0x3963c9e7ecfe448b⟩ ⟨0x28c4328cb4060da7⟩,
  F.ofLimbs ⟨0x1d182c23141616b7⟩ ⟨0xa2c4a6ba35ea3485⟩,
  F.ofLimbs ⟨0xb42b04d4586c2f13⟩ ⟨0x1a2e0db674400ce6⟩,
  F.ofLimbs ⟨0x67633b8394907b5c⟩ ⟨0x9366c06155553578⟩,
  F.ofLimbs ⟨0xf1fa4223aaa86760⟩ ⟨0x42b8ba3e62e5d690⟩,
  F.ofLimbs ⟨0xafbac36ed039fe05⟩ ⟨0x8c0ebad5b8dcfdb9⟩,
  F.ofLimbs ⟨0x73fa2a3b6360f21b⟩ ⟨0xc93041e295dd3ec8⟩,
  F.ofLimbs ⟨0x1b67cd0e07fa3353⟩ ⟨0x5638327f5b5c656e⟩,
  F.ofLimbs ⟨0x66f43d47dc272b37⟩ ⟨0xc3dbe47ccb18b513⟩,
  F.ofLimbs ⟨0x3c636f1b79d0dc57⟩ ⟨0x319f7889eecf4d8b⟩,
  F.ofLimbs ⟨0xb1aa6ff3acd9427a⟩ ⟨0x1c71ba05bf545aac⟩,
  F.ofLimbs ⟨0x6c1b8b9edf94623c⟩ ⟨0xdb6d75fbf5bb7774⟩,
  F.ofLimbs ⟨0xae33163382c28146⟩ ⟨0x4a396a8a5d2e3b40⟩,
  F.ofLimbs ⟨0x5153d05ea2882849⟩ ⟨0x08d7e0257df514b6⟩,
  F.ofLimbs ⟨0x6932b66bbdace8d2⟩ ⟨0xff02bea2c67e6c2f⟩,
  F.ofLimbs ⟨0x6b4627da286b96f3⟩ ⟨0xec5ce4533effe7ad⟩,
  F.ofLimbs ⟨0xe7b067a2f92854ab⟩ ⟨0x266fbb5531687f5c⟩,
  F.ofLimbs ⟨0x50b06500486ba8fc⟩ ⟨0x4388b138b43bcbd9⟩,
  F.ofLimbs ⟨0x69c33df5d014dfc2⟩ ⟨0xbddc398be8e381ef⟩,
  F.ofLimbs ⟨0xf5dd95692b85f8ac⟩ ⟨0xe43602e6fac4897b⟩,
  F.ofLimbs ⟨0xbc8441901db3649c⟩ ⟨0x64e848597b6cd1aa⟩,
  F.ofLimbs ⟨0x10b105449bfe6f61⟩ ⟨0x34d277a4dd861e8e⟩,
  F.ofLimbs ⟨0x68f02cad9e1e0f8d⟩ ⟨0xb2b59dbf8fff1333⟩,
  F.ofLimbs ⟨0xeb6826e0774a9fc4⟩ ⟨0x26dd66fb3afb2737⟩,
  F.ofLimbs ⟨0x9f14ce54ba882788⟩ ⟨0x30d6516bd2c7d8c3⟩,
  F.ofLimbs ⟨0xcc90cb595e2ab2d1⟩ ⟨0x2484c323c7f7f08d⟩,
  F.ofLimbs ⟨0xbfee3c4b11f7f15e⟩ ⟨0x7a547adb8ed8d67b⟩,
  F.ofLimbs ⟨0x8c7b846e84f00744⟩ ⟨0x6fbbe26ac778c531⟩,
  F.ofLimbs ⟨0xfec962586d106704⟩ ⟨0x56c0823918557277⟩,
  F.ofLimbs ⟨0x879ecc01ff6f38c1⟩ ⟨0xbb15daf4e5574507⟩,
  F.ofLimbs ⟨0x512bb6cfe517927a⟩ ⟨0x2366e40bedbf3f7e⟩,
  F.ofLimbs ⟨0xc31de2deed3dc7fd⟩ ⟨0xe8454fda4b00a197⟩,
  F.ofLimbs ⟨0x1445d1aaf6323c26⟩ ⟨0x5a6355350e9712d3⟩,
  F.ofLimbs ⟨0xf4871b6db59abfe2⟩ ⟨0x5f02b2d836e4f7e1⟩,
  F.ofLimbs ⟨0x31c9486da5509452⟩ ⟨0x9463ad5e714657b9⟩,
  F.ofLimbs ⟨0x3ab192f663543777⟩ ⟨0xe1a310a638278a8d⟩,
  F.ofLimbs ⟨0x1634d59847d58bf0⟩ ⟨0xb27b5bc77da632d9⟩,
  F.ofLimbs ⟨0x17435941a006a024⟩ ⟨0xfa13e9983defd903⟩,
  F.ofLimbs ⟨0x1e097be171b83d56⟩ ⟨0x7629e5cf97ba6176⟩,
  F.ofLimbs ⟨0xa4b388a4b0c70be3⟩ ⟨0x93e55767d8d264f7⟩,
  F.ofLimbs ⟨0x430906d7b19cf475⟩ ⟨0x8f7f5fb2d998c62e⟩,
  F.ofLimbs ⟨0xdaa934cbc06934aa⟩ ⟨0x08a050444ec9f949⟩,
  F.ofLimbs ⟨0x3f8e2cfd5aad3def⟩ ⟨0xf22003f4fae278df⟩,
  F.ofLimbs ⟨0x9def25b2a82f8c7f⟩ ⟨0x20c9f7b53726a3ec⟩,
  F.ofLimbs ⟨0xaa43457b107d870e⟩ ⟨0x6666595d8b5e838f⟩,
]

private def katCell : Cell := fun i ↦ katCellArray[i.val]!

/-- 7-sibling Merkle path for cell `col = 77` of blob 0. -/
private def katOpening : CellOpening := ⟨[
  #v[0x0804f99c5795d32a, 0x8c9f63d0e56448f8, 0xdfcb5ef189c5bfdb, 0x5324d843f75a7514],
  #v[0x838d1ec5bc93b835, 0x90835ef6f6dc8b62, 0x9d2e4743f2922593, 0x28fc34cae9ff3d94],
  #v[0x938014b3bf0a3e00, 0xd8b37c208286f4d7, 0xb356f095f7ee49be, 0xc23b308fbb7ebd75],
  #v[0xb1f04dfec43d2cd5, 0xe4d8abea2c8f93d4, 0x9bc8f1196fd2debb, 0x13fa664483e3eab6],
  #v[0xf63da8350deb192a, 0x81b5e614adc68439, 0x2330b89bdc44c668, 0x15987e5239d01ffd],
  #v[0x1b51c21248371505, 0xc2a15fa216de7bc0, 0x909f4fe1675f96b6, 0xa07cf4f1bc456d21],
  #v[0xfd10d689ce8488bc, 0x8cf3e4822b116e00, 0x11f4719790250895, 0xfce9f4a6f06bb274],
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
#guard dualCodewordAt katChallenge0 ⟨0, by decide⟩ == F.ofLimbs ⟨0x0000000000000001⟩ ⟨0x0000000000000000⟩
#guard dualCodewordAt katChallenge0 ⟨1, by decide⟩ == F.ofLimbs ⟨0x8ca1e4b5e0c69f44⟩ ⟨0x97d3e68075794f2a⟩
#guard dualCodewordAt katChallenge0 ⟨7, by decide⟩ == F.ofLimbs ⟨0x99653656cbede39f⟩ ⟨0x123421b9e06d4756⟩
#guard dualCodewordAt katChallenge0 ⟨100, by decide⟩ == F.ofLimbs ⟨0x06733987340a582d⟩ ⟨0x1698f749a3f9eb57⟩
#guard dualCodewordAt katChallenge0 ⟨8192, by decide⟩ == F.ofLimbs ⟨0xda7d1a32019c745c⟩ ⟨0x180420d7cabb58bc⟩
#guard dualCodewordAt katChallenge0 ⟨16383, by decide⟩ == F.ofLimbs ⟨0x380c2db71bce0ca2⟩ ⟨0xc3f39b17b4fb9a15⟩

end leanDA.Tests
