/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import SingmastersConjecture.FourFive.Sieve.Stage2A.Verifier

/-!
# Mordell–Weil Sieve Stage 2A Stage 15 (Pillar 6)

Proves `sieve45_stage2a_s15` (`2521412999101279483200 → 73120976973937105012800`, `q = 29`).
-/

@[expose] public section

namespace SingmastersConjecture

/-- Packed `±`-coset walks for Stage 15, `p = 37`. -/
def s15P37Walks : List S2ACosetWalk := [
 ((1, 0, 0, 0), [((1, 0, 0, 0), true, 0, [0, 16]), ((-1, 0, 0, 0), false, 0, [0, 13])], [(1, []),
 (14, [0x17a19462b71786da058]), (2, []), (11, [0x62c6ba97e021fa])]), ((0, 1, 0, 0), [
 ((0, 1, 0, 0), true, 0, [0, 23]), ((0, -1, 0, 0), false, 0, [0, 6]),
 ((0, 0, 0, 1), true, 23, [0, 6]), ((0, 0, 0, -1), false, 23, [0, 23])], [(1, []),
 (21, [0xcc25addce3fc16400900f345faf]), (2, []), (4, [0x13d383])]), ((0, 0, 1, 0), [
 ((0, 0, 1, 0), true, 0, [0]), ((0, 0, -1, 0), false, 0, [0])], [(1, []),
 (27, [0x5c508fbd2d74b13f40dbf73be49e01af74f])]), ((1, 1, 1, 1), [((1, 1, 1, 1), true, 0, [0]),
 ((-1, -1, -1, -1), false, 0, [0, 27])], [(3, []), (25, [0x114221f39133db017e312e7c8e207ca0f])]),
 ((1, 0, 2, 2), [((1, 0, 2, 2), true, 0, [0])], [(1, []),
 (27, [0xc752e579e2206fd9eec1f0aba3282975856])]), ((-1, 1, 1, -1), [
 ((-1, 1, 1, -1), true, 0, [0])], [(1, []), (27, [0xe9804831949af5e7cc8c585bab28125c395])])]
private theorem s15_p37_ok : s2aAll (s2aCheckCosetWalk 37 15 29 29 73 (33, 12, 25, 27))
    s15P37Walks = true := by decide +kernel

/-- Packed `±`-coset walks for Stage 15, `p = 83`. -/
def s15P83Walks : List S2ACosetWalk := [
 ((1, 0, 0, 0), [((1, 0, 0, 0), true, 0, [0]), ((-1, 0, 0, 0), false, 0, [0])], [(1, []),
 (3, [0x2431a]), (2, []), (22, [0x3c20a78cb97237fdaa08b6989c723848b11])]), ((0, 1, 0, 0), [
 ((0, 1, 0, 0), true, 0, [0]), ((0, -1, 0, 0), false, 0, [0])], [(1, []),
 (12, [0xf221782d445153d43f0]), (4, []), (11, [0x36a5413e66b110765e])]), ((0, 0, 1, 0), [
 ((0, 0, 1, 0), true, 0, [0]), ((0, 0, -1, 0), false, 0, [0])], [(1, []),
 (17, [0xeee1c4359adb49f05bc07bc6e01]), (2, []), (8, [0x4be8417e5ca08])]), ((0, 0, 0, 1), [
 ((0, 0, 0, 1), true, 0, [0]), ((0, 0, 0, -1), false, 0, [0])], [(1, []),
 (20, [0x5431640815a0a95f8900ccc65705db6f]), (2, []), (5, [0x29e70d58])]), ((1, 1, 1, 1), [
 ((1, 1, 1, 1), true, 0, [0]), ((-1, -1, -1, -1), false, 0, [0])], [(1, []), (6, [0x12e921823e]),
 (2, []), (18, [0x4cc7a0f6681393fcf94847e253567]), (1, [])]), ((1, 0, 2, 2), [
 ((1, 0, 2, 2), true, 0, [0])], [(1, []), (3, [0x56ae7]), (2, []), (6, [0x79452743f]), (2, []),
 (14, [0x16af5954c53472f6bc388c4])]), ((-1, 1, 1, -1), [((-1, 1, 1, -1), true, 0, [0])], [(1, []),
 (22, [0x2582638807438c518df27cefef34b709d05]), (2, []), (3, [0x46c40])])]
private theorem s15_p83_ok : s2aAll (s2aCheckCosetWalk 83 50 29 29 60 (16, 47, 12, 54))
    s15P83Walks = true := by decide +kernel

/-- Packed `±`-coset walks for Stage 15, `p = 1867`. -/
def s15P1867Walks : List S2ACosetWalk := [
 ((1, 0, 0, 0), [((1, 0, 0, 0), true, 0, [0]), ((-1, 0, 0, 0), false, 0, [0])], [(1, []), (201, [
 0xb4d5f36bae48af14d831746ffff0ff9243ff09dab11a897d2f4429c6a4cc0f364963214a8a52fe31ddd498b248469a,
 0x140e0436135e31f3cf287f6bb950110adcc11852d6022c8cfb70ee3c1f072177f104ecd505baf35a08f91d874179fb0f,
 0x4e2636d6163ba3ee4ec1c873d3d824c7d416bed3bb96de1f32f87c5d5fa98a72a8247cbeecd0e6dfb8721d3b96760f6,
 0x73f21b624250275c50d1be106d415a5a55d8e2c118d63ef2942c2d77fbee3a3b15cf0855ee4e5d9db184292498bf7e8,
 0xa6c9e77d3d876b0166117c208979e752721bed891610685fe143d60f207ae9e8ecebf13ce3273b6c124cbfaedf70e25,
 0x49e3e8919484951f657786a6597fbacc4f05dd4f248cd63ef9eb029ebe2fcfea91011c4])]), ((0, 1, 0, 0), [
 ((0, 1, 0, 0), true, 0, [0]), ((0, -1, 0, 0), false, 0, [0])], [(1, []), (201, [
 0x12f18fc6d0360dd401080e9ac5c0bb98be44b710a887bd4f7493b74291e98e4baebc306612dc9add50e6e55958a73de4,
 0x6e3022db5aad7b8663d88ff3159e403edf7a516df01d10f7c50aa31ed2ac0afb3ef3816eeb233b2a78ec79376dc3097,
 0x13a97036043f789c12ee7f2ef188e0ad6b1f7bd28894cc3147c457be5395ba225a645a566f6178cdd24dc5ef1c951911,
 0xaa246e1b4b396f9d22d5b477689cfbee527d426051ccfcb1b657da11726250eec2034bac5b2fac68042f3fc82b100db,
 0x2cd676b09707229eea9249503b5a39e547d9697c1953a215ea60e63e50999fd4bbb79bf09031d824274b21f1a86d9f3,
 0x40aa62b8e1c0834b26fc19e9ea6aed43ed9361f6a8e7782b29f3e61c79994a68342e05a])]), ((0, 0, 1, 0), [
 ((0, 0, 1, 0), true, 0, [0]), ((0, 0, -1, 0), false, 0, [0])], [(1, []), (201, [
 0x4e6d02b7cc5dbade9e1194965e7be68f9ccb8a99d649233814741b13c222668e59603bcc91639f99a1f5c49a645f464,
 0x10fdfa28cabd4afb080f53f09ec43160b52f32d8f0af955578321064d9d3081fc8642d297a087ab185c07308ca2c9bb0,
 0x13be5583d386b5030fffdbea00faa60bf552eecec335f5ae4b284b2bb859d09d2805cb4e32115d5193a637015e4738c5,
 0xbe7040b861d68de5f72dd352e6fe7239b82829fcfc08595f76ab30a4c29bf72868936455ce7d6f1502ecba11f43e3e3,
 0x6846f4ffa766bb54f063fd1d32f004c91e796d4f582658e876ef7a3a1630e221412e55f3edab48a783cf25dde3aeb0d,
 0x3631099618a689a4962f93a8fcd2eb3cc217d61beee41c405e1d797c8960c81ee0472a5])]), ((0, 0, 0, 1), [
 ((0, 0, 0, 1), true, 0, [0]), ((0, 0, 0, -1), false, 0, [0])], [(1, []), (201, [
 0x3dd0377540608d0a7054b90a567252cc531e3d9c28b36a934c1d459d0698d7b2916baf1b122506b98ade047507a1a37,
 0x54d251c15405b7d66c3bb66aa5a22312e7ab54927170e9c2198b864f3b53fd73d054a7392a202a27be00183e9fe1953,
 0x12f2666b6bf6b275b85ab8ed8a631826cb46d0f7815d31d6d8f5100c7f9b53f86dd662d2e6ebb0a4db7922c196bbf6ad,
 0x7a409d59260bbef66045a3576ab26f7adfb31424050a2fb35619ab19a7472b46ea02dbf7eb21a713090f5f8ea513135,
 0xf6ba928eee734466cf99305145d2b647212c79298da3f1540d89033c23b0132db4d19c7361e3fa669dd621e259532a8,
 0x66dd810ac52be708dc2d648707187e4fe1b0b74ec9d51a2d23dfbae2f5588865fa78b4])]), ((1, 1, 1, 1), [
 ((1, 1, 1, 1), true, 0, [0]), ((-1, -1, -1, -1), false, 0, [0])], [(1, []), (201, [
 0xfa4679da8744a05c296ece055e17524f8c8a620575f5d50815e9e7957e40fe267d1a1e6cea92f6cf9638efa86397235,
 0x701f298e5109184cb6deb47cafbf64603f057601dd9e9c633ef6454c8957f9432551832059e416ab2c61a1ce8a0c55f,
 0x3f1602c3e6574f0b86623a4cc39ca1ce6defb613e999cc522169be3154d957c1afc5110d20af78e0b21ff153225bc07,
 0xe9589d28e923ae64b3c43dfaa5fa33dcf76722dbe3dd536d1c25dfd019905afaf173800a74497c2148f8b2c329ff0cf,
 0xb5c0b675c00ff1a513548c8319125db9cf9a8e82a636086c9cf823b30dfdebf5e906f391f7284d347227a1698e6e4ff,
 0x320cbaadad9dd6d10cdeb568e3db5ea28f01405d1fe4b83b70d5aa8a170c3bf7010f418])]), ((1, 0, 2, 2), [
 ((1, 0, 2, 2), true, 0, [0])], [(1, []), (201, [
 0x9a637734d85ec874eca2b39935c691466568496a8d8d9276e21bc0ded121100e7ea5cb7d24649e843c3b40b51509415,
 0xd29d8bc66f5a83a54848ee79fcbd3e48795815f28574f6d639b35896783a93b263d995330ecbd584b8158bddec983c8,
 0x103f80196ec8c6b4a197ec0aa17da6a19e8cf6707b6a12062fe1738c1bbb467cf73142a87531b918a9dd04ae38680d78,
 0xe8903475b4d8b76f185ef4cd51904e1832d2fe9215f02ae619a9b4925a5047bd05c1282d4ed95f5d8f5c524dcb2736d,
 0x29cea0700bade5e56116adf02acd4a1d4ea7e20c25c04d4196ef84e09db83d340858149144f01c8f2f1bb8c4d491845,
 0xce81b30996497f6c2647b950e492530fe1a1bf6ea873dbf3513b7cac85aba01d9a8f0e])]), ((-1, 1, 1, -1), [
 ((-1, 1, 1, -1), true, 0, [0])], [(1, []), (201, [
 0x139d6bd7109dc6c4d4222b1a57dd08b0740cedd99247975148cd7583bf40ad68344c5204d631daa41a8e316582384b13,
 0x7db6e72a0d2f1d95c346d5007a7fdd4f6fa8a82625c3fb3528f9c728e30e933fc7c1407e5e68f2defcc17172d1a02a0,
 0xb0af381bf4a48275f9119a93ca6c10ef0ef808ffcdc5c97bb22ade7f332b4ee80fe3a87714425c4ac5d6da49e95526a,
 0xd969c4eb6f91f14579c6e981f98d330476d338fe3b5ee7c1737e56ce3a21cb4e0f5e850d4c4db2e6d4157cee1ecf399,
 0xbeb8b6f00a5f093cef2e054f11dbeb9c6d2d707963e319f0b27b8260c4aefb67686a2023cd84bdbb0a9aef367e0b234,
 0x22c86e3cf493ab642ef21656da8d0c6449a660768bd87d7a348ccd942372622fe9749c9])])]
private theorem s15_p1867_ok : s2aAll (s2aCheckCosetWalk 1867 747 29 203 35 (863, 1759, 1809, 1212))
    s15P1867Walks = true := by decide +kernel

/-- Packed `±`-coset walks for Stage 15, `p = 2467`. -/
def s15P2467Walks : List S2ACosetWalk := [
 ((1, 0, 0, 0), [((1, 0, 0, 0), true, 0, [0]), ((-1, 0, 0, 0), false, 0, [0])], [(1, []),
 (27, [0x5fe9a02ff9bface3dc9537ab1d82bad5c8cc9887259908b481a27d080f0cb69593456ab300a2])]),
 ((0, 1, 0, 0), [((0, 1, 0, 0), true, 0, [0]), ((0, -1, 0, 0), false, 0, [0])], [(1, []),
 (27, [0xa053f6f6721c4a30f26588badd9923886308791d1aa758ab7f2d03863550196efafec167a455])]),
 ((0, 0, 1, 0), [((0, 0, 1, 0), true, 0, [0]), ((0, 0, -1, 0), false, 0, [0])], [(1, []),
 (27, [0x8f1d3cabf0308cdce14ef067d4a81c33a5e153b168702ce7e51fda6c1bd8e3cb6d9d6142bcaf])]),
 ((0, 0, 0, 1), [((0, 0, 0, 1), true, 0, [0]), ((0, 0, 0, -1), false, 0, [0])], [(1, []),
 (27, [0x7bd823254a8b2e8d2d5df4f9a111fd649d6d87cabb60a51892959734d7c5c513b296e29b8a97])]),
 ((1, 1, 1, 1), [((1, 1, 1, 1), true, 0, [0]), ((-1, -1, -1, -1), false, 0, [0])], [(1, []),
 (27, [0x94648e9aa06b6966bfacaf1c9c3d628105bdcbd34b270ed4064871f7d999c6ef7aa279f53b28])]),
 ((1, 0, 2, 2), [((1, 0, 2, 2), true, 0, [0])], [(1, []),
 (27, [0x8b7cd103fc9d4cfd58026f172088ea25f2e2f3c4baaa7775680f470c84058740ee0374a52b37])]),
 ((-1, 1, 1, -1), [((-1, 1, 1, -1), true, 0, [0])], [(1, []),
 (27, [0x104b2458f4e32953ff8fc68f61409fae931bd12660271aa980734e2419bb005ef0f5a7bb6644e])])]
private theorem s15_p2467_ok : s2aAll (s2aCheckCosetWalk 2467 987 29 29 34 (2353, 743, 538, 832))
    s15P2467Walks = true := by decide +kernel

/-- Packed `±`-coset walks for Stage 15, `p = 6551`. -/
def s15P6551Walks : List S2ACosetWalk := [
 ((1, 0, 0, 0), [((1, 0, 0, 0), true, 0, [0]), ((-1, 0, 0, 0), false, 0, [0])], [(1, []), (201, [
 0xa4f3cffc0f54931dbac71115bc5edc4061baa05d6acfee9d02d69aa1b616b2964b372aa351533739a23d81d1ed2f465,
 0x13af304410bc897faaa8a164d35cc47710081c9c130fd0b70f370697c22b8f50e79b851bae3d333e5317fa91a7938e20,
 0x12233657e3f8178ac8abff3e471cd800c74e1a55cb0a2fd06bee38c0ad470307d85abd9c56cfe5268ab6ee4ff826f00b,
 0x85c6aca71eccdc8a0a8bcf6224f1e76ba28f97204d25e58cf79fe1b2dc0fc46b76068dc9d2a4772bf27e4fffed8db81,
 0x3add13d5671bf3764957aa2a4a4b9afa561ba0e9197644877982db08f138275e4b0df483dcd36c7d584c0fc2d7d8e45,
 0x121b067863ea0bec322f5f6eb60b5646d421721f34ac2384929a1ed192b1c17328249b50bec430916f578c240c08c1bf,
 0xd288c4c1ba6c88806b3ddb3997ab6a8ba6ea138a5c346c301f9ae75c36483a72db])]), ((0, 1, 0, 0), [
 ((0, 1, 0, 0), true, 0, [0]), ((0, -1, 0, 0), false, 0, [0])], [(1, []), (201, [
 0xdf4726695d20dc2731d0dfcec2d5f4e05c51ab574b6c21cf79ea1ddbf58999ed7dfc20d27c03a0b60484f98ec6702fc,
 0x717625e7f0118078e1fb68a43916e9f4538194c5fd561e27570c0d77a6b42bd7484fb6abf630c97e2a4c6ee24b4b162,
 0x11f5a89fab73906e26bc086652341aec80b8a3f0be15b6af9bdffb11e73ac52ea27bcfe3aaafcb06a530d1bbee044b3b,
 0x155905c962d6729eafa475e1e4f69c52d8104f43527debc9e954ae6cc7ac4194b1054545f386b6c8d2cd44d5c385d66,
 0x333376246147e74eaf03d1671da7ead6ce9d9a367e324a17afe8251ca92529283dcd932fb9d5213baed13300a68f014,
 0x61d6ffad04dc4b938a59ac4c09fe5e4d78a5fc69ceacef276d1021d471e674b89cb017e58494997a36d6db05489439e,
 0x22d0c6001b5bd45713193c1eea3e26e0e5a14068bdb2dd1acadf304afd88b5a7929])]), ((0, 0, 0, 1), [
 ((0, 0, 0, 1), true, 0, [0]), ((0, 0, 0, -1), false, 0, [0])], [(1, []), (201, [
 0xa1526268f5838c7f61217704c8071dbb1f8f883c021afc1b7c302c479a5b33c3764244703ea429740b9d97e552d39d0,
 0x8b1222b946fd1769ea835119f8bcccf383c7b505640b05389686171d8c86878c928fb570d6cd789f7d0c72b7fc6b5ca,
 0xa008effb08cde92c43f73915452617391d9b01789aa56169b15c9c8c24c04deade22c42875e1abb2a70ea4bcbe942e0,
 0xe15621f371efa17700031b6aa451e3fe52ce7c9a501b006dac2a2a356ad47cf6079d22a42400659eef01e0bd96e9b32,
 0x7b079d9977aa89843403242f5aa63c24e562e53056e45947e3f6a7720fa9cf314921b602b513cb6be865f260ddbf6c1,
 0x10c58f12abacde2a112af8fffdf4b11767e795409ae8326160c0fd3ac426169454b972f7f10c8b6da56c68147ce77b0b,
 0x16b22f44c552bba0d8befec6154e11ca33e28dc333fcca4aa33f327c071a25cedaf])]), ((-1, -1, -1, -1), [
 ((-1, -1, -1, -1), true, 0, [0])], [(1, []), (201, [
 0xda04b08c3cbf82b466de64268d21edd9acf695cc8c4666b8da62e22f7770e97e061f5541049dd700a5db566b51d02be,
 0xf3f1c5c1fd3557ed6d2da0529aa790b90503ff854b3e5beede3aadca094edcafe8ea520ff889c5bd35b028c5841ba61,
 0x1ef033b95c4beb7f475e9c40d6aacdff7a55e3cc245b8cf43ea4f94b2a287650bc6aa85900d8deecf2478101104d77e,
 0xfcbcb6398824561da8463cd623132eb09e5bd3c3d64f09985b7ec065415df298eb5303d7313f69b5067d1976f7c567f,
 0x10fd8d0048c2383d10bac6af141b49e049ce9d3565a4362bae04131b7f24defda0eb888b2f2613f0ce98b9e5b8dfceea,
 0xb6672f0daa87def0d3158df238680a92f89e14311c2a16fcb01d53a8aecfbe50c887128d4db363aac24d84db281d189,
 0x10747949fed05ea077f9e35268fb20e97529c7192d818e974c88983fa74d19a527a])])]
private theorem s15_p6551_ok :
    s2aAll (s2aCheckCosetWalk 6551 5241 29 203 30 (1128, 1415, 3240, 1769))
      s15P6551Walks = true := by decide +kernel

private def s15Certs : List (S2ARow × List (S2AVec × List ℕ)) := [
  ((1, 18, 24, 24), s2aWalksTable s15P37Walks),
  ((0, 1, 1, 22), s2aWalksTable s15P83Walks),
  ((1, 2, 19, 1), s2aWalksTable s15P1867Walks),
  ((1, 2, 16, 18), s2aWalksTable s15P2467Walks),
  ((1, 3, 8, 18), s2aWalksTable s15P6551Walks)
]

private def s15M : S2AMat :=
  ((0, 1, 1, 22), (1, 2, 16, 18),
   (1, 18, 24, 24), (1, 2, 19, 1))

private def s15Minv : S2AMat :=
  ((14, 19, 28, 12), (18, 0, 8, 21),
   (7, 20, 5, 4), (20, 7, 6, 16))

/-- Stage 15 scalar-cascade step (`q = 29`). -/
theorem sieve45_stage2a_s15 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hin : ∃ v ∈ knownVectors45, ∀ i : Fin 4, (2521412999101279483200 : ℤ) ∣ (m i - v i))
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∃ v ∈ knownVectors45, ∀ i : Fin 4, (73120976973937105012800 : ℤ) ∣ (m i - v i) := by
  have hcerts : S2ACerts 2521412999101279483200 29 m s15Certs :=
    s2aCerts_cons (s2a_m2_prime_sound hArith hComb m hgp 37 15 2521412999101279483200 29 29 73
    (1, 18, 24, 24) 0 (33, 12, 25, 27) (1, 18, 24, 24) s15P37Walks
    (by norm_num) (by decide +kernel) s15_p37_ok)
    (s2aCerts_cons (s2a_m2_prime_sound hArith hComb m hgp 83 50 2521412999101279483200 29 29 60
    (0, 1, 1, 22) 1 (16, 47, 12, 54) (0, 1, 1, 22) s15P83Walks
    (by norm_num) (by decide +kernel) s15_p83_ok)
    (s2aCerts_cons (s2a_m2_prime_sound hArith hComb m hgp 1867 747 2521412999101279483200 29 203 35
    (1, 31, 106, 88) 0 (863, 1759, 1809, 1212) (1, 2, 19, 1) s15P1867Walks
    (by norm_num) (by decide +kernel) s15_p1867_ok)
    (s2aCerts_cons (s2a_m2_prime_sound hArith hComb m hgp 2467 987 2521412999101279483200 29 29 34
    (1, 2, 16, 18) 0 (2353, 743, 538, 832) (1, 2, 16, 18) s15P2467Walks
    (by norm_num) (by decide +kernel) s15_p2467_ok)
    (s2aCerts_cons (s2a_m2_prime_sound hArith hComb m hgp 6551 5241 2521412999101279483200 29 203 30
    (1, 61, 95, 47) 0 (1128, 1415, 3240, 1769) (1, 3, 8, 18) s15P6551Walks
    (by norm_num) (by decide +kernel) s15_p6551_ok)
    (s2aCerts_nil)))))
  exact s2a_stage_known_step (M := s15M) (Minv := s15Minv)
    (by norm_num) (by decide +kernel) hcerts hin

end SingmastersConjecture
