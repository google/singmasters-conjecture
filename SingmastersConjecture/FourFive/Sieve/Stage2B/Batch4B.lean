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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Mordell–Weil Sieve Stage 2B Batch4B (Pillar 6)

Proves `sieve45_stage2b_batch_4_b`: deep prime congruence certificates for `Batch4B` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch4B`). -/
theorem sieve45_stage2b_batch_4_b (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(257, 13, 42, 24)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl
  have hres : (257 : ℤ) ∣ (u 0 + (13 : ℤ) * u 1 + (42 : ℤ) * u 2 + (24 : ℤ) * u 3) := by
    have hp : Sieve45GoodPrime 45971 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 45971) ≠ 0 := by decide
    have h2 : (2 : ZMod 45971) ≠ 0 := by decide
    have : Fact (Nat.Prime 45971) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 45971) ≠ 0) := ⟨h5⟩
    rcases hArith 45971 hp h2 with ⟨valid, toJ, hM⟩
    have hpt_ex := hgp 45971 hp h2
    have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
    rcases hComb.2.2.2.2.2.1 45971 392586525373068316813723200 257 1 13 42 24 0 ((13793, 41550,
        37570, 26613))
      h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    have hfull : (257 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((13 : ℕ) : ℤ) * u 1 + ((42 : ℕ) : ℤ) * u 2 +
        ((24 : ℕ) : ℤ) * u 3) := by
      simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 45969 5)
          ([Sum.inr (false, s45Deg2 18964 36423 23353 38787),
        Sum.inl ([(0, 0x2f000ad12f5f03a4762297e17afc9ec1308a780d75660f0c9b8c26e38c918c3e), (0,
          0xab10200d59a34eb84aa302c01b2189543f9718355dde73a5b14d8736925025ed), (0,
          0x31a09bf24fbd8c20a5d9826a3674951611b678c7add25a0d7a3f0988900d8eaa), (0,
          0x5d9250aca68e8c1e192085bc3151994f87be2c878e01ae1f53f52efa3d0a99b2), (0,
          0x1cf604e80dd922bb8cf964c08af31ad94c080842a73d9bb6393288505b422423), (0,
          0x378292ea1a0683bf73250dae3f0024ce8a4921425a027cfe149e1ec8acf63826), (0,
          0x69b6607b9a8a1de3a4763c8a558f40a621e68f7972ce36ff1d865b50aa80838c), (0,
          0x716762d867f1387a7968af630b962c1164788d853ecc754402bf6122a9b35bfd), (0,
          0x7d55579eb1db4084ab85067d7c556ec50e0822c8874a78526bb68dd7a98a8732), (0,
          0x2ae63cbf8a226b1173cd63aa20511d87290278040f7f798a76f46ee1733882e5), (0,
          0x5210a406aef332b5082d62dc9fd57b5f839543f3a4cf7e5e958b45fa193a5a3f), (0,
          0x9ee7307c64402edf3ba91eb5826e25dba418838c7bf80f3e7e6ba3534ae13624), (0,
          0x316b71a47f0a42255be12c5db1431b7196ec419246a59970195f27732d8b3811), (0,
          0x8f536070a8e2ad9320ef059e5db50db0626681ac6a5b3f88b3841d0d3f8c4f2b), (0,
          0x8f1a84475571992a2a4a28e549901e61d303fcf52d140c216b96342428b61f7), (1,
          0x899379fb0bd911928a2b89b207715d85), (2, 0x20b76dfc32cf3127), (3, 0x3be86df), (4, 3339)],
          (45383, 30646, 27950, 33528))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 45969 45966)
          ([Sum.inr (false, s45Deg2 45383 30646 18021 12443),
        Sum.inl ([(0, 0x1ae39be7a25a1c5b2ec682a7a29663d2b0cf8f259b7f97f5728a3fdd9b829705), (0,
          0x560345b26582998c23c50123231c0d538b866c02626013905f0d6c7d3ba36f06), (0,
          0x73b33bf5931003cbacc5af881bad35196c7363b398ce5ff5678ead6436542ecd), (0,
          0x78598f7197aab132a9f382b70c4e2c08013651030c9519ae071d70c92ec35bd4), (0,
          0x58c6706e0fd939ce44f824489c998b23ad622dfd068c6c17547000390f0a48eb), (0,
          0x5d73a3d996265c1778dc52c4994d1d8a3bae66e3089759bf690018de434a557b), (0,
          0x934419ceb2f4287cae1a849493bd70e60f1da218461511428d5382aeb2f50d0f), (0,
          0x8c1730a78cca14449c1f0a901c546ce7448663680f98379f6b7e748d0c6f086d), (0,
          0x93b00b8f23c180ce63e66f233c3e496364e61b28512d90ad46d069f366d97bf8), (0,
          0x292785b07e47218d22931ca7b2c2901e630540c7047e0eb9a7e30c8d9fc99c31), (0,
          0x736d83a75a919529b09e63ea908ab35e384490ab5349a0b95f2d573a7b6b1e82), (0,
          0x635748e86e88087f7c8842b291717e4b93d942fa81f750759f48a44d25ed2c89), (0,
          0x79830f72271024c835d59c976b09188eaba274fe83beaa820f7071df261d2127), (0,
          0xa52249ca396776b60e930e0f4af80ecf58de6f16128e933b0e8287497a252c5e), (0,
          0x2a642ac83b739d9f0331acaa73540f148b0f11e5252c76b98faa3e5202f5a2a8), (1,
          0x232aac419574960125158054847e0572), (2, 0x46666ec678fd3bf3), (3, 0x3b1b3d45), (4,
          5788)], (18964, 36423, 22618, 7184))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 45970 5)
          ([Sum.inr (false, s45Deg2 14713 15040 40423 13059),
        Sum.inl ([(0, 0x47f338a8b0977e48af585793a2772e1c8c519208a3f1a5c7af7a56f015385b7c), (0,
          0xb4f3b4889690a44430050ab694699c5af6c820d6c7a06286cfd9567ac310574), (0,
          0x2fbc861d2c46a7fb18d55f81451a4a6c316ba9cf206e1f1d049d970201034c83), (0,
          0x587a045f8d4b4cee82381b90452c25b2a3bab38156e9355936cc833726ab9175), (0,
          0xc317d417ec466116ea74f0daa85709649380c2d51424197741244177eb23a69), (0,
          0x1a59915d844b244e411f51c370ef2cbcb1b674c331ef9a5f0a637ddc4abb4065), (0,
          0x25bc61f006a347fa01ef648f537c770639f81e981e5b530c30f7b195b282b220), (0,
          0x45057d20b1dd05a6a9772e4296297cff28bc0f258e6b241285574dec727c5397), (0,
          0xac273dab55166d65435f583a00f833b538e8879b721242a435002b585fa74536), (0,
          0xb1e6734b65253686613316f2a5d132867d5721e117358fc62c1126541568aaa8), (0,
          0x59bc2c370d767b66a4cc0d91739e3f9e636ab11725cf733b330e8eb6696f3f0e), (0,
          0x8fd8632a65781e6341e88bdb69e4891554b204d32644ac2f78ac3e24065732ca), (0,
          0x235e76c7a5f947949dd048ac778063886c3a44fd958e978d18b05179774266f2), (0,
          0xa40c2ce0775eb37e325b38d8169646f916e96d70abea2f968813079a7c7219ae), (0,
          0x26dc11921b3b8944749b34113af944ff95ca588507969ab9a86e2d03109c1c25), (1,
          0x78208e7cae72a74f307113d54ec82f7f), (2, 0xa8581c11ac519e94), (3, 0x266d5e89), (4,
          32955)], (10710, 33627, 14004, 41173))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 45970 45966)
          ([Sum.inr (false, s45Deg2 10710 33627 31967 4798),
        Sum.inl ([(0, 0x2b7366461a692d53014b611ea2ed360da5558f42059a83847b7d491c621e3564), (0,
          0x2baf9dce58490f232c010e448378abd64309432e616164f90c29a88744e671c1), (0,
          0x95614e63a58d19281dc30b470d7a6ad9ac5598ae82727ba2935c3eef3d8902ca), (0,
          0x9b7c38c1838e0d8a3e1869bd2f3d19d530fe083f728e4170b2c9a5dea6974407), (0,
          0x9d189899263a8bc02cbe015e4300a7fe1d7d1a4e601038e525fba12cac88b27a), (0,
          0xa7ec2d1109df6c4f9c641c1b43f17f6202db801e38b757bfa1a78496ac94016c), (0,
          0xa97e4aad9fde550f142e5d35645220541b73a7d8025a2ae203197e56ab0181e6), (0,
          0x110ed8858bb120acc37bd51da928cd0ff97e5da1ec985a29b200228bf25668), (0,
          0x6483954973c93c4807724e249e049a6f8b2d00c291541b4f76931e2371645293), (0,
          0x508535a1a6d9424295dc0cd1434155e7192c271067f29d602ed89ea59e73afd2), (0,
          0x7bf94c7b84f102bd626f759b956f4d31aa8b2ed42369040c33b259ad28538157), (0,
          0xc7755a2cb4759e2c299db328dd399073cf54c19f01a1a877c00df57df62065), (0,
          0x4f3796353125879b7ef10a33916c951118f03c6085d11f5f539169d5701b0f8e), (0,
          0x1c112ac9364a55924c1c07e953b0ad628431a08bb02a66bc46109db8558a6ad3), (0,
          0xe3702798a3f5a604f050d9d42ed9b156121365da26a3b7d95797517641d8ef8), (1,
          0x76c5140528eb93efb2203099ac653b54), (2, 0x38cdb1cf4bff2ced), (3, 0xf7181bb), (4,
          44750)], (14713, 15040, 5548, 32912))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 8996 20285 29390 44073),
        Sum.inl ([(0, 0x53a502eb2a3b3c957c8f6975a5a38048669d72b758041ad76ebe7d9b0a161e33), (0,
          0x664583a12d930de3ad63311620d8776cb22124125a6124c45e8ba2325c1368c8), (0,
          0x57c63f3f0d271d79635d866d4121811307e4632935600e754e4d9fd251d26147), (0,
          0x1ecb896c7156a85a8db59b4926311aadaf9a5c183ad905de8a13254941750c4a), (0,
          0xb1ca708b29801b4d95e755882e7d23f40d75105294619d583c9c68f982b5654f), (0,
          0x356c28709dc3460007f4a8116380a76076685bcd793a7574213f06d4638225a9), (0,
          0x935a11dc4a172c9f66500dfa9ce6083d9170b1a42f40224738126fbf65ef35d4), (0,
          0x2ae88443479890257e8f864342869c501bc622305f98a8591d6b09e2a207a43a), (0,
          0x310b867e844a940f6113a84fa2e8531d5afbb19411f60524a6172c9379d51057), (0,
          0xae0021c63191648b4f585137793ea209704f21bf79f00d912effa351ae34ac63), (0,
          0xe3944f7549255e62e961864c228a071df1b22620836810a03aa6022c897e3d), (0,
          0x86e42e348325a356a9c1b1cf216e8f0d5b3f49667d59609f64bc5d61402c7494), (0,
          0x2ffa1c052d3f7fce59cb41527d3057265b987486235c38c17f759f57915963e0), (0,
          0x9d191cbe1841abe6a3cc6c170c79332268957d572c0a53a6992523de177d605f), (0,
          0x8091a8c140ef9b8770322a43a1b83b9d2ce07e0559c9379b7c641276844f5eef), (1,
          0xbde448b493d217f8d262554474b434c), (2, 0x7a86838c0aed14f9), (3, 0xb22895a8), (4,
          11357)], (38329, 28294, 12918, 11093))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 45966)
          ([Sum.inr (false, s45Deg2 38329 28294 33053 34878),
        Sum.inl ([(0, 0x9216aa408490165924116aaeaf4c5b4a03eb6fce95f5391802ac4e5e26b19bf5), (0,
          0x96387215a09b660c8df2615840e529e988675d8887756c1f18b254af94e6150d), (0,
          0x3d60a33398ec494671287388785bb16c870f885805dd28925d11992f2dc1ab37), (0,
          0x59ea8d0f97726de66fa62811988b9e97774642df2883652596db24df37ae29a8), (0,
          0x94281adf067b768989ee6e964c5e71970226373f60c4640d41b795483a239d76), (0,
          0x43e12ca635658ea8d2f9c28865259fb42669be165a0869a5ac4ab4335f40011), (0,
          0x3c5703ad58a8af4061f64c4185fe89a0a9d00b18aa8c1a4a416a08dc90885ff2), (0,
          0x71665170365796c40db546ab7fc96cbf4152a9fd9cd821c8b02f6400475f6304), (0,
          0x31c539de043a02aa5ae259f2583e702d5de076a3a82371fb4f9474bf1fca968e), (0,
          0x7dff558071dd46ba7e96839a1148360b1d1f2ecda060409947967f190267236d), (0,
          0x180b6c1d919e3528aa2958cba098337a1542a6634af43177b2e9807779d22173), (0,
          0xad8ab35237dc6f4b7f0652ce8da30f7d358c8ef945c128089e157e1832b902d1), (0,
          0x72b15d9f69ce1ecb1e6928f74065984c3ac0862b0dd5a87a90a77fd4a53f56c6), (0,
          0x280e07660f5d61fca2962b8524f581d3015e89c5610b3b1c642ba2abad005662), (0,
          0xacaa049a07a54be987daa09406e20fff56544bb16aa95b8694d4322150a98b91), (1,
          0x2d0904d531cead923ce7b26e0da88fd9), (2, 0xaa587f39b2e73089), (3, 0x46d63408), (4,
          25723)], (8996, 20285, 16581, 1898))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 39930 20720 4425 19308),
        Sum.inl ([(0, 0x23ba1002ee81ba49b05a59655239f903b5344151e5aa680a5d15ad5735a693e), (0,
          0x93b781e73ad1783731bf39cda5c655ac8bb141f11e2986b35d98a96c8d61149b), (0,
          0x602725d3b3384e1c38003e7c72979bab2931ab4106ac8c6e8e6411d44c145730), (0,
          0x92447a8c633a3286268aaeda468e209729fe8c86910e81f993578c773e7e8a4a), (0,
          0x2568817708a17b42aa181c65813f4d862f8eb2ef681222c5964603e0037b02fd), (0,
          0x3e811e2c8f541f2567b30c94131e29470c7ea682540b02b17e3d7b9620121269), (0,
          0x8901ed68ccc5737084c51cc91e387586023937b2ffb32d95185ac1f29ceac89), (0,
          0xae49487e148f029f684796ed4265368f3b275d7997747ef56d7d6aad027e5492), (0,
          0x9a8917916072e4995940da3b5639cf3e7811ce5235845fa2f2a767645154f5), (0,
          0x5a3768634bf3a3bd14f41a903ee3450056168a031f9133d7b04a06c225884e38), (0,
          0x900417a93f2dad2f1903291f369f24e862fe2a75829f8404050720a612667a06), (0,
          0xa09b51d454e478e313fe3fe80f53316593cf73f7b3082a0f8b20143e4b8548a9), (0,
          0x47bf9416a7618fbe455c45c5457c4bb783f9a78a7d00731252b59ce76023a46e), (0,
          0x2bef598385e75bc52a69af089bb782572fac4dc3534672c9ac0c45f8529b4323), (0,
          0x12e0655742d11650a0f80e40978b4c61578688d41c1d0aa2734a075f3b5b5775), (1,
          0x9ce841f278dc80cd3427038fae517a15), (2, 0x7b9675108ee585e4), (3, 0x78e9b22c), (4,
          45542)], (44881, 9639, 2935, 20951))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 45966)
          ([Sum.inr (false, s45Deg2 44881 9639 43036 25020),
        Sum.inl ([(0, 0x272f156b4e504ae770564ec4a93247e90fa621f07ce94c544abe044e76c26feb), (0,
          0x8a2a06b449c786c07dc07ee64aa8039d0eac958f88a0af743a0a6c5769ee39da), (0,
          0xa6692a34ee19b4437954f795eed63065d6cb1ec0d1884a5a8832cdc284a3c92), (0,
          0x6539308179833655a11e42772d1a0e4e3d98725f2ea93f72ae17980f5b7d7fe7), (0,
          0xa30e49019eca3887037c3de40f52b0904e763de357fb044b6e0e0949769e6de7), (0,
          0x6b07a8e8335e85b93b4375ebb2e976ee1f4967e5aa550d5b82250cdd646d404b), (0,
          0xaa67371281b1971c7ae7229c84dc771a3d634e982b816fd330772f8958339057), (0,
          0x84c75e179715128f4e1839266ea4221e07f664db3e53a973639ca1424e0e65a6), (0,
          0xa5c6a3c68e66a37c3fd453f4487a114158483f8108e304dc97f7274d397a6c46), (0,
          0xace778814260200e23302ff7109a710055f17f6181386186705715c1370f2677), (0,
          0x119dabab8b8f60e8b1f52fee327b66c6454a0e047d5d80e42ef11b25464455a7), (0,
          0x9116042bb36128be4a6b2c2a08272c781b351bf0429a5c6589cd8d41576a341a), (0,
          0x98fd4815768b22e65c080f9da655afd293f0764f22f45fc128f076ab4c597170), (0,
          0x11621fe0a3889b8859d3125483b1641c4aba55d41a837a7617390d2c997c1f13), (0,
          0x8fd93e3f588a179d05f84fd8237da99b84c93c9e9a7b82e1733c754c7022407a), (1,
          0x5ab16306614d1ace7d150c289e077f4d), (2, 0x1ed08377b30806d8), (3, 0x1fbc172c), (4,
          23011)], (39930, 20720, 41546, 26663))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 45966)
          ([Sum.inr (false, s45Deg2 27959 38644 13209 23869),
        Sum.inl ([(0, 0x8f997f3c69ee14fb9242ae3797657a5b9714522b477d2cba4eb6136f719c77fe), (0,
          0x133080a2624c7c7f02ac1e9c6d9d2108a96a705aa07050e09f407951aabaa390), (0,
          0x9c0228721637681319777a3e07785e0010a2237b8564080ca1c325fc1a49526e), (0,
          0xa6899792b187d340ecb336d63c56c536a284cd30d711f1e656574eb00487ec8), (0,
          0x2f0eb2c67f2777859e9d156b9a4b3c42346880375cdf418d823d8390a6075d7e), (0,
          0x37aa1a55a18c2e0d1cd38acd76d0718624abae2060e78242954f2f8a15d2724c), (0,
          0xfd31fa4436d4d7f40e182a6086d0c0e74c69acb68ceadd223b37e20ad2a0f35), (0,
          0x18fb15f74c85b1b8aa2d3240838ca500403d33e65f824b9e93e57027398e8b9c), (0,
          0x96cb43dd8a1d1a399d02272a16cf5efb69390d210273524000efb32ba71f75da), (0,
          0x923b650f9923989a28a1008a74a1508206be6396813f432394c917dc3ae62c22), (0,
          0x657824184e51250c03f68eb5879867a465ff8249a8fe94e884e99fd687f2535f), (0,
          0x81a80d7c5e37b059489f6d2e6e5b0c9c2cbf0eb6236e7f2c836696fb053e72ea), (0,
          0x78189c895bac352653a187685ab96bf51454032575e60aa9479778285e537287), (0,
          0x5c84008dabc62f681d1f6a6e90c902e021fc032147f067071b0933b2863484b9), (0,
          0x74a56f6418c086290af49105aa8f326b0d41ae3785ec766a62cb4a7e117c165e), (1,
          0xa786dc83ac63d3b08f910a76f61776d), (2, 0x166b82676b1e0563), (3, 0xb615714), (4, 22241)],
          (22663, 13520, 9147, 2930))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 22663 13520 36824 43041),
        Sum.inl ([(0, 0x761d49f3339d51bb83ea8e1013b1aa2c67855a221835b2cb704943fc4d110fae), (0,
          0xaf56162e4b1b1eea00a820f252d1b00d49fba521b0d6049354ba3a115150771a), (0,
          0xef5a054574007cc6ef404444e8c38134aa228d474fb9f61053963ac9b754a43), (0,
          0x98c523637aa883cc4815580016027d05af0b0c90548209fe2819ab6e91f78403), (0,
          0x51a420f7a61f564a7b0c0b7e7192839c8e6643ea6c82998c4d4f338faeb42af6), (0,
          0x4c8194092f85b2ec8c998b112556878c15379c083595872302f830892e29a25b), (0,
          0x2b848f95350425b423592faa21a9761d92170916a20330d9874985ef0c8505a5), (0,
          0x965f69eaae9d279a0e3b7f3b934002096c153c899e5f7fef9e267e16af8f2eff), (0,
          0xaf7ab2a228c27c347099a7d814ab26e076937ecd686940756cd90be126b61a32), (0,
          0x86e381c88f368f2267fd894d93f7596e10f0348d1156a9812cd172d8831b892b), (0,
          0x4b2f067868d391a6296e8ddda780a0a514a48b801f6d04ee6c9e367066e078a4), (0,
          0x63a1a6d28ed19b30040c8013124c9d3032cf90e00b8369ea911720c971f27534), (0,
          0x7e8b15b703f9880a2be925511a822b2e220b5da371cd74b1636f230506629593), (0,
          0x5d31b21f5f3e19aa654fa46996e169f67d6597d9548948c45342517d2287b013), (0,
          0x3b921457480c64bc030000b46a405b2f3709957c09fa61a86fe59f3b4952ae11), (1,
          0x8ce84eb7324f8151805924f406e07acf), (2, 0x3fb609ed29913d9b), (3, 0xb7b4680), (4,
          36019)], (27959, 38644, 32762, 22102))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 40686 13667 42523 15503),
        Sum.inl ([(0, 0x7c9af4250c6b39068059a2103db0e3c4ed79679b2376e686fb389000f41539a), (0,
          0x6704116050250eaa992603cd84db2e6a741204445de94148968c7d0a099f86c1), (0,
          0xa2de941c4f46a45b1a9c7e3d401d72ec3f0e48cda52e1f6b23f796b42993731d), (0,
          0x8baea00031fc840470e6959567836ebc37c02c2f3aec0879a814a73045e72093), (0,
          0x17096fc4a9f5600e251bb17680b31a9d6a85a5f83e8a28f09961447853d830f3), (0,
          0x846686c55cdf234e318d231c694c40f9ae9b6d6355dc3017227faa1d9c1d3c31), (0,
          0xa2fa464693ac747582b987844674adcf58cc2ab9a026282e558d6d5b854131bb), (0,
          0x673f215999991015443639989fe722eab30a69337afe9347881563676918a3ab), (0,
          0x93e492136b28994236e682840d9c051541d77e178cbd743215be8d8ab14128ba), (0,
          0x8aeb320e4f66131c0b4da7476f643c230e7b91c98e3d0bf4ab3c0f9311143e55), (0,
          0x99fc26c5557343ad44ea9290213143b884e05e2a6f3c00606e8351f7aa4e0b80), (0,
          0x5a9b697b7302859a9a32551c6e7c9917588a6af2497225f239c8a7123d836ab4), (0,
          0x717882d35a759a286c4441af8cda56a54f6519614ba4598f5f63914212ee6b55), (0,
          0x9fb0000936c44f5e5481207dac0b091921e44ed193218d1a5eba0c8592ce25fb), (0,
          0x20fb89ce565101997f438dcb1d618e3574f83151918658030138725d2716415d), (1,
          0x15c19f2f133ba5b594f9070d772eb08c), (2, 0x8c7f28285407554e), (3, 0xad212f53), (4,
          37961)], (21070, 42559, 23202, 16920))]) (by rfl) (by rfl)
      · exact hComb.2.2.2.2.2.2.2.1 45971 36777 392586525373068316813723200 257 257 1 13 42 24
          ((13793, 41550, 37570, 26613)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
          (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 19237 35443 18693 10177),
        Sum.inl ([(0, 0x9fce7d8f963655905b4eab3e5f36b360871a46bc09f936a765a88849632a7f39), (0,
          0x79c48001696b4b107f57507328ab166ba6ba9cab06d9b1dc303c43205c3f704e), (0,
          0x352d6f8894988d6582c78d5c8c5a45fc534d0ed1664d5294afdd21f944ad5220), (0,
          0x98566985855b971a2a1d6e0671a188dc6c6c3a8b88b8ac5b1e0a86258cdf9d4e), (0,
          0x3aeb4e01ae29589201db55070400856c77499af32d1438b350ac68b8300608de), (0,
          0x4c226463832a2f2fa0bd3e9d9d5525fd9a071fc72a1b5c35a6826aa4ade0b135), (0,
          0x68089fd86807077678f88c522e3c9dbc456e3f84ac671dc1316826143ba364d2), (0,
          0x87b91ce9e5041de0d2ab34418033685157f78eb54991c6c433246680c77684e), (0,
          0x9d04269da96f0a8c8562673f805fda0e0046f5a51279686756a32b44f34b55), (0,
          0xb2d292663e2975fe0c872bd27b5f3a61b1b587629a84905a0ed682ab316021ee), (0,
          0x9a0d27f900744ede910a30efa4db716c51465cf5219890c49ef930622e016cc6), (0,
          0x866b2d76a6a58a889d4175036510408a212880249309205a78ddabfb144b0690), (0,
          0x281945bb817b2f8baeb19e2a48fe47ba98ca6344aa35b2e938f5656cb33b0ecc), (0,
          0xafd744a61888173318b31112716861eba440ae3ea5392aea83d8a34f3dd8b34f), (0,
          0x625393676bad68ce32657997834b1b3b35f718300c3f591512b6ad351e6c3c0d), (1,
          0x68c11be662123c91524f51a7343f4eb8), (2, 0x27cfa90728eda10a), (3, 0x1bd2db2), (4,
          11466)], (97, 22704, 4116, 33465))]) (by rfl) (by rfl)
    simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
  exact hres

end SingmastersConjecture
