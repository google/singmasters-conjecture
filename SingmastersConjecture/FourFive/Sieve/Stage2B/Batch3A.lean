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
# Mordell–Weil Sieve Stage 2B Batch3A (Pillar 6)

Proves `sieve45_stage2b_batch_3_a`: deep prime congruence certificates for `Batch3A` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch3A`). -/
theorem sieve45_stage2b_batch_3_a (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(181, 19, 136, 45), (193, 21, 27, 173)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (181 : ℤ) ∣ (u 0 + (19 : ℤ) * u 1 + (136 : ℤ) * u 2 + (45 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 4253 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4253) ≠ 0 := by decide
      have h2 : (2 : ZMod 4253) ≠ 0 := by decide
      have : Fact (Nat.Prime 4253) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4253) ≠ 0) := ⟨h5⟩
      rcases hArith 4253 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4253 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 4253 392586525373068316813723200 181 1 19 136 45 0 ((142, 2905,
          2023, 275))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (181 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((19 : ℕ) : ℤ) * u 1 +
          ((136 : ℕ) : ℤ) * u 2 + ((45 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4251 5)
            ([Sum.inr (false, s45Deg2 3319 2295 2897 3700),
          Sum.inl ([(0, 0x792058405c305fc0fc002e10d50029800d10c860d75033301550e6b0722031f), (0,
            0xd090c750e5c035c05430814000507dd0359035e0ffe0e0309ae0db30ce303ab), (0,
            0xc9c0335053b0cc3065e09a104de0488028f05d00d20093409d006cc0a4a0f28), (0,
            0x6030c000fac0f7c07f5087709f30a2900d6023309050427021a048c0de0053e), (0,
            0xcbd0a0609800b680181034f106f0647077b012505c702ed0c2700fc07770d35), (0,
            0x1d80b1d0b52062c0a99078908640919036c0048079f0d8202e1039d0acc0274), (0,
            0x1ba06c1014105af020a0cbd04e805cb081d07250efe05cd0b2303d409520f1f), (0,
            0xb490aa008fe026402c2088e06550a3703c50a8f0b100de3006106d4001f0e64), (0,
            0x2ce04cd0a2a0fbc0dd60f140dfb01cc0d7c0c8f094d047e099404460811100e), (0,
            0xe73090901a6056908e1038b051f0bd00260095705e50cca0a1b03c4067e1035), (0,
            0x15a050c0656038801000fb20f1b0b26037a0fff0e3302d505850b59001f05b7), (3, 0xf420269), (4,
            829)], (3739, 2384, 401, 841))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4251 4248)
            ([Sum.inr (false, s45Deg2 3739 2384 3852 3412),
          Sum.inl ([(0, 0x5090ff1062f0e050fc80f2308cb0d3b005d103c106f07d804d20c490a921018), (0,
            0xbe0a280c9104f1025b0ae609020b340b52010b1067041608f30eca043a0022), (0,
            0x104a0d1f063c07b605c5065e069208c4022b0d110ee60aa90dc4014f0bbd0a53), (0,
            0x1500b2310710dfe0d050151026d09fb05b20de902f308e6056f0b6b06520600), (0,
            0x2db03780429103804fc01b80e5504170850107a0ac30ce20a3309780cf9047c), (0,
            0xf5f08c30b1c06360d5505d2072d012a0366007307ff07170c250d9103930cde), (0,
            0x6e60e5a106003400be705b909b203d30f120177045b0e2e0866052a061005ce), (0,
            0x41800640c6605750c3d105f0706042d06f003620a7403ad0eaa05f1073b047b), (0,
            0x5b30665106b0e70042f0487032208870bf4018f078202da0a9c09560fd50eda), (0,
            0x7b00df8016701fd0315090f03b207cc0a3504c80f660e6d0c8f0b9f01ba0369), (0,
            0x5ee0d9e0f0f0a2c0e3906e40dff077608a7096603e805a01049107b041803f5), (3, 0xae60e6e), (4,
            2754)], (3319, 2295, 1356, 553))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4252 5)
            ([Sum.inr (false, s45Deg2 2426 1447 1112 1690),
          Sum.inl ([(0, 0xfd2083f0f4d0e070df50f4b0eaf062a0d8e0a2f067b103c008e0c02000b0cdd), (0,
            0x9e80343089810640aaf0b0f0c4b036f077209a508ce051008dd0d8205ab0c2f), (0,
            0x815059f0c73033500ff079405c40d4b065b0ed709c604f50fc30f5f05bb0c6a), (0,
            0xfd4072f058e074f0f2100560d0b09c8016f0847064f08680d6104b408ba06d8), (0,
            0xc9a0c230a640be602350eb60a9c07b70702047d04b40f940a77011508ed0bba), (0,
            0x6c1031508040f3b0a9508dd01e807910d64054008b20ae70b7f0d480c0b0458), (0,
            0xf990de9059e09dc0c0004d40f6e0ec3086608620f8a0d900eda0a09091d096a), (0,
            0xc6506a0031b0ef10cb90504014104810d950b7806a60ab3063c08b006530c95), (0,
            0xb3f0cdf07e802d403ad0b0504c907ba02e302610798031f0ba90ad2025c01da), (0,
            0x210d8d10080e7605b907fe0daf044c05870a670c8a04860f5306a0076b0425), (0,
            0xc450d0c07fd04b0032f09c60e480bf90d160044103e061902a70ef60df70a43), (3, 0xc930a93), (4,
            800)], (3823, 3706, 3707, 2378))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4252 4248)
            ([Sum.inr (false, s45Deg2 3823 3706 546 1875),
          Sum.inl ([(0, 0x63c09b6087700c80b6002a0057d0a100ea30a16095b072f04b702ff0b620632), (0,
            0x7840f1c05db0641072b0f510f7b0cc605bb027d0bba0b0f029a06df0786016e), (0,
            0xae0b170feb07ac053404d504bc038c0ef608b302010cc3011e0e28093d0140), (0,
            0xb53043e08ef09190d68082b0510069a0b6e07a409c80f58078b01910d530f95), (0,
            0x99b03e603690ff304770c360f02001f062802f40dd80cf0014709b701d3025f), (0,
            0x56e03b50b8107a30c4b05e5086d0331074f0ee40afb0160010f0f2d00c00ef2), (0,
            0x3e8097809460c9d0c8d06bf01e7097b013b0dd10a910ca807eb0601018a097c), (0,
            0xaf400cf0ed3029605cd09a304c7045507af037704bf024002c606fd05e6006d), (0,
            0x79099101200e8702cc0ada0f7d034a0b5b049808bf0833065307e70ed40497), (0,
            0x90305630d16109109660e4f02d80bc1001a073101dd101e065808ff0c100bae), (0,
            0x2d20c5b0d33099201a40cc90b3704e00ea9070607c605db0b8600d90cac0e77), (3, 0x7c80f00), (4,
            545)], (2426, 1447, 3141, 2563))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 1307 3120 4186 3043),
          Sum.inl ([(0, 0x1ab0e560feb045101d90eff0f8304ec0774090500090546048508c20485006d), (0,
            0x542080c04f004d9019708300d3800d4097b052702f70e1a036f0aba0b6b0d76), (0,
            0xf770bb400580fec00590a3c089b091f0e761040000501d70bda0798075d068d), (0,
            0x27e0a680d3306ca05360826034502620cbd031410640c5102a7099409cd02cb), (0,
            0x9830fc2060f09720688019200700e9e057b046d0b1a084e0d8b03d809ca0e23), (0,
            0x772066f0f440c0e0afe060103c606cb06360d2e0a2d09eb0242052f096107b4), (0,
            0x11501b20b7e078a0fb0048e0e2302d8038b0b66101d09ae0ec20c1706e60518), (0,
            0x83a037401af026b07be08a30eb003a109a40e760d1500dc1092033608fd0b63), (0,
            0xaa0bee03c50929060d09690d020af405130f8101430e0405a30b4b02720362), (0,
            0x87800500c9400d70e090d8900630e15096e0ad60f090d66071906980a8207d0), (0,
            0x6b804cb08d30db80f3501590eab01b71050027205a3063c08390e840a1c0797), (3, 0x86501a5), (4,
            2204)], (2939, 2571, 2805, 1985))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 4248)
            ([Sum.inr (false, s45Deg2 2939 2571 1448 2268),
          Sum.inl ([(0, 0x6a30a2407b9053c069705e50c12008a02b20dfe0b1a0eed0f3f067d07f603d9), (0,
            0x9b20ac8064d0c36027802eb06b20f1709bc02fe03e3093e027305a00cb1038a), (0,
            0x8c2097400f209f202750c3f0f6f03290ba80b61050503c70b6707f30b580f46), (0,
            0x899000106f90227046e016504210783037b08cb016e0deb09840cc00faf0dc0), (0,
            0xce6049b00b50979073b09fa0ce60a8500470b7f0f000a7101d7094308930223), (0,
            0x454008e08c3090702c204fa0696007808ef06be05b702120a3e0df60fce07e9), (0,
            0x1a408cd1083064b052905ad036107e8092e0ed609940b7910080c5901aa0bcf), (0,
            0x789067e09bc0cae0fa4064b0b5908bd0bb10edb0557072106b20cce0f220782), (0,
            0xeb6000300f704ac058109700cce0faa01710d6101bd0c1a05820e200c750145), (0,
            0xf6d0fd806a60ca50bf305c310630bde013e0f150768028e0fac0e9008c002df), (0,
            0xe0b04210eba0e4500550fab0a2f07e9047f0df308500a580eb40229053a106f), (3, 0x3e708ae), (4,
            1137)], (1307, 3120, 67, 1210))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 3421 2315 1626 3420),
          Sum.inl ([(0, 0xdef0e1307540c010ec5075c0cc30c0c0d080a3e04a20454101b0c6801c107e8), (0,
            0x41400860125013906190096048606ac09bb084506bf0ff407fe00e509b20182), (0,
            0x1a00c9a0c010a4304270ed30d8b0cf105f0008f038e06490d790c2b0d87021f), (0,
            0xb750bab0c2005b107a601040e6604f70270101f106b0e61019d065205a505d6), (0,
            0xf40a8a07bb09d300cd0332076a02d90b8d00f400bd0a6e08fd04740eb40b95), (0,
            0x3f609140cad00d50cca02b1018e0c3808e501df0be909a90d7e0fe007c707cc), (0,
            0x38f036402570d07077f106a03170a4d06230ab8060d0dc9062d0d6d078e01de), (0,
            0xf080e5c092a0aa90aab0f500fa001da076b049f0fe20fbe09230a490a2503c1), (0,
            0xa8c0b250ce70da4099a017e06d70c670d0e0fd103c706d7020610900b600a52), (0,
            0x86509bb03c60bf307170a2100b30c2c05120bed06e00d510ffe088806b80ea6), (0,
            0xa9005c008f90fab09d807bc08970e4902e20afd0b9c00e501360795035a05f0), (3, 0x9c10469), (4,
            2611)], (561, 2301, 3354, 427))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 4248)
            ([Sum.inr (false, s45Deg2 561 2301 899 3826),
          Sum.inl ([(0, 0x69c109b0fb0011d078a0dd809d308480eb309d601ce05f8076a08ff07d9047c), (0,
            0xa5e0a1209b509450f530231072202320c9000c005420fa60ebf0c4e10940e64), (0,
            0x5f20869015108f009e801ed0e6d0a13020a0a260fe108ea103b0b4f02be104f), (0,
            0xaec03a6051009160c6a08fa04980a42052e056d0a4501d9074700e509640877), (0,
            0x7700f3003f50a730a3a0cd90d3c0ff207f901d50dae045b000f0c6909610f0b), (0,
            0x276072804780d1a0a2c106e028b0bef0b200d31025f0138052e0e5d086c0b96), (0,
            0xed10e690d8703c804430734032909140c13030d0a8202690e320efd0e2b07db), (0,
            0xe6f08d10d0006650a760f530e9e06a3054c0fe70b7f041c0edc088a04810f6e), (0,
            0x3370e4d0e9a01730b100126019d04fa0d3301c20dd202360352085703d005c1), (0,
            0x6cb0e2801a801be0c750cbb0e160d4e021505610ccd099907ee08a80d170160), (0,
            0x2250fe8007b0e9c051d0a6a0c3f032b10490ec5024509aa09880bda0dbe041d), (3, 0x97c003a), (4,
            2602)], (3421, 2315, 2627, 833))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 4248)
            ([Sum.inr (false, s45Deg2 504 3960 642 3509),
          Sum.inl ([(0, 0x6b60a5d100f0d4304af034103980d6f0456103b04f9107703d202d008900442), (0,
            0x32e0b370231099202f90ba60bde0bfb095703ca021604ac008f0e6a0e510970), (0,
            0x6a0012200530ed60e1e0ff505e503a2062406c506c6027807c40dec0b620342), (0,
            0x7c3071c0cd001600e6902100421082a0347035600ee051206780c6100890c5c), (0,
            0x583106b00f603e90b3b014d02930f9b0e530e9907c8068b013507ff0be80e9f), (0,
            0x9a806ff00b7056d089a0898085107ed0d8109f40bee06030af006300f4c0d39), (0,
            0x44b0990084101cb011e00060f590bae00c602030d4005cf0fdc0e0808200fbe), (0,
            0x270b30049500550ccb0587073c0d510daa0b26074b10310b7508d0017a0d13), (0,
            0xae40f960a63045e024c095d092801d809b7001301fd0ae909f10c2b0a5b0612), (0,
            0xd0e09f203eb1013009c097206dd082d052e0c880a9501470824088108c105d6), (0,
            0xf54076f09d00b72022700380d730ba10845057a0c010ef1003f0a570fc10160), (3, 0x6920d0f), (4,
            930)], (2694, 1781, 1438, 406))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 2694 1781 2815 3847),
          Sum.inl ([(0, 0x2c90f830ef50c3e05971047043509010bc2002903b900c902a70e00043b0e84), (0,
            0xa640c97081b01bd071a000f0c5a05b5034a0a6903e60d9902340606031b0b6e), (0,
            0x7720c890dd4037c08260b1c0a840a6b0b0c07250e6a0b060c5402ab01690b26), (0,
            0x5e8037a0e580dc109f1007805da0ffa0100062c0cab01b504c90757010408f8), (0,
            0x92900cd00f8104f04c402ac02f800fb0170048a0e4610640fe40a9f03830d4e), (0,
            0x3b9101e00490a520184014a066d04ad04fd03b306dd0d7103390f6602250709), (0,
            0x75c08960d0a06640730053305ed041900be0b8009890a670d41103808550fa7), (0,
            0xc960c3c107900670ee202eb0e5c00a60dd8090704ba09310e970dcf08a80606), (0,
            0xb8e028d01a008b808e70a0f0d550c820a9a101a0ad9079a080c0eae077d059d), (0,
            0x60302af0f8205270092097007b80ac3069202b409da09500fc408dc0c1203c8), (0,
            0x7130176045e0a690be10c270acc0a960dfd0c940625035c07490c4b0e0f0d18), (3, 0xac607a1), (4,
            2465)], (504, 3960, 3611, 744))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1500 2891 3626 3569),
          Sum.inl ([(0, 0xffc068404550ac7103a011c02ce0e6307360e1900170e7c010f034303800c36), (0,
            0xdac044f041c02b40b0210570806088a021d019d0bbe0b7805620b7608e90227), (0,
            0xb3068302c309f40a4201ac04d607cc0ba900fc057601540fe20ebb0a000ff1), (0,
            0xeb901180ef4031203450670089b0bea020d072c01120ad00fa405e0093d012e), (0,
            0x4d900a1058c0288089a030a0514066f07c1002b0a2e102506c70d1b05120144), (0,
            0xc3c00da088d0ef00cec0dbd07e308cc070209f80dbc09c40adf027c013b0e88), (0,
            0x93506ee100104260d6703cc04e8102902a102bd0e6d1014043f06f8004f1034), (0,
            0x10750ebd0bd80df10c980f560165018002c50f7b01150c04004c0a6d104d0769), (0,
            0xb5d0e6907a7011c034e0bfe10510d88051c0d030477098301050f9d0da805d2), (0,
            0xd9f045401df0c6e0a79004605eb0f070b940dbf052505bd10100ec600f0074d), (0,
            0xc6a04e3104b057805fa01b100090c1401c50fba06ae0f82001e0da608bd0aa1), (3, 0xd9e0f26), (4,
            166)], (2358, 971, 1578, 3262))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4253 2552 392586525373068316813723200 181 181 1 19 136 45
            ((142, 2905, 2023, 275)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 4156 372 727 1217),
          Sum.inl ([(0, 0xa880bfe0d4d09bb07fe037f0191066e05920b3d08a60772095808430c0d0c86), (0,
            0xcaf0acc100901680147019e02be012d0a1d0e0b0be5023d043c0e090c070f2d), (0,
            0xdfa03720fcb0fcf039002a40103035b06770a040d010e2b108d0450093d042e), (0,
            0xffb022a0e3f001500c700c60673090a068d05d607a80524005a08560a700837), (0,
            0x105903ca02a30ef2005a0f0200eb0769043d07b90441057606d807bc03b10ae2), (0,
            0x9360831071c03e5053b0b9e0e150b60029107bb092c0efe104e02670308001b), (0,
            0x7c405c407ab04c0096d043c0a4f01d2034c00a90f9d0d380a1e05f008bd0523), (0,
            0x1e506840a7f0b7d0fb30ba201d502ff0713096002c30c3900fd09ac03cc080f), (0,
            0x2b2035000ff0e22008001da0bcc0cca026700db0bbf0a2501d80d290f620730), (0,
            0x60b003d07d70a1c08d602091028075b0ac2003f000d0c7a055601b10d960e7e), (0,
            0xb00040f0f380f7c0f8c015702b20a43055c0dd00a790cd006040d8606c40178), (3, 0xf700a07), (4,
            934)], (129, 3513, 405, 2338))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (193 : ℤ) ∣ (u 0 + (21 : ℤ) * u 1 + (27 : ℤ) * u 2 + (173 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 6827 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 6827) ≠ 0 := by decide
      have h2 : (2 : ZMod 6827) ≠ 0 := by decide
      have : Fact (Nat.Prime 6827) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 6827) ≠ 0) := ⟨h5⟩
      rcases hArith 6827 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 6827 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 6827 392586525373068316813723200 193 1 21 27 173 0 ((6765, 1450,
          1926, 4361))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (193 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((21 : ℕ) : ℤ) * u 1 + ((27 : ℕ) : ℤ) * u 2 +
          ((173 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6825 5)
            ([Sum.inr (false, s45Deg2 5356 5082 2262 3149),
          Sum.inl ([(0, 0x10080b151181114d18ef146408000db60086046305b30ad10df80d1d06f60035), (0,
            0xbae17671a9a13741a0806df19ac01ad04ed181713680e7618010134090f017e), (0,
            0xd1e037a065507be181d00ee16e8116013c2076d0d850f1509c3119107111744), (0,
            0x11130e8d13600981161e08dd0f9715cc145a04ea07ef048b163506c0070b1801), (0,
            0x116c17d114b61765079408e9145310800b6a00e40dbe037b00450a9815d51379), (0,
            0xc0c01430db808490c06126e075c0a8f085102b90f911a6f0dfa0f5200ac0e7b), (0,
            0x197414f510a608dd078812a706460eab092c0233075705ca04a2134d098e0ab9), (0,
            0x121f0b2d162b06440e570ce9034b059c0f62070915ea15a61a730cc0057706fd), (0,
            0x19dc00bf064509fb180f02850b2305530d590447101d12c117660f9706281312), (0,
            0xde1a9d05ed130016a40cc107ad07f60a0302b2039c16fd13c6106114041603), (0,
            0xc56072d06ae0a9016d9130906c3006d13b917340f49197318e8114c02531104), (1,
            0xaec0d3d0cd0115d08ff0d8a0fb402d3), (2, 0x19c30b390ce60a2e), (3, 0x51e0e5f), (4,
            3171)], (6344, 4466, 5224, 4556))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6825 6822)
            ([Sum.inr (false, s45Deg2 6344 4466 1603 2271),
          Sum.inl ([(0, 0xd80036812db0e8b14ba16e911870e0f1a2306b20f2f12380f9f085b01451414), (0,
            0x16f1155513410a230971166d19a30a5715bf059d05a1086b161b19ef0bcd0172), (0,
            0xd63139c0d73050b0f65083f0af709ae0b07015a143e09fd02070f8a022f1a39), (0,
            0xe58018a035f193a0f950661133e16db0354040f0123160b13aa1a1c10be03af), (0,
            0x138b11d50ae609ad0b860d4b193c03350ba313c80c61182715b8050c0a720beb), (0,
            0x14c114d159e100b0d021717066d0b6e0421143c17dd11b6150813de177f1aa7), (0,
            0x1a4713f1009a02c70d530bcf15c60a780f07102315d70345174e158d040c12ca), (0,
            0xfc10e5900de0b0c14b0044602f601c7012e0df11672115716ba035d11230360), (0,
            0xb8f14780b0f07260adc06d708e319dd0c4f158d107a06cb191f182117540f2d), (0,
            0x545144808df0d6013f3101806921a790d65176614350c9b17f40b6a0e0c07a4), (0,
            0xb6511b3194a0b0a090b065215f1001a00a60c4f147a0ef31040177a17c80260), (1,
            0x37f066905ee108414d903d504ac01c4), (2, 0x1623132e115a16d5), (3, 0x168107c1), (4,
            3780)], (5356, 5082, 4565, 3678))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6826 5)
            ([Sum.inr (false, s45Deg2 5522 6657 4551 5492),
          Sum.inl ([(0, 0xa51110f0f3d19dd17e109d507ce1170196e12480ece00730e790e2b15fb1393), (0,
            0x14ad06fa1a1107ab182c03fb098100910b531722100c08250c7a098b099a1957), (0,
            0xd0409bb0e4904c716c103fd00dd0a9508eb07e002ad001c1503147b088c01c8), (0,
            0x7b218830ac7179d12341196131e0590059b063f143107ea153d0f870b0514b2), (0,
            0x894096c042b0cb802690b6c0e6c0756144819e1107617b918e9057a03520a9b), (0,
            0xf800b4217d404f1175c02b21a5a13fb0f4f0818058e07a4162a019a04c607f1), (0,
            0x1537139002741102104e013c0c2a0b4e0632097814f8012806a909c111160275), (0,
            0xec001ac01a5167315071a1107cb169c027501ae18e5065e0dad1079049a0cd6), (0,
            0x111a07610be203490ebe03250a9a014018060fa01055102014ca0e5e1a130b1d), (0,
            0x13da15880e79191b06cb0aee04ba14b60b421681019b0e451672143f0aaf0a60), (0,
            0x10f7188204c713c201fb07440945075e157111fa0071147a08ff0f0411f30f0c), (1,
            0x1245115b05a015621a780cdb025d0f36), (2, 0x2c00bfc11ae0e58), (3, 0x11231723), (4,
            533)], (4836, 6301, 5782, 132))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6826 6822)
            ([Sum.inr (false, s45Deg2 4836 6301 1045 6695),
          Sum.inl ([(0, 0x9ca00620e91012b11df0e7b19ed095c0574057f199f1a64097e067b0e910d10), (0,
            0x828122208b714d1013d01310cf10780135f08f3068a107714cc195f16231a8b), (0,
            0xd6f0dcd167200ed14601888130a19f2034e0fea0dd21690009817480c7a0e6e), (0,
            0x2630344047117b516cf14081989105617fb06981236113f080311bd15f518d8), (0,
            0x340cc113dc085c0e5c1272146118d7178b03470ca409600dc5115408ce01da), (0,
            0xde0044c0efe052b041303520a6405950336071904c7162315f0002914861291), (0,
            0x17c90f311933131510940d801143064b0b3e1a1d14c10b7d0b6407ff03a6049e), (0,
            0x13510cfd073a03e4087912b10c731027010c0fdd03eb070d02b9095b07d016ad), (0,
            0x1082160f04d300ff179717d803970136192705dd12c8008c0825197006e20c99), (0,
            0x163d157b1a25169605010b7b0fb80c3b0ea50f9703fd095817c3131904a7089f), (0,
            0xf3f13c108291a5a07e8059b15fa0ae40ecf15470b6e02db0324061e0eb11076), (1,
            0x14280881083a01a900630e1d116f04f9), (2, 0x1533173f14e403ca), (3, 0xd800578), (4,
            1949)], (5522, 6657, 2276, 1335))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 6708 1277 3914 189),
          Sum.inl ([(0, 0x7b017720772060f08ac0a44197d18250386166715fe05bf0757009e07670de0), (0,
            0x184f01581405025b19fe0b1f095c02ee10c309f50aa4057e1821059908c91a56), (0,
            0xc8201f300dc076406550d5d16fb16dc0a370274182d0c8605660c0505d60b7a), (0,
            0x46917760a4f196008f904840b0c069811880dbe16e8096315e912b80082143c), (0,
            0x1a410f2b0fe10a3f1853072a047c159b0ccd0c4a15c107e4198f085b11350c6b), (0,
            0x9af10ac1739023a13440c56102f0c5415320f1301cf0bcf182a05f804d8145c), (0,
            0x4e00dd1099f08100d3d045e10400dd6137d0b0c100a011b057d038a11cf115e), (0,
            0xe0516a815aa121511ef142a185c108c0c8610630af2005205080f56091404ef), (0,
            0x15806a1084d012a198601f401c71186179a085b16e3083902c70c1805a115b3), (0,
            0xc9f073713550f1612300153008a1a600aa6043516410e4d0c220c07063b08a9), (0,
            0x76127712d512f712890619128918440a7707331855170505500e5613b61906), (1,
            0x144919c216f2024a14640b6418c31989), (2, 0x185b18a30e560cc7), (3, 0xd0f0761), (4,
            5340)], (2111, 4732, 6661, 4563))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 6822)
            ([Sum.inr (false, s45Deg2 2111 4732 166 2264),
          Sum.inl ([(0, 0x461002101610c2f09eb053d15670a90008a127f14131a0f0e3306530833096a), (0,
            0x15420b1806190d240c0000d20a55029f0e59073f0d19059d17d516db02de11d0), (0,
            0xc5e18840dad081708880a9406450d3c10d418a90011157f11fd19590d0014e8), (0,
            0x45e13d30053168603000349025916d90dfc011f1501147a12f0030c04a31326), (0,
            0xd48060b0f4814e21a690b6616f301bd0e0905fc075c101a19c41806056715f4), (0,
            0x6f505fd12490263147d084403f00cbc195a15d3198415e6143e012913cf0209), (0,
            0x116305ac02e706ca11ff0651024e15c512ea0d37066d06080e7a198108160fab), (0,
            0xded0a740abf13a6045106ba0d9409c813cd079c1768058d12610c4814c1091f), (0,
            0x17fd0ebb175d0b2e005e00740d3b15d5124c0fae09ae089c052100c5085f12f8), (0,
            0xf80190c17cc07640aef097f00e419fc15fd12f913a814e30b521233177e00ea), (0,
            0xfa40579180f19de1a4505700bee134f0b230b71022b11c810550e1c170b184d), (1,
            0xbd2047305dc05c60c1117330e2e01aa), (2, 0x1a501472055a0d73), (3, 0x2a10d7a), (4,
            3098)], (6708, 1277, 2913, 6638))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 6573 3188 5327 2450),
          Sum.inl ([(0, 0x1a0e0db611b40a78031b115c19e7054902d41a2f1427108401f60588108917fc), (0,
            0xadf00d919b40d2a152f17580c3515c6198e0b7f0d3c0d73132210360d630acb), (0,
            0x7e616f017a90ae4123c0aba036b009b02500e86110507bb06750b1f16dc0bb1), (0,
            0xd95030d128b0b2b10010857064f0fbb101712ba16b20fe2186b01240a120b19), (0,
            0x159b062200fb06760b2410650f8b186912bd19580afa08c108c718ab05840455), (0,
            0x79d0ddb16a413d711b617030ebb11e800ae04140ddf1a080b0c1a2f0ea41377), (0,
            0x5ab0cf3142709040ed906b4129608bf0f500ad3176719b31a0001d4044509e1), (0,
            0x5fe173f0eda0cef17e8079108e60c26146907881a2b0eb10018047c0d120d0c), (0,
            0x152c15be0248179b15261536072c19580050024810cb032917a604e10c9c070d), (0,
            0xdc10476019e08340dcb088e0adf06dc098708ee0ce20b79129a111a15bd02cc), (0,
            0xb300a7d0031043a182c104013280cd2028c17ee15ba0737137813bf14ec19b1), (1,
            0x26407f20e5006b01090184817e010e6), (2, 0x1678172b0dad126b), (3, 0x4f50034), (4,
            5346)], (6773, 5547, 5216, 4690))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 6822)
            ([Sum.inr (false, s45Deg2 6773 5547 1611 2137),
          Sum.inl ([(0, 0x1a130b39015f060b0e4213c703dd19b9190b10140bf20eb90eb903ff0bd3061c), (0,
            0xf520a3b0a8c094f0feb187e070c0d7601a50937198f12ef075009fc03e1097c), (0,
            0x11ba174301431949153803b5009e0a0c12a700a1001b033d0921025215280151), (0,
            0xb7203050b801a1e0a24146b12af15c6135e03081232136c0e9b0bdb02df0008), (0,
            0x9fa0549118e13911a56140a0317088110b113bf13901a09044f01a510db0e9d), (0,
            0x9ab09b300430ee50da807590f4b012a06d00a34055915a1011e1728111810a6), (0,
            0x18371536112f080d0ee618a015330241032f06aa16050cb6196b1a7c0a340a9e), (0,
            0x9410d05010405ea0bbb0b0108130fc111431397153517d108870d62067c0d71), (0,
            0x18a00472161503a6147b0c53168d0c3c003218ad05090d7f032b125906a30380), (0,
            0x137e10291624106a0c6a177706641686058d184f19ef12ea062d02700bf50894), (0,
            0x1500026f1752021707390d5b0c9f192a09261aa103f10871094f140404bf08ab), (1,
            0xc5e12290dc5101d0daa15420d170b8d), (2, 0x140059810e90f72), (3, 0x105114fd), (4,
            3238)], (6573, 3188, 1500, 4377))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 6822)
            ([Sum.inr (false, s45Deg2 4901 6134 4633 6509),
          Sum.inl ([(0, 0x49005fa155c15ec0ab305d90c100b491a2b032c1a5e03a113fd02370807069c), (0,
            0x13c508e3023e167307f702d518e704dd06c40d19090001e3152f0cbd02321511), (0,
            0x15b6140519540ab4162c14eb1aa917860153025802f7092614430b8b07070514), (0,
            0x2b90b0313601a1f038104e108cd09a50db40ef008bc090307af07081778046c), (0,
            0x14ae05460041011304c302c30cd619c50be1015818cc1621127c0a740ff80ac7), (0,
            0x1644141d13e2082e140f116516510a481670035416c41458095308d400b31847), (0,
            0xa1a1a6e0e1f08bb0afe0d91177716cf004517a10c260eaf0e0d04800be008b5), (0,
            0x7a901460858029e178f0186078d0d2600ca165b0ffb1456083e1a8c0a520306), (0,
            0x739108112f709b811ab01a612d817ba02b60856142615f9105203bd02011a40), (0,
            0x14a208ae17240d7a020019701014197e03d1143502f01878104517ea02a51560), (0,
            0x109b0936131f04e1140c06d20426153a17360b4a142c0b861a50002916d60f7b), (1,
            0x5160a74065113b70290099b0855135c), (2, 0x65e10a717f80c6a), (3, 0x1d818af), (4, 6561)],
            (5382, 634, 3924, 5762))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 5382 634 2903 1065),
          Sum.inl ([(0, 0x18df10cd06f3112b0deb070007210c8c1898190a0b3a0b070254053a0135022a), (0,
            0x99812cf00c10ba3155e1801039f1474190013a417af0d970b0b099412cf046c), (0,
            0xfa307cf0d9d0d98114b116f0d9517d60745177a08a015220966184113f504b1), (0,
            0xad8107515381622087e1a3706dd115d0083035e022d07350c1c147a09ba02ed), (0,
            0x79c0efa110b0e01134e012213610d20068e0acf18a216740ae308d2093a02a6), (0,
            0x15a30b34058e1184154318c204e1035705a816930bff0e9515e20265171d09c2), (0,
            0xd4910810888129711fa00b308b207b3040d17401aa3002b007702d018080c98), (0,
            0x3d1185005e70ba00db1124c07ec17a319751501110f0bb90805199e036d04d7), (0,
            0x17ca0fd0098216a40d8d15a70233191a18710f32199e06e3062c0d1d122d18b3), (0,
            0x1087107f0cec07dd14231472005f07d012600ebe0ba815e8194414f70a13143c), (0,
            0x16660162076a03d409ab1a0e0b6501e515f502b808e5130615a3198a0fa10b0f), (1,
            0x6300e79019a0c5400520c2f08350e7b), (2, 0x135319ed153d1a0f), (3, 0x122f04d8), (4,
            614)], (4901, 6134, 2194, 318))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1395 1241 1037 6572),
          Sum.inl ([(0, 0x188301ca0f2d0b93160d0d5814b8101a010904010fbf118202a4091e131d0189), (0,
            0x18440576172b1a760a0111f612650d73104f17f30ac211b00718067d11121664), (0,
            0x2c4069317600381100611e611c2091f0cc61a50055407d612fc0412045806ea), (0,
            0x6fa12bb0d49184717090afd0b2817a713e112240e4708fe0f6f18250e580921), (0,
            0xf611011187e02230a1a0bf815db028313ff18890665104b02680988155608b0), (0,
            0x8b7156c08870b7605ea0e670a0c15e40f54173c19d118e9036916770e410220), (0,
            0x32400be0fba0d310b7714b503360b90102011fa0add009a10630b8a0d460670), (0,
            0x59019bb0335156903c206610d441a1401ee00e907aa010206d1171c05c80584), (0,
            0x176917350bf7089c078518c310c40191192617450bbc0ab41066002f09a006a1), (0,
            0x15100bce07ff039e0b2b0229166a17650afe0af8148e1116073f0bca081111d6), (0,
            0xa1819e602d01a970bc00bae152f132f10ac0e4b082a04c201d50486192c0e24), (1,
            0x873114104ec1476119913f80c250231), (2, 0xfb715af133a054f), (3, 0x1cf1a92), (4, 5660)],
            (4472, 6004, 1557, 1792))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6827 2731 392586525373068316813723200 193 193 1 21 27 173
            ((6765, 1450, 1926, 4361)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 5939 3480 584 6480),
          Sum.inl ([(0, 0xd5d0b20082206b00d82155d108014b819eb1aa103d91aa91732169c10f714dd), (0,
            0x45a16bc062411a601ad12e00cb103bb13cc098a0eee01b0104b0ac710340386), (0,
            0x127401760786065316c40d0a08d408961a2f0f200826014e01241a9817ed054d), (0,
            0xa790740056e18c40efa188116a019c80bd71871175e0f64165418f519ce0e82), (0,
            0x10d704fd18220e0d12ce0de31a521611175110ce167101f60ed1094a03441955), (0,
            0x523075f1158158f0b7718e9104c03e7132205ef0b08016917e50670117509ec), (0,
            0xb9112400f5c152b175f0d3d15a209ad14150e380cc608e803cc172012f707a3), (0,
            0x829199e0c02114412411865187d033b09f60b830a240ea607c919e7146e10a3), (0,
            0x71403760707152d197214a20b5001d705c811ed00e4018a113d06fd0681017f), (0,
            0x3b70a7e14980baa182815480f0d0905106419280a1415d612a50c9608aa145e), (0,
            0xe39110f02621550134e0c5b19430cf0059f0640128c04ef16bb113708ff0e3c), (1,
            0x12ef14010633173a140706c7088a1199), (2, 0x7d40e0214741167), (3, 0x93700c9), (4, 110)],
            (1436, 4617, 6628, 2097))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
