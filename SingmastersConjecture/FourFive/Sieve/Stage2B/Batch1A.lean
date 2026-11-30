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
# Mordell–Weil Sieve Stage 2B Batch1A (Pillar 6)

Proves `sieve45_stage2b_batch_1_a`: deep prime congruence certificates for `Batch1A` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch1A`). -/
theorem sieve45_stage2b_batch_1_a (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(89, 22, 60, 82), (97, 60, 58, 85), (107, 106, 49, 61)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · have hres : (89 : ℤ) ∣ (u 0 + (22 : ℤ) * u 1 + (60 : ℤ) * u 2 + (82 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 10301 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 10301) ≠ 0 := by decide
      have h2 : (2 : ZMod 10301) ≠ 0 := by decide
      have : Fact (Nat.Prime 10301) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 10301) ≠ 0) := ⟨h5⟩
      rcases hArith 10301 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 10301 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 10301 392586525373068316813723200 89 1 22 60 82 0 ((674, 283, 2430,
          7481))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (89 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((22 : ℕ) : ℤ) * u 1 + ((60 : ℕ) : ℤ) * u 2 +
          ((82 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10299 5)
            ([Sum.inr (false, s45Deg2 4129 3961 1943 3170),
          Sum.inl ([(0, 0x10bd0b861d99118b099f11f1101406f717d425642217282b1a60015410580b31), (0,
            0x1989164b101208d80bec0d2c03320a2a0bc306c205de242c08491ead17361e27), (0,
            0x17c1030611e5257e15cd056120e6163602ad1b9d1a811b47038e246d0c1208ae), (0,
            0x1b3914f10b9319e42455098f029f04b30700118c255b13530cf210ce054902d7), (0,
            0x261320c81cc419330fdd19ed0f680b6416510bf122ef10652819262d0af2004b), (2,
            0x1101062709e3282a), (3, 0x1fbf089e), (4, 2205)], (1536, 7820, 5248,
            9487))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10299 10296)
            ([Sum.inr (false, s45Deg2 1536 7820 5053 814),
          Sum.inl ([(0, 0x608242523bc007025b811841d900ef2243e0658012f150d0d8f1fd006902567), (0,
            0x247a1c680187062c06360d1b11fd21b920620b5e03ce212421030a031c2d1d05), (0,
            0x79b23f01afd09b424611f000af70038013d11231e0f09960519001e25da02f2), (0,
            0x1ee71b4e012502350ffd26ee028e140a003223c21739081016320c1c181a03e4), (0,
            0x1f96104302980ff10354145004d90e0a204d0196045d0c3b111c174202f405ff), (2,
            0x10d61d740d72100f), (3, 0x1a9b0310), (4, 4901)], (4129, 3961, 8358,
            7131))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10300 5)
            ([Sum.inr (false, s45Deg2 6048 316 3869 9903),
          Sum.inl ([(0, 0x1bb51a5f24e220861c382433165620df0ed603481f84100224280d720dbb030a), (0,
            0x6f71ee3044202cf16ad083405b7270b1c8c176d0d0b109e064307a406c30f64), (0,
            0x23cb23511d470420159e179d21492521186d05b6031a2599009012160cb422cc), (0,
            0x1461d671b6b267a24d70c2c002c0be2213e26330e69240b0b370aa70e3f0899), (0,
            0x13a81e3c14cf0e911bdb13af1d361fe611571d4c137c1cca249c1f7004e70068), (2,
            0x9bb13a023130b23), (3, 0x1c926b1), (4, 8928)], (217, 4671, 6717,
            6801))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10300 10296)
            ([Sum.inr (false, s45Deg2 217 4671 3584 3500),
          Sum.inl ([(0, 0x274d0375018f000812da02ae0fc30e6818f026bb1adf021808aa0bb908e70d40), (0,
            0x7941f800b0917b421de0f79234d0029123f25ee0fd5052022480ab5208f0e28), (0,
            0x25710a63088b090b10d908c214790b6512fa216a14ea0fc40c7a164100071730), (0,
            0x1bcb0f58117b0eb80c9b279209cf0bb92147131709fe1f19206c24130079174c), (0,
            0x27b40f38020105f0165a049a03bd228709bf042b1859036b234305b11fd5097a), (2,
            0x121227f40b5d0c45), (3, 0x1c921d28), (4, 1019)], (6048, 316, 6432,
            398))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 2142 2559 5199 4319),
          Sum.inl ([(0, 0x8f11eef0ff5158a19b8062615251e5206d027be08c426dc066823c300fb25bd), (0,
            0x56401a118cd03fc04901aad257508b116fc06a01a8600470a751cc01d3f0653), (0,
            0x3360131164825ca115425321847062306420fac173f24ed0a6b17ad203c0c2e), (0,
            0x1b7e24d412781b0c17e9256805b91cb516c009b206e4167814f222cc21ea2638), (0,
            0x1954089604c7220216ee093925a21a261c5c11fa0c2a0f6a099c18390a8820ba), (2,
            0x16ce1450010d1e6f), (3, 0x194b00c8), (4, 8180)], (2990, 4824, 8039,
            8102))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 10296)
            ([Sum.inr (false, s45Deg2 2990 4824 2262 2199),
          Sum.inl ([(0, 0x1d6017a6245a20cb105c229825b2058211d407d11e99018d114b094608c71158), (0,
            0x1f6726180eca0a701d470191236b123c0e8e1031031b0c68258227a2240e09ed), (0,
            0x1e5b23ff082715a3155c27a7264d0e261bf521201003061a26b00eb114f806d6), (0,
            0x341006c19c616900f461fbd1693021e2783177809300da70a09268c079926fb), (0,
            0x261815b810f90ac80479042608c522671dd2046b12b5132f103417bd0e3b23b7), (2,
            0xb7422fe19cd12f5), (3, 0x1e78249d), (4, 6186)], (2142, 2559, 5102,
            5982))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 3838 8983 638 7805),
          Sum.inl ([(0, 0xe0c0a1c21560e3b002f09d206aa1eb702c41223076f055902da15c5201608c2), (0,
            0x27fe11521af5188424321c8506e1270605a10f350c93011414670f051e680112), (0,
            0x1ed40f5824f124f4223611dd11e3176a005211b90dfc14500a27123020d40313), (0,
            0x1fdf0f151f75077f16a1262819d81c8513a103f10f6001ed18920338214f1f70), (0,
            0x1fa8043721e908cb110102cd24370b810514099516a7017f0d3e0b12110f0553), (2,
            0x9d20da91dcb0b49), (3, 0xc6b09dc), (4, 1779)], (7960, 9471, 1932,
            3638))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 10296)
            ([Sum.inr (false, s45Deg2 7960 9471 8369 6663),
          Sum.inl ([(0, 0x246b1109128d041023c8195e07460faa0fc40d2b01d0251b07fe26b420381835), (0,
            0xfe0106b27770e9d2098101c1cd915d31b95120a054927d018011f88138b05df), (0,
            0xab110e0262522d60dc01d9a002707af08d019fb24c3209f19f8088e00c90238), (0,
            0xfff119c0ff111de1f631ea30ee21bdc23f41458147f1d7c087b1fcc0e411066), (0,
            0x1c219a027341d36198d019d21c1088605be096a09331b1a26ed2038214e1a16), (2,
            0xe3a15541aee19d2), (3, 0x123401c1), (4, 5648)], (3838, 8983, 9663,
            2496))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 10296)
            ([Sum.inr (false, s45Deg2 10102 6325 363 8021),
          Sum.inl ([(0, 0x1e8d00db09ca01e6154127762428034e26bb10a5229709be08c01dc016c500aa), (0,
            0x1baa048e1d8e0d1026e01b001b531d46260c192c118501cb0a880af520c01ff9), (0,
            0x12a31389043a0bd41aa50dcf0eec1542194d25f12417016503e0120603610ea0), (0,
            0xf2206c020f815a1058e204308810ae917f7268209df17581a371b6f00c80a69), (0,
            0x95400e31133219407fe05de04580aad07d702a508712749252b061509082431), (2,
            0x22ef1ea4171f1138), (3, 0x22e25ce), (4, 4843)], (1477, 5051, 4406,
            3461))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 1477 5051 5895 6840),
          Sum.inl ([(0, 0x12be274e1b670a161f901d4b1b1c0aab09b902b02409146f28372209146b23e2), (0,
            0x6a222450afd02382167191e139c05b21794187b0be51a080af1107e125d18bf), (0,
            0x1ff0195313f60c10043806dc00fb005f03f11e702309178023f80ffd1d290cf8), (0,
            0x8b201a90c030d7f21d025150824154e19310a94010f2101245b15971d480507), (0,
            0x717201516a41906207423a824471bf0123420031d8104b304f71b3a15f419de), (2,
            0x3761284267f2316), (3, 0x1c9d0605), (4, 1504)], (10102, 6325, 9938,
            2280))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1249 2984 3361 5551),
          Sum.inl ([(0, 0x282223570847182a11ef2117122e07ff05e7195a1c1b031327381d9921682342), (0,
            0xc6d030717fd11251c8906b10ebc05cc1bab1875138614990a06270314f31c3b), (0,
            0x2643243908491d7822681b6d131b24e61606156a00b204c311d1239a04d71c51), (0,
            0x1cf10caa234221c6046823981ca00a841e10123d26b916130aa00ef71ea40a52), (0,
            0x1b171542057207df163d04c5218b05c0192f05b310ee0c520d8125451bfb15ec), (2,
            0x183b1c460c2202e5), (3, 0x281a1b98), (4, 6248)], (6628, 9163, 7630,
            3541))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10301 8241 392586525373068316813723200 89 89 1 22 60 82 ((674,
            283, 2430, 7481)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 1880 3651 10035 8573),
          Sum.inl ([(0, 0x25d807be1b09019a240f1c3a19d61367222c138622881ef5041f065523720973), (0,
            0xbc708421a3e18060019193616831e9013520d9e0ac402ec24d11dc717ef14f0), (0,
            0x514173f11c60fef091113a10fdf1ce50bc0148c0e470e1d04cb173c0fcb16ab), (0,
            0x13f8022807d81cbb07c800be10b11cd1147511e30d331e0b00bb0b86051e0284), (0,
            0x54701851298217e13ad25e126a7229a18440f881e9814b622ca0eba15fb0e15), (2,
            0x54c0fc70d8d0f3c), (3, 0x14d1e9d), (4, 9033)], (8823, 2353, 7648,
            5353))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (97 : ℤ) ∣ (u 0 + (60 : ℤ) * u 1 + (58 : ℤ) * u 2 + (85 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 6101 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 6101) ≠ 0 := by decide
      have h2 : (2 : ZMod 6101) ≠ 0 := by decide
      have : Fact (Nat.Prime 6101) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 6101) ≠ 0) := ⟨h5⟩
      rcases hArith 6101 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 6101 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 6101 392586525373068316813723200 97 1 60 58 85 0 ((1004, 4316, 2611,
          2566))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (97 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((60 : ℕ) : ℤ) * u 1 + ((58 : ℕ) : ℤ) * u 2 +
          ((85 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6099 5)
            ([Sum.inr (false, s45Deg2 5208 1344 4687 2236),
          Sum.inl ([(0, 0xfed00621489177407e3141b0a290fda0536003907e60f7e102b0b9b16b01617), (0,
            0x2e094c10e3117406b0175d134c05ee02e30431022202cb1683144e164a1510), (0,
            0x12bd10e30efc0eb9055516280127060616f103df07830fda09d404fd0d4008b8), (0,
            0xddd03990cd10bb706cf136f0bd206b414a108b510fd10e714b81224044814be), (0,
            0x5cc0e3703f10517089b06951281136d0b81146a028006590a1014c40f190c2c), (1,
            0x6d801b112000c5511d5141b12560617), (2, 0x16a503990c520138), (3, 0x8650948), (4,
            1201)], (525, 4652, 5332, 5854))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6099 6096)
            ([Sum.inr (false, s45Deg2 525 4652 769 247),
          Sum.inl ([(0, 0x128c12aa0530061105cf06fb12860654044d15b4141112f004df1580145f120e), (0,
            0x1209fc042507d301dd0a5d0d430209069c0b82088202970a5d113812050b60), (0,
            0x11f17b402f9031501f0085d07ec03e015a614970e0e09bd116a0499065410c3), (0,
            0x630860123a05ce0d2e12070e35117f04f216d30a6d02dd10fb0158146a1467), (0,
            0x82211740364010b030617330228176d12300e430b1611ae0d7b08cf12a316b8), (1,
            0x9af02f902ea018c0e640fe10d830a4f), (2, 0x90402bd0fb401f4), (3, 0x9ba0f91), (4, 4432)],
            (5208, 1344, 1414, 3865))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6100 5)
            ([Sum.inr (false, s45Deg2 5998 1221 1536 3236),
          Sum.inl ([(0, 0x50b002d17140ae703fe121c138b16f10cf207ff11300003007a125a01a4145b), (0,
            0x3c1138f05c50eab06b8043b0a2003a2173e12e51309045f10750b6602a1145e), (0,
            0xa61050d174e0e030b5a004814c2117103fd0c4105e601050ae317b6038b16a9), (0,
            0xbb80e9401e60a0013960be70f2913150edf0a5d130507f411e20d75135c0361), (0,
            0xff30c910b6213670266001b06240a9c01b806cd080406e10ce510af15f8176f), (1,
            0xbc502280baa0f27150a0c9a12880673), (2, 0x68509540cf207b2), (3, 0xac3050e), (4, 5526)],
            (3965, 3231, 3380, 4765))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6100 6096)
            ([Sum.inr (false, s45Deg2 3965 3231 2721 1336),
          Sum.inl ([(0, 0x2750bd20f8308e006f0153b032509a70d0904d512d803160daf03c6070f0271), (0,
            0x4d616ed0390172409a717a4124c0f5c17920c0713b30b1e04d11447140f1024), (0,
            0xd2f00330d6c1045024e14f6043e0971027306f90751163e08ef10a30449047e), (0,
            0x12200b16066c0d81167603220d37122611d7172d05390ad70471034a05ee0169), (0,
            0xb0004590c7912880b7101210b500aee031e087b179e1604162501440bc7005d), (1,
            0x9bb0ca1100202b60103065d14c101bf), (2, 0x10f8001513a10563), (3, 0x7f60974), (4,
            2503)], (5998, 1221, 4565, 2865))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 2370 1906 217 1547),
          Sum.inl ([(0, 0x10aa0e0d119701270e1b1060121a02d410cb15a3034717ab071c0a04068c0e28), (0,
            0x14ca121b0a9b08e212d915730cbe08400769057801af00330ae1159a15791441), (0,
            0x151b09ce03ee0aec0b8d0ef80a2910ea137407b714c41718034800070b67038d), (0,
            0x35e0ed8158c0aaf093207cb02610a9a133c100f153107660c0e083f0ca31385), (0,
            0x110e01420f8f112c061506cf0c4d048f07f017451445156514b413e30f280f5b), (1,
            0x122000c06f10afd02d7028312a50d74), (2, 0xb820e790d441362), (3, 0x52714b6), (4, 978)],
            (2420, 3340, 5360, 2567))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 6096)
            ([Sum.inr (false, s45Deg2 2420 3340 741 3534),
          Sum.inl ([(0, 0x5a407a015000ae50fc5117c0bc20e5b022807e90cb51467068f0d7c06d10efa), (0,
            0x11f4118700ba13c5095113930514168811c808400c13123c03790d570d9c0fcd), (0,
            0xc6f0bb40f2c12dc01d700f705e615e30b1b1268055d06ac027e128c0f05006d), (0,
            0xaa313c20d7c12380f0e146517a501d3122c03eb074f11570859118411b60b35), (0,
            0x8bb0ae1121b0d5d05b80b7a01fd0da9136901f608410c5b1486171112e90c96), (1,
            0x114c014a0f440e3908190369062b1226), (2, 0x13500980c601448), (3, 0x5b1689), (4, 4989)],
            (2370, 1906, 5884, 4554))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 4883 3119 3962 2356),
          Sum.inl ([(0, 0x55b02460c5003fb0695063d0ee107f516c711ed12f9081401dd1087068c0754), (0,
            0xb1303f708d8003e15ce0f92071e0916174c048802e70c5d15c3103101b70a02), (0,
            0x1450e81156c15360f861240097b081e00c60d9c0a25063d10b10566154807b7), (0,
            0x6f513c515910b48013c07b00c4c05c40bd5007214180161147911a113d8085f), (0,
            0xe670d4d144a172f1711179c04ce11bd0f5d15c20b200c5702c504570c5e131f), (1,
            0x10e90d6e170a059c05b50593083f006a), (2, 0x2560ea00c3815d5), (3, 0x44b1785), (4,
            3598)], (201, 3788, 1485, 3915))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 6096)
            ([Sum.inr (false, s45Deg2 201 3788 4616 2186),
          Sum.inl ([(0, 0xc8e04ed129e04ca005b05e20e290e4b099507f900ee00fd044c127706f109b7), (0,
            0x2841137109d015a09a81656088d0945052413bb009608dd0b9b14a104b00a89), (0,
            0xa48054a07180eae07d20a4b0aa609d000450110053f0c7f167b0bef02ba0201), (0,
            0x164405f5051316800eb8026404040fad03f9134d0f8208f40eaa0d49146e0e04), (0,
            0xa9f17670c540c1e10530abd04b8042e141614180b7315ba10970c23105c0f5c), (1,
            0xc41151c063f0d1e11150eba052504bb), (2, 0xd5b033b0fd80ce9), (3, 0x3fe02b0), (4, 2617)],
            (4883, 3119, 2139, 3745))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 6096)
            ([Sum.inr (false, s45Deg2 5498 469 4610 4876),
          Sum.inl ([(0, 0x1a7162015ba09dc135a147b03da02b70f0b0f36101a018a0bf81138055100fa), (0,
            0x64c04870f0316cd11a205ad1768035c04ac01f0054d0ac11522008a118c14bd), (0,
            0x157c15f0153f032006e4006509560d150aca12c102140f2007cf0e45095d136c), (0,
            0xb880fca0dfd0db003ac142e09da0a881190160a174800900478105115b70694), (0,
            0xfbc0c7d0a99127504ad009710bb05c00b7d0c7a03750bbd128d085408aa0098), (1,
            0xb1e0cb211f803c015ef02c60e4007af), (2, 0x89a0a05086b094c), (3, 0x15d90be5), (4,
            5614)], (2839, 5985, 5484, 285))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 2839 5985 617 5816),
          Sum.inl ([(0, 0x67a0641033d057e01c602b50c9b04ba0803158d07cc0add15741434099d11d1), (0,
            0xcc702100c6f0e5e08740e4b0429141102970f6402bb00610d540ae308e90ce5), (0,
            0x66d07fe0ae00d10028302c411170866042e0e500d1a0efe040f156401281203), (0,
            0xc1917700dbf1177034403e90e5201000952173001380dc80e48142d1627151b), (0,
            0xfd0bc71519004103c9100803a5087f108503750571105606a6162303dd140a), (1,
            0x157b12af091f01770e3514ea0203143a), (2, 0x4430b7d0c3102fe), (3, 0x15be04f9), (4,
            4282)], (5498, 469, 1491, 1225))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 5163 734 1842 1199),
          Sum.inl ([(0, 0x13c202830c7c0ef6101f03550d9b04790f280f1f0d250dd913b10e8a0b0e0917), (0,
            0x146e0c0209d100880009020417030718134d07710e6c116a08e80b5f15c2037a), (1,
            0x1de088004ce0d56006a08320d6f0943), (3, 0x5921591), (4, 1742)], (633, 903, 2688, 1893)),
          Sum.inr (false, s45Deg1 2223 3785),
          Sum.inr (false, s45Deg2 386 5115 4267 5344),
          Sum.inl ([(0, 0x14fc05a4003b112a0eb011df11b009a8047b06d30116077115ef1423169c1152), (0,
            0x146e098e042a12660e220a7e087a156617970e9216dc0399082a017e144311cf), (0,
            0x3b40d9f0c6a05ac0c890bd715dd13be0e19088c0e1701f1141a11f002a3174b), (3, 0x12d502c1)],
            (2015, 4129, 3911, 4148))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6101 4881 392586525373068316813723200 97 97 1 60 58 85 ((1004,
            4316, 2611, 2566)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 2359 4380 4795 4227),
          Sum.inl ([(0, 0x12ab147c050805fa02df0c780cb60400162a0e8200c90f0f06300c200308015d), (0,
            0x1a90763027f12320280147704610eca05ba0ce8148416e11715030d160109c9), (0,
            0x96a06520d5807f604d60a3d0cce0d4d075209a0108707a00e1d13790e06023a), (0,
            0x148910ae08f60fe400fb0c2114790d9212610d9b16890f3703bd001c103c0812), (0,
            0x19a066006d0010d0a3108330256127a02af174d0ee612851703124a0de300fa), (1,
            0xb7005ab058601c60e551180016b1020), (2, 0x11db0f2f069d0cb3), (3, 0xf1f0055), (4,
            3793)], (1012, 1290, 4921, 4302))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (107 : ℤ) ∣ (u 0 + (106 : ℤ) * u 1 + (49 : ℤ) * u 2 + (61 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 10037 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 10037) ≠ 0 := by decide
      have h2 : (2 : ZMod 10037) ≠ 0 := by decide
      have : Fact (Nat.Prime 10037) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 10037) ≠ 0) := ⟨h5⟩
      rcases hArith 10037 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 10037 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 10037 392586525373068316813723200 107 1 106 49 61 0 ((196, 9801,
          175, 9837))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (107 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((106 : ℕ) : ℤ) * u 1 +
          ((49 : ℕ) : ℤ) * u 2 + ((61 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10035 5)
            ([Sum.inr (false, s45Deg2 8616 4996 1794 179),
          Sum.inl ([(0, 0xd7321911f3f0e3725761beb16a926210868188e17df26a11cf6203e16bf1790), (0,
            0xeb4127307ad10e80554166d077200880cbf168a07f11e1414680aa01c01014d), (0,
            0xd7c157d0fbf12960d211423021e183c0cf507581c860d5100f81181163c0f83), (0,
            0x1031d3603d519420ad320b016b2251a21a52034191b211b15441c8c1a0a15e5), (0,
            0xdc2258f232e12cc0cf62433195f23360b2c189c26371ab3081000e31d781246), (0,
            0x14711bc11040096043303af12e80524176b21e5136b14f70854115022040ce6), (1,
            0x1d160c871530269b091c150c08ad10e0), (4, 7233)], (8377, 3345, 2157,
            724))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10035 10032)
            ([Sum.inr (false, s45Deg2 8377 3345 7880 9313),
          Sum.inl ([(0, 0xbd61a85241d254c181a1ead16bc1555263b006e02f71a632029198920f70fb8), (0,
            0x1ba40a3a127d03de09fe2120176208640f1106420e941d400255024e088507e4), (0,
            0x98f1be51a830c3a26a0124f1da8017e0e38023c1227243c0459110e271b1fd2), (0,
            0x10360c0620270ada1fbb0b64158e16b81a910e9626231bdc211e26400a950d86), (0,
            0x1c8022d70098043720230a3620b91d6b0e4822af0a7301d926a2197c0bab2118), (0,
            0x1ef0f492323006a03a303de0fae20211f611b5a0824155514cc22d625ee1e84), (1,
            0xea814891bc417101e0722071e771430), (4, 7222)], (8616, 4996, 8243,
            9858))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10036 5)
            ([Sum.inr (false, s45Deg2 5264 6391 8980 738),
          Sum.inl ([(0, 0x3fd1f330c1207a0088a152613ee156b1d3606c21daf1c6105821c5e166800e7), (0,
            0x222812af011a0281106f0f9b07740cf21bee1d0806f91d5b139a041503922211), (0,
            0x77413140d0815c10c42263d184008ed0297172513ae0425178f00d010f60e33), (0,
            0x22db181611d80d56226719280ded1e8f13c018c402f6272c0b501d76219d259d), (0,
            0x1661ca511011e9907a50f1110fd0085067109ea0d9901b213100adc003408ef), (0,
            0x1a9017f616851a360cf9176925ac13170d4708ca2003227e00541788077a0618), (1,
            0x1c700a2b1beb0ffe256c25d110631a8e), (4, 188)], (4890, 9354, 8280,
            6356))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 10036 10032)
            ([Sum.inr (false, s45Deg2 4890 9354 1757 3681),
          Sum.inl ([(0, 0x50e014602a4173720a322d10abd1972052e080b212a0545058212ca25501194), (0,
            0x1d7900561b960aef20e0177419d101be0fc921d90d29079c155c0c360a1b12c5), (0,
            0xb1b0da413e215000fb90f1615c705250eca1ad5145e13a6263d135312720cb4), (0,
            0xb3f1bce0815098e0b5908d6087919430ac00d8c243823320dd819c1041c22a7), (0,
            0x22ea2187166403f7151b10340e4a26361b020ce10da0200723a60c9c210c17e7), (0,
            0x1c84183a115519c6142b047e1e9e1f2d24451ee20ec500d92060159d17430444), (1,
            0x18c9115c04841f2716d11a5a259812c0), (4, 427)], (5264, 6391, 1057,
            9299))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 8754 9469 7957 4231),
          Sum.inl ([(0, 0x1d910e0413620c3101842717258519561feb114e12b10f980170247518630400), (0,
            0xd3e174820f71805174110dd0c7116310f7e03651fc71d31131e0c260cce05f0), (0,
            0x207f0af010fb089a0d2e24dd19bf18b7083f20130a0c1727008e0fbc04170f5a), (0,
            0x17440bf8007f060702680de412ca03f019ba1f150b140ebd0001079506120c61), (0,
            0x839009d1420107422331f9004481a3f13f515ae11a20eab172c02710cca2021), (0,
            0x18e40d0811af2519080f0a94015214f40d72059404cc19f704ef1af3062817e5), (1,
            0x1370000f20282049223a25fd21cd260f), (4, 9233)], (349, 2370, 9020,
            7312))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 10032)
            ([Sum.inr (false, s45Deg2 349 2370 1017 2725),
          Sum.inl ([(0, 0xf141c4c1a610170123b20d21a4c25811368132312ff045c0ed60d5e0fa205ea), (0,
            0x1b2315c023f201d3081b174d0da400e502c1141a0b8820aa05ef06ea19921c9a), (0,
            0x255248f155910292359267805b919e61c830dde0c970a7f0d050f7e13462236), (0,
            0xc0e075d04801f6400360dc2143e0aeb11f91e4d164610e001dd11f410cd1fd0), (0,
            0x154b1f0f04be21da03e40c4e1ee3181509a60b26053721df26a323a0129516b7), (0,
            0x26f61ffe23630fe70cfb135208c4051c08b3167f02bf0ef01c781e9f167404fe), (1,
            0x240003a124a10967228815e408c903ca), (4, 8319)], (8754, 9469, 2080,
            5806))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 4081 9203 1469 660),
          Sum.inl ([(0, 0x1b7a1d8d1984047e17db1fbc010e0bd004040cb11af0247b1d7f0d9607dd0a08), (0,
            0x1ae90ed510d60ec00d9e1e43061d159e05621ac116e5117002791f0d0ebf1322), (0,
            0x126f1e411f4225db025004271003017e04450b0a214f007e01ce21931c031fc3), (0,
            0xc7d10d5018e1ea506c0035d07c301790bc91f06203e03c209b01f1301c40177), (0,
            0x1f5d15b91760033a20102125172a14ba1aca06eb1d5b23c115ad12491b9d1da2), (0,
            0x120318920e841c110db422b511e403900d3c19a219da11a702d7121a00b70602), (1,
            0x1525015f24d60afc0d571bf6103c2602), (4, 728)], (9512, 7964, 3923,
            6064))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 10032)
            ([Sum.inr (false, s45Deg2 9512 7964 6114 3973),
          Sum.inl ([(0, 0x17d50f3021160b151c3902b40396146d24861e4a0bdb15300f362707114f1b1e), (0,
            0x19d9220a24ef16ea02aa12e7210423120ce10d0a1fff26d80c1021b621080549), (0,
            0x4910dac1ac21cc623e725d61eca053026ea0f410ebd256004b521df126905d4), (0,
            0x195619e016ab1f0113e810e81f85138022850ba725f32045154014b31f6d14e3), (0,
            0x63c166401910ba50a7c1c16017622af15c81e8703b623ed1c341234135f0326), (0,
            0xf080c39012813ac0b7b162515e11c7c039508610c761655041107c71646156b), (1,
            0x64f1a8c1b091fdb26bd0c1d18220259), (4, 6492)], (4081, 9203, 8568,
            9377))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 10032)
            ([Sum.inr (false, s45Deg2 3752 992 144 265),
          Sum.inl ([(0, 0x13651cd621db1dad1eab246d1f18222426f513a71ce90582255f0e6c24c6058f), (0,
            0x727145525d015f61b7f255d161d17d11438245825520d94056c044c0d36240c), (0,
            0x26aa1cd817b701511ee91eaf00080656049812e51e0809d92702084523090ba1), (0,
            0x690232c00531d0f1ade0f57065f075c08bf12d124d40bfc04ce25f7087f0d9d), (0,
            0x6db00c51ed621f900f41f1219ab186608bb244d0fc91b52164c027a1dcc221a), (0,
            0x93926a90bbb1b4a0c601b0b06e1027e14921210001209990b9403d717490fa6), (1,
            0x3b0ee00142262f178f1e28149a0056), (4, 7345)], (6967, 3972, 2861,
            8632))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 6967 3972 7176 1405),
          Sum.inl ([(0, 0x17dd0f490a6a011d1eb407f621b5139c0a4001441e0920dd0ef725fe21300dec), (0,
            0x1bd61ef125fe2464269f131b00f8135b26e8038b162e1e9501bb19c1077814b2), (0,
            0x1f9816f51adf04a3148a23021a1723cd196208ad26081e090f7425ee0ed30ad6), (0,
            0xd9f225b10a01f491772248e1aed008f06830c1e24201274033819a7146d1575), (0,
            0x1350218701b61abc19f6128f258a19160120216114b214e721820592230d223a), (0,
            0x1fc70efa058201c21deb227215ec10210fab20850e20253114d7008a1100021f), (1,
            0x264132e1c402105120b1995071f1783), (4, 5108)], (3752, 992, 9893,
            9772))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 4938 528 5254 427),
          Sum.inl ([(0, 0x59324a1079903b0030104a9211f01fc227b06ce232911d7068920c813f215b6), (0,
            0x22520f1b271c12fb1d8c0b4a16a526bf237a0d161600149e24020ee3126b04fd), (0,
            0x1bba198314ed242415ef173a14060a661ced1cb607c815e30c75170219581037), (0,
            0x166f20a419d718d113ad1dd807100eb8270f0fd018aa010e00ec05f412d10d63), (0,
            0x4f6093d06cd23631f2c00180ee912f5132d03061afa1ec4024d22080dc21b44), (0,
            0x16d2467092425381b930a1317361ff400ad1076250f072d08f01b940cfa180f), (1,
            0x86326ef04d201da22d8030a211e006a), (4, 8857)], (3724, 5734, 9462,
            1501))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 10037 4015 392586525373068316813723200 107 107 1 106 49 61
            ((196, 9801, 175, 9837)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 139 2820 4689 3729),
          Sum.inl ([(0, 0x24af217425af01b60c8207c7007f099b014401b51d9c0d0e1f2c12cf093c263f), (0,
            0x6380ede013411350fd3243804e70886217a0b6222ee10b21bce17d119dd146a), (0,
            0x1b7900550a7016980d960fae183a17ab0f4b1a44213d25dc20a815be1c342050), (0,
            0x2c10b723a006440e69186708990daf2229140f151217e40f0f013b0d8e1cdd), (0,
            0x1cbb0426206212590ca91653033410250c4217a20dab23421ced13e3239e181a), (0,
            0x167a0923167614571d1513d015f9227208630dcd03371e2203f7160026961f8a), (1,
            0x1caf079800ef24c002b20014054f2368), (4, 5634)], (5525, 4295, 3946,
            1298))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
