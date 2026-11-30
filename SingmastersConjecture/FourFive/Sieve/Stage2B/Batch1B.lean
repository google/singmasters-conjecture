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
# Mordell–Weil Sieve Stage 2B Batch1B (Pillar 6)

Proves `sieve45_stage2b_batch_1_b`: deep prime congruence certificates for `Batch1B` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch1B`). -/
theorem sieve45_stage2b_batch_1_b (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(109, 48, 11, 102), (113, 54, 25, 104)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (109 : ℤ) ∣ (u 0 + (48 : ℤ) * u 1 + (11 : ℤ) * u 2 + (102 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 4127 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4127) ≠ 0 := by decide
      have h2 : (2 : ZMod 4127) ≠ 0 := by decide
      have : Fact (Nat.Prime 4127) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4127) ≠ 0) := ⟨h5⟩
      rcases hArith 4127 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4127 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 4127 392586525373068316813723200 109 1 48 11 102 0 ((804, 430, 3105,
          438))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (109 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((48 : ℕ) : ℤ) * u 1 + ((11 : ℕ) : ℤ) * u 2 +
          ((102 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4125 5)
            ([Sum.inr (false, s45Deg2 2796 1402 437 1887),
          Sum.inl ([(0, 0x68b0db00730053c08870d570c7a05c600b60ec1081e093405c10ea303fb0c0b), (0,
            0x2300f508f60fdc04d301000e920c0909ed0fb003ba09d60555078a017609e8), (0,
            0x4b50ff108ca030804bf0cfe0f3407c80f490d210fe802aa050a073d0bcd05fc), (0,
            0xf5a083d06d6061a0055097d03a7080707d00ed60f4b0eef0732095302950f9e), (0,
            0x101806880f6704bc02e307aa0ca10dcd03160e4c0c4705b00c350c10071307c9), (0,
            0xdcf0d5f049b05070eac04680c750739088f0b2a10080f4100bc03470c2706c5), (1,
            0x3f5029a0bf9019906190f8104810be8), (3, 0xa001b9), (4, 28)], (1529, 2925, 2564,
            3614))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4125 4122)
            ([Sum.inr (false, s45Deg2 1529 2925 1563 513),
          Sum.inl ([(0, 0x85f045d083b0cea0317051500c1029d098d0f720dc70ebf0405048e03290910), (0,
            0x4890aa50b0a0658094c00490ffd083708ec02d1049f068d0a7e0e6508430606), (0,
            0xa0f0d10018a005f006f0df6006907940b9c0baf042308ee08d40df4063408c0), (0,
            0xd4103f700670d500b360e970f77061005360eaa083106950b9603580f9302b4), (0,
            0x12e09af0c8703f205e206b7039f0800083e0216011d0df9022a02e403b506c6), (0,
            0xd84021b06a607c30a070cfb023e052f068507620630046801b808cf02c41015), (1,
            0x14301620f91007403170b3a055e0dc9), (3, 0x80f0716), (4, 2239)], (2796, 1402, 3690,
            2240))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4126 5)
            ([Sum.inr (false, s45Deg2 1238 2784 1520 3157),
          Sum.inl ([(0, 0x327096a0bc80bb80b0f06460e9b01a10c130be706220487097201b809fa0d33), (0,
            0xde001e500a60aee086b0dfe0e46013306cf0f04085d0f150df70a8f04ba086f), (0,
            0xea80452101100c30c210f05029404bc0b32093a04e109ba05000d040cec05cd), (0,
            0xdbf0a3904dd07380e0b0ae50579073f0e8f07230f350a3f062905330a420d03), (0,
            0x9f306c40d9908d60dce0c8904eb0c3702f40d8c0ee0056a0efc0b180aec0a25), (0,
            0x588053b0afd043a04d60c7408ae09a709ea0be90c2409cc0df2045700d50800), (1,
            0x4c00bcd0e5c07720d4c0fad0b420767), (3, 0xf610b07), (4, 1722)], (3565, 1336, 1743,
            3142))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4126 4122)
            ([Sum.inr (false, s45Deg2 3565 1336 2384 985),
          Sum.inl ([(0, 0x501032c0639064f02ec05610ff9011a0d8207060c3709630ca503440c450709), (0,
            0x48c01c10e9200b90b26036702570a900fe808ea04cc0bd3060f07580e160eb4), (0,
            0x9bf056306f3073a07ca062c0f150fa10d0c07ae008f092c0cd70eb1058a0122), (0,
            0xe3e042e0b3c0c8a03ce03860b630b78046c00c90359050802b50aa3052406c2), (0,
            0x78f0190028b0c0b0a930442007703d2069d06050c3d020401dd0f62071c0bcb), (0,
            0xbe1032a0ada0bb501b40c6904b70c6b0ce8071c0b65099f0b7202eb06140960), (1,
            0x7d10432024d043905f6079f068f09df), (3, 0xa900bd0), (4, 933)], (1238, 2784, 2607,
            970))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 273 2101 2814 941),
          Sum.inl ([(0, 0xa4406ec0c6401bd01690c760bc20dff04d70726022b029d0ecc02500a7e08a6), (0,
            0xa8d0f940c6c027c0f1c076701f10663058c08e507690b430795048d0f39085f), (0,
            0xf1101cc08e3055b028900f1061a002d08460eee0dfc0ac7035d0ca7056e0dbc), (0,
            0x3d80a4c0bf5065305b800ac002505f10572011e09d8054d101c0dab0adb0306), (0,
            0x5e7013d0a74096f0f2407a103c3049c0b40054806500dcd00470ce5094c051b), (0,
            0x3330ac802c30ab00c840743060101b2044705340978009606b80ef505290568), (1,
            0x5380d1a00ca0a870392009c008008a9), (3, 0xaa50b92), (4, 349)], (422, 1763, 3748,
            2224))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 4122)
            ([Sum.inr (false, s45Deg2 422 1763 379 1903),
          Sum.inl ([(0, 0x4880d1402600c3404bc030f0d48089c0c63080a00b5095c066c0c8e0b69012e), (0,
            0x99604ca05160fe00f5001e108dd048b0f45085f030309ff07b80a700bcc0c1e), (0,
            0xdd3069f06e30929029f05960a52090f0d8109b60db70f8e0bb7003f0e360873), (0,
            0x33500df0a7608b500bc03ec0dce0ad6026e0a2c038f074b09510c5f0d01018a), (0,
            0xa9b00c505f90880030807bd0efb005b064c05650d490f0b07af04c607f704bc), (0,
            0x187022a05a10b0c0b7e0734013b0187097c0b6909f802760bc5010c08810b97), (1,
            0x160002e05f00c2d09260b930f140b1d), (3, 0x5110007), (4, 1884)], (273, 2101, 1313,
            3186))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 231 823 2590 3305),
          Sum.inl ([(0, 0x59004550af4064a0c8b06900e1f015d0b5b042901a600a40bc20d7f0a200c0e), (0,
            0x1f5000600750f10042102ce0f100ecb030108f305e0005e0dea0e1601570bf4), (0,
            0xbac0f670fb4012004ca0bcc05a0019f02120b060989071c03750245083a038f), (0,
            0x3680ed10b770d2006de04fa069c0f1700bb007b0dd5024e0dba08e500240d9d), (0,
            0xd6509640cea0f4403cd0ee502e306c0098005370c8a00e5031608530713100c), (0,
            0x70807c40294030408d7094e04140f500c10058f087703700e4f0c5d08370622), (1,
            0x3390c8b01ca0d86052f0edb01e30c74), (3, 0x7ae02a4), (4, 358)], (225, 2770, 2531,
            427))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 4122)
            ([Sum.inr (false, s45Deg2 225 2770 1596 3700),
          Sum.inl ([(0, 0x763094d03fd0c9f00200aaa03cf06d401dd0b950f4103e7020005f707ef1010), (0,
            0xcaf07f901a0089a044105530f530fde04ea025704c90fd9015b0e18075205ba), (0,
            0x5970fa201490e3e0ba6060c0ede071b0ce70132088c0ae1034d04510c240056), (0,
            0x3c50de30a240ed8033607c10aa70ad10a5c092b0e17071709fa07c60e6a0e25), (0,
            0x58409d80d500009075d0b590c6c022d031a0e2401440f9802120aec0dd40ac3), (0,
            0xdb200c00b9609b9064d0e1909f10cf000b20bf3029e0273060c07d60b8609f0), (1,
            0x6ac0e740a5e06db0f2e0b2606a50210), (3, 0x7d8062b), (4, 1452)], (231, 823, 1537,
            822))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 4122)
            ([Sum.inr (false, s45Deg2 2978 1867 3543 2449),
          Sum.inl ([(0, 0x7680b7e08110c9b0a9c0f6606140ed809fb07f20daf09cf0ecf06c404280808), (0,
            0xc20eae0b6b01530308093e00e30daf01c90e710db600ea0d7f08ca09bb0f8c), (0,
            0x1fa069b063c0b90001e0f2a0ead017c0b1a06b4014405790b4810080e8f05ad), (0,
            0x7cc0c300bc108f8070504bc015e0f9302e7084001d90b1e0a500f1f0e6d02a0), (0,
            0xc5b0c6f020e0fc706160d8c0e2705ff094a0b0e009b0dc70dd00bd0052f0411), (0,
            0x6bd04ac0c5108a903290da60f28017f0583063e07f704110c0f0c06024e0766), (1,
            0x9ee0cf404230e1706d50b8a009a05d4), (3, 0x5f801e2), (4, 1613)], (29, 1359, 3100,
            657))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 29 1359 1027 3470),
          Sum.inl ([(0, 0x8cc007403f20a0c0cb30e7c0b3d00f408d103c601b002f20eef0074086c06ef), (0,
            0x1fc0c93091b10070da60e2608a60e3909a80a13057602b70eea0dd702ff0f6e), (0,
            0xc6d058008a00fa80fb80a5800d803f9038b07590f36021f0e7608fb08910147), (0,
            0x3b8001b05d300900ed6054a01f4012e0ff1099605120e880cf70ecd02970677), (0,
            0x8fc10140325029b04770fca0a230e0c03d202090ece0d0e0596056109840fa7), (0,
            0x75e005905f8021d014008b40cfe090107e301cf02d30d610c37052708f40bdf), (1,
            0x4fd05dc097d07df0e9f0c280d960965), (3, 0x8d40f14), (4, 2220)], (2978, 1867, 584,
            1678))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 2346 1563 384 2792),
          Sum.inl ([(0, 0xb27058e02e7010d0ce107a801eb0b470231043b028b0d4f06620e98035a0920), (0,
            0x210f0f084309c308d105820daf055006700b1d05b40c310f06039507fa0528), (0,
            0x4e30e31006a0a8d0d480acd075802aa0c310ad801220b4c07900f4405e70bcb), (0,
            0xca02fd0da807d0009c08fc011804810333040f038406f807d1067d07f201ba), (0,
            0x67e090e08ff01c90d1d048b0108080e0b14032a0f980c5e049f00f80a600e65), (0,
            0x6e303870635046d065d0b680b78075808790f2d07e6029e07160f730b8a0561), (1,
            0xde2099109de0ac60c780c1f05430c7a), (3, 0xda80d7c), (4, 761)], (1722, 2747, 3160,
            905))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4127 1651 392586525373068316813723200 109 109 1 48 11 102
            ((804, 430, 3105, 438)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 2470 4101 2448 2179),
          Sum.inl ([(0, 0xc4b06440535050b0eb70295016f01d20d6f049f0d4f0e1a0ee8052b100b01f0), (0,
            0x30a0651009104650edb0de006ad0b080d200cdd087e0c6d058d042802210fe4), (0,
            0x299016a0eb4053d03c50475033b012203ed0f23020d05000afa069609d60ce0), (0,
            0x9ab00330fd00b7905e40833078702d30c8500d108b106c70dc10e2d07c3097f), (0,
            0xa6d02e407ab04b404e8016f0e7a0cb708430f620fea0b99035303b509730189), (0,
            0xf520b7f055f09600be50aea0e26072a045c095503bc0d3102870b5d0244030a), (1,
            0xe1c0604023b09580eb30b4c0b250d03), (3, 0xf50f3c), (4, 1942)], (852, 507, 3249,
            669))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (113 : ℤ) ∣ (u 0 + (54 : ℤ) * u 1 + (25 : ℤ) * u 2 + (104 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 4673 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4673) ≠ 0 := by decide
      have h2 : (2 : ZMod 4673) ≠ 0 := by decide
      have : Fact (Nat.Prime 4673) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4673) ≠ 0) := ⟨h5⟩
      rcases hArith 4673 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4673 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 4673 392586525373068316813723200 113 1 54 25 104 0 ((1900, 1266,
          1160, 3881))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (113 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((54 : ℕ) : ℤ) * u 1 + ((25 : ℕ) : ℤ) * u 2 +
          ((104 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4671 5)
            ([Sum.inr (false, s45Deg2 3054 4076 754 156),
          Sum.inl ([(0, 0x11d806c50e720167043d1235087c118003230ff2102d070b00ff02e2049706ee), (0,
            0xe1303b606e9078a09ff0049098603c80e090f9e014f07e7114802460879115e), (0,
            0x11d10f4500ed00f10e7807090036105300c1068102c00ee203d10b940cfa0464), (0,
            0x34d0bcb03f7005b04110b73064a040f0b760b96029a0aa6015c0628098e0feb), (0,
            0xcea06f710fa037a121d06d708fa089303c901e00d1010d0057e053105d610d6), (0,
            0x8d805b7098e0007041902670b8b0879046b073f025d0bd409e9005809d60b94), (1,
            0x68c0c47111e02780755107208de02ad), (2, 0xb9300620d2e09b2), (3, 0x69b04f4), (4, 88)],
            (500, 1652, 4557, 4126))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4671 4668)
            ([Sum.inr (false, s45Deg2 500 1652 116 547),
          Sum.inl ([(0, 0xe4c0358100704150519048b024a0f5a023903ee083f016400b806a60b170881), (0,
            0xc83109f02bd0d1902e900ed00f3078608740b47023d0af011af08e00a6f0a74), (0,
            0x81f04d301670c660ddf0c0b0c95048a0ae903f9017701dc04470af607940a2b), (0,
            0xa8d03c708e30e2e06f30a8007370d89002d03f70e960277001600450d490713), (0,
            0x78900c30d09116707c20d560fa906b50bd70d4e118d03240ae9000407790461), (0,
            0x3c008e400cb02980bbe0d1e029a0e0c0fec106e07d30ad90b680c15115a03a3), (1,
            0xc60ddc100b0e8b0f8e0ed0058300e4), (2, 0x5840c7a04b50a79), (3, 0xa5f0f2f), (4, 734)],
            (3054, 4076, 3919, 4517))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4672 5)
            ([Sum.inr (false, s45Deg2 2899 397 4123 4490),
          Sum.inl ([(0, 0x65b0c3807d40f0c0d84073800b111f10c9a090e08c2036003e90683058e0b57), (0,
            0xc2a03b50da20fd30f33001c04da0b3e00310a210188119d07be062a05880a73), (0,
            0xdaa0f0a0e800c2f0179098d06fd00fd06c2039e106911c8119e033d05dc0fce), (0,
            0xdd3015e0b350f540d7a00a21059099302d509f103be02510b760f060a9b0ef7), (0,
            0x99a0b11115a03ca076405490688120b100a047b022f02ba0e1d01d501a50351), (0,
            0x8600e18089b0f1e0f0d032b0437051c0fe70fcd0ed70c4507c000250b8e0346), (1,
            0x9de02f80c120a1812320a460ba3088d), (2, 0xd6b09730a7d0926), (3, 0xf4d082e), (4, 2969)],
            (2016, 124, 1849, 3624))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4672 4668)
            ([Sum.inr (false, s45Deg2 2016 124 2824 1049),
          Sum.inl ([(0, 0xa303b9024303bb0164062503c10c650486074002f307e802b40dcf0e7b0a18), (0,
            0x47811410388000e057911d306ad08c30ca8072206da00be0bd60ca9111b03b0), (0,
            0x2900fb0038809b405440ccc08470eaa06fd0df10b91055a04070bd10b6b0a37), (0,
            0x9db096a05c0107410fe083e0e5f0b720e87041b0ce40cf40b950143057f0bbf), (0,
            0x11dc0fd500c803d20030113001c500940721104902e00e8f043f098e0b550c50), (0,
            0xec5109a0b5107fe00aa01050f5504380d85030811180914024801b30273097d), (1,
            0x6f30eb9016206f009b00f1f0c0d0f09), (2, 0xaa51168076b0293), (3, 0x6c8064a), (4, 2229)],
            (2899, 397, 550, 183))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 2243 200 71 4255),
          Sum.inl ([(0, 0xbe40ae400370c4c0357060411d6050607f30c9e0e4711620c770c93024d0798), (0,
            0x6610730b7b0e2a055e0cd406e40bce118a06830f9611300c29008d0cbf083c), (0,
            0x4e60a3710c903ec06ed04c30ec2071005d90407040d072a113707b1072102df), (0,
            0xfb50a6b11c706620d280b84039500b00fdd02a30dc80512101e0f350bd1005a), (0,
            0x76a0cbc029107350e5d10e704df084704970b8b11fb061f11dd0e5306b60ef3), (0,
            0x10b00394121504d9031902ae019f112f0bcb0ac20c5e11c105580b640fe108b9), (1,
            0xf1005bb0d2708220f0a113f0b9c05c2), (3, 0xc9e0a62)], (2991, 1065, 1712, 53)),
          Sum.inr (false, s45Deg2 4296 4323 102 62),
          Sum.inr (false, s45Deg2 523 1157 4346 4508),
          Sum.inl ([(3, 0x64a0f50), (4, 3970)], (741, 4471, 1707, 2195))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 4668)
            ([Sum.inr (false, s45Deg2 741 4471 2966 2478),
          Sum.inl ([(2, 0x83b0e4c0a090060)], (4296, 4323, 4571, 4611)),
          Sum.inr (false, s45Deg2 2991 1065 2961 4620),
          Sum.inr (false, s45Deg2 1076 91 2627 136),
          Sum.inl ([(0, 0x3890b540533085c08d2010b07eb0d550f430f6f0bf510aa016d0ac40be90e4c), (0,
            0x4d3053a05df0ce407580516021902240ea6090d0f4a09ab0fa70a100db00189), (0,
            0xc07a00d470e8e0a33105800cd019a0dd409b209b107c111880d8f0ba60855), (0,
            0xfe4090c0fcf10d3049902ff0baa0130121a0b9107b70e1311420e3709350113), (0,
            0x85e03e50722092403040eae11dc077c10830e6f0f690958012e0d9508891211), (0,
            0x59a03931042069a0b9100920d3c0bd504070f9b083311910a3908f30888087b), (1,
            0x72207120b17115411ac079f0ed405eb), (4, 1739)], (2243, 200, 4602,
            418))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 966 3437 1724 2814),
          Sum.inl ([(0, 0xa100fa09540f960a740ad10ad307d108b20f210d4005d90b9b100300a9113f), (0,
            0x84006cd0f3e05a507220f0d0119011e114c0bb50ef100c306c810580a640300), (0,
            0xdac119a0cd6015503aa00f3011e011b00580ce3048e00cf1091015001b00ff0), (0,
            0x2f015c09dd12280ac801d107df05600f070b03048b025c10cf0b2a117a0ac4), (0,
            0xdfd108510f10874104b06630aea043c03c00a6a0c980ae40f090d4702140f92), (2,
            0xa40a9909ea07a1), (3, 0xf11e4)], (1053, 1455, 863, 1924)),
          Sum.inr (false, s45Deg2 4421 1247 4427 1493),
          Sum.inr (false, s45Deg2 4228 2925 104 1951),
          Sum.inl ([(0, 0x3e404fe0c5e098911150e3706250ddd08a11115079004c710950f290b850b81), (2,
            0x4e1051807a210d5), (3, 0xd2008bc), (4, 4157)], (776, 3213, 2301,
            2682))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 4668)
            ([Sum.inr (false, s45Deg2 776 3213 2372 1991),
          Sum.inl ([(0, 0xdd408fb0799001a04b90e7108f40a8d0734035d0eb4042a05ac106e08590572), (1,
            0xe4807261072003f088a0474042d0549)], (4421, 1247, 246, 3180)),
          Sum.inr (false, s45Deg2 1053 1455 3810 2749),
          Sum.inr (false, s45Deg2 1671 1576 2885 541),
          Sum.inl ([(0, 0x4fe0e98094f0af605d10a95072f0fd1062b0d96051d0aa401f8098905901002), (0,
            0xf0f1047114a0bb31195090f08250c25034a088602290cc50f780cc0101d0fd5), (0,
            0x47005ed02500f7d03e90b9c07cd05b3065208bf020d01460392078002d00f7c), (0,
            0x5230b5d036f114d1137109f0a5b05b3051604c206ab11210554029f0c040466), (0,
            0x74c02e2059208230cad10da0e7e066c0185024e04b20ad5086d014f111a0b99), (2,
            0x9dc0f330a0808dd), (4, 4338)], (966, 3437, 2949, 1859))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 4668)
            ([Sum.inr (false, s45Deg2 2250 2783 4292 3621),
          Sum.inl ([(0, 0x4a90b190c980844027808e3052204c911201132033c01a90d400a2a0caa0b00), (0,
            0xe5e08b00ea20043091b03f40a520ba10d9f0b380a890df502bb09ff03ae0f8e), (0,
            0x34c0fec008d0d790c110fb706e00a3a0eb70bd00bf7067310bc05420a78041e), (0,
            0x6210b6f0fd810ad1218053407a711600286014010b3067e06aa02ce0f870f30), (0,
            0x10da0dfe02e0091103a201b609440ce00f2a07bd0e4a0e1f0a210cf402840071), (0,
            0x6480cf00a490c58049e0e14056d0b2d0a60020a0ed30a060de5026a06df028a), (1,
            0xd5507a40e6c00440d650c5f0ac90fd6), (2, 0x117c022d09c502ce), (3, 0x862060f), (4,
            3845)], (1779, 4110, 378, 1561))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 1779 4110 4295 3112),
          Sum.inl ([(0, 0x4900c470afa0c4c109408250c29011600dd0c550bed07a20e2e0483033806f1), (0,
            0x2d90194104c04530f250cef0188058708dc0e6e12270ba007ea024d03101025), (0,
            0x6a505bc0b0a018d0e5f0f490003106001d103db01d610cf033304da08b10d62), (0,
            0x7440b3c1031105403b410e40d000e5a0bb406a405260e830a2610d5009801fc), (0,
            0x1e01720fba096201af046d0bbd071b071106eb0c1b0dd5038e077311620510), (0,
            0x52806dc0b4c063310a20ce5070201670c8311a803c8011a0bcd109c072f013f), (1,
            0xd540a590011010a04bb029502680671), (2, 0x11560d430dc3045b), (3, 0x5eb1043), (4, 862)],
            (2250, 2783, 381, 1052))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 3007 2935 3018 3313),
          Sum.inl ([(0, 0x1d4057c0c1a0cbc03b801890d700faa0c740c450b7801940ce5016e0fae0d89), (0,
            0x1a20392041010170226005b0f1d07cd120411fa116710eb0ceb0f5305a60be9), (0,
            0x11d10d3706d400e9116b09950a3508f20dd20d2e0ea50b3c02250c2a03c70de0), (0,
            0xd960744019c0fe50cca10850cd20b6907b1057b02f205e2103b122409af0321), (0,
            0x73a0dd60935061104eb0d5807770a7f04d1061407a711e406da092410490e1d), (0,
            0xc310aa70bee0cb411340cb5119102b60f4b10dd0c02030e096400ee0d440bf7), (1,
            0x10b40cec02cb09590a6d0aa1008b034b), (2, 0xca03a805dd0685), (3, 0xb5e0b2f), (4, 4559)],
            (1413, 3757, 2208, 1687))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4673 2804 392586525373068316813723200 113 113 1 54 25 104
            ((1900, 1266, 1160, 3881)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 139 4305 3520 1170),
          Sum.inl ([(0, 0x266116c05a30f910d6f0cdc021b04b202d20520054b11e0072402280cbe0740), (0,
            0x8100c940ff001df0ab71098066003ab028d0d16052611670e0d01a0021c0f1b), (0,
            0x11580ecf01a30332025e0de70f6802c80b1d068a0a0d01610768004401e90910), (0,
            0x8402bf01c109dc0e2a0213112c0d8b088a06f10c211176066611100c9e1086), (0,
            0x706028c046804f606e70c4f01ef072d0117114303ae00aa009d11150501012e), (0,
            0x8ec0c4a0ae20901055e05f6106a048f06450676114403be08ae100b0a4d0616), (1,
            0xfef0c760fe0049a0e200f4e015308aa), (2, 0x816022911a31066), (3, 0x1120b53), (4, 3346)],
            (3919, 2911, 2508, 3704))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
