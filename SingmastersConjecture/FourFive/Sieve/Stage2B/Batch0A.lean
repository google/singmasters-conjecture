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
# Mordell–Weil Sieve Stage 2B Batch0A (Pillar 6)

Proves `sieve45_stage2b_batch_0_a`: deep prime congruence certificates for `Batch0A` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch0A`). -/
theorem sieve45_stage2b_batch_0_a (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(37, 14, 11, 32), (61, 56, 24, 4), (71, 18, 34, 50)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · have hres : (37 : ℤ) ∣ (u 0 + (14 : ℤ) * u 1 + (11 : ℤ) * u 2 + (32 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 6469 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 6469) ≠ 0 := by decide
      have h2 : (2 : ZMod 6469) ≠ 0 := by decide
      have : Fact (Nat.Prime 6469) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 6469) ≠ 0) := ⟨h5⟩
      rcases hArith 6469 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 6469 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 6469 392586525373068316813723200 37 1 14 11 32 0 ((5684, 2883, 6310,
          1834))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (37 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((14 : ℕ) : ℤ) * u 1 + ((11 : ℕ) : ℤ) * u 2 +
          ((32 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6467 5)
            ([Sum.inr (false, s45Deg2 3372 5402 4611 2034),
          Sum.inl ([(0, 0x7ea13ce066c10c90906001e181d13dc07780ad2187f158b0a4e12370574081b), (0,
            0xd9214d910390b40085e18e111361562037101d700ed0cd1070716610d9f1392), (3, 0x154802fb),
            (4, 6053)], (5912, 3247, 4085, 2254))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6467 6464)
            ([Sum.inr (false, s45Deg2 5912 3247 2384 4215),
          Sum.inl ([(0, 0x54c13f603cd0aa008520c5908dd13e000b907d7146a04da0bab0a64071803af), (0,
            0x18ef0c9316e704d01610078e17940d01080f058b056e15181047086a064117e1), (3, 0x6f413bb),
            (4, 1115)], (3372, 5402, 1858, 4435))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6468 5)
            ([Sum.inr (false, s45Deg2 4638 1958 322 2361),
          Sum.inl ([(0, 0x10cb032501610f2a0dbd06ab128b011b03860cd6020a0847171214ec0c3607d5), (0,
            0x40023d1274081e0e3919360dec16540b05083210da01cb079c12fd0da30922), (3, 0x182b1597), (4,
            6337)], (4838, 2685, 1988, 6328))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 6468 6464)
            ([Sum.inr (false, s45Deg2 4838 2685 4481 141),
          Sum.inl ([(0, 0x15000aaa1683052c11d816110c17082c0b9f0e1c0665047e01720256134e0cce), (0,
            0xc8f17cd0b0e16680fde0eec03f708af18e4104e118c0f73128813fc0a140183), (3, 0x76e11e3), (4,
            4681)], (4638, 1958, 6147, 4108))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 5621 5252 825 3619),
          Sum.inl ([(0, 0x1800186111b713000b7815ef16a2075703f70e56152002df0e5d14b1193c04e4), (0,
            0x14ee15ea107e164a138c0ce3174114ec17f70e4e08ff0dff017e14c10e7b184a), (3, 0xbf41677),
            (4, 4982)], (4515, 3802, 2037, 2952))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 6464)
            ([Sum.inr (false, s45Deg2 4515 3802 4432 3517),
          Sum.inl ([(0, 0x8c1142e12cc027d13260e84175d101005c30c1603da052a08180ab50bd4008b), (0,
            0xd2818ca0ae10138140214470617077b0986032510e80a2916ec127d033207b2), (3, 0x541134f), (4,
            5283)], (5621, 5252, 5644, 2850))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 6278 2843 3169 3169),
          Sum.inl ([(0, 0xe2d0b2b01af0b6f111f02ab13441928070e0644172a0c970cbe050601f917d5), (0,
            0x106706720ba010e406d00a750cfd0e2e01d013d1069514311659136e17a00291), (3, 0x151416), (4,
            954)], (2619, 4690, 3299, 2442))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 6464)
            ([Sum.inr (false, s45Deg2 2619 4690 3170 4027),
          Sum.inl ([(0, 0x102010010933136f17f316e40ce8130400c100220a0510270b9204e201e10d0e), (0,
            0x53e1112178c031807a30f89029f175a07a315f002c0067b0adc0bd813570f25), (3, 0xa7604ce), (4,
            6032)], (6278, 2843, 3300, 3300))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 6464)
            ([Sum.inr (false, s45Deg2 4320 2260 1248 698),
          Sum.inl ([(0, 0x129916160b19033402010e9f1048150412ed128b093b17e910d616a6011f117f), (0,
            0xcf80cc8153c03ee0b83057817c515500b3f0df60b5801730397130c18b7112e), (3, 0xf610888), (4,
            4475)], (1016, 381, 1868, 717))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 1016 381 4601 5752),
          Sum.inl ([(0, 0x12a056b0fda066615820dbc03a10a66155d102a09dd0a3f029e0ebf023303bf), (0,
            0x1551096193b01fa188f139001f113bf0421089214730cc608bc0549186f0808), (3, 0x38f0673), (4,
            5477)], (4320, 2260, 5221, 5771))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 4731 4092 1005 1600),
          Sum.inl ([(0, 0x9af1401112710f414340404105b0a19160d0c49036d1082042417fe0f76174a), (0,
            0x14e9035c094812d409970b8617f80317194404570f8518400b610be400641103), (3, 0x1048152e),
            (4, 1553)], (6396, 6445, 1577, 1942))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 6469 1294 392586525373068316813723200 37 37 1 14 11 32 ((5684,
            2883, 6310, 1834)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 4696 4082 2872 2567),
          Sum.inl ([(0, 0x9f3087f037407f509090f6113de02df102f162401af16a505de11700b2b005b), (0,
            0xec918e403ed01041357001617380c9b144b074b0707141a193d06dd16220e0b), (3, 0x14f03d6), (4,
            3840)], (1026, 2251, 3741, 6224))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (61 : ℤ) ∣ (u 0 + (56 : ℤ) * u 1 + (24 : ℤ) * u 2 + (4 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 389 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 389) ≠ 0 := by decide
      have h2 : (2 : ZMod 389) ≠ 0 := by decide
      have : Fact (Nat.Prime 389) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 389) ≠ 0) := ⟨h5⟩
      rcases hArith 389 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 389 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 389 392586525373068316813723200 61 1 56 24 4 0 ((9, 86, 205, 27))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (61 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((56 : ℕ) : ℤ) * u 1 + ((24 : ℕ) : ℤ) * u 2 +
          ((4 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 387 5)
            ([Sum.inr (false, s45Deg2 310 45 142 33),
          Sum.inl ([(0, 0xa300d6005900a900ee00f300b8014701250101007a011d0035007d015200dd), (0,
            0xb8005a00220157009c00750126003700f4004a016c008400e7013f009b00e2), (0,
            0x154016600800163006a003d003100f50061007b015c005100f2013700a70094), (1,
            0xe30175008c014400eb00c900b7010a), (3, 0x11c00c9), (4, 380)], (319, 141, 328,
            30))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 387 384)
            ([Sum.inr (false, s45Deg2 319 141 61 359),
          Sum.inl ([(0, 0x5000c5012b00db0110011800d6010f0002001e00e100da009700d70046014a), (0,
            0x10701370105013200b2007c016f00ef00c8016d0011000a0181007900f900a2), (0,
            0x10900b2010a01420129014c00520021003c00bc007800ca015500b5004500df), (1,
            0x13d0152003100470146002d0146002f), (3, 0x32017a), (4, 239)], (310, 45, 247,
            356))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 388 5)
            ([Sum.inr (false, s45Deg2 204 203 58 53),
          Sum.inl ([(0, 0xf900e5002700c101380178009901100084006900b8015e013a0043004c003f), (0,
            0xb90064000900b800ff01290115002c0171009600b200390153011800660100), (0,
            0x560100011800990020000b005500c800bb008700d900b3009f002f01500141), (1,
            0x82018100ee0081013f00f201620014), (3, 0xc70137), (4, 48)], (110, 50, 365,
            47))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 388 384)
            ([Sum.inr (false, s45Deg2 110 50 24 342),
          Sum.inl ([(0, 0xf200b8001f006f011b00110142016a00de017f00f001060153005d0015001f), (0,
            0x14900dc0043008d000e0130005a011a014f00990097008800a900020075004d), (0,
            0x79003f005a00f000ce002a012e0097002f003d005b014301210143014a00c6), (1,
            0xf100c800a800280094001100570099), (3, 0x2d0116), (4, 63)], (204, 203, 331,
            336))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 65 98 233 178),
          Sum.inl ([(0, 0x2600bd017e009c016200bc014100ca00520138017d015d0023015f00530039), (0,
            0x4800a70113017b0184018400a60095001700d1014c0033002500ef014b0029), (0,
            0xc40012005b00b8001000aa014f00410128013800ce00cf01220151010800cd), (1,
            0x17f0163016300670098006f00f20031), (3, 0xbe0046), (4, 166)], (199, 237, 140,
            47))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 384)
            ([Sum.inr (false, s45Deg2 199 237 249 342),
          Sum.inl ([(0, 0x61008c0127014800d30096006e00e10160001f00800003004d005800920154), (0,
            0x99011800d601070026007900f8008f0081013200d301390184010b0122017b), (0,
            0x40015d015400ba00aa004a00ca017f00cc013a0017008d00fa00760145004a), (1,
            0x10007e002f0070011d0055010e00cc), (3, 0x179003d), (4, 305)], (65, 98, 156,
            211))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 168 388 39 45),
          Sum.inl ([(0, 0x12c002a0028005c018200bc0072011100ab001f010d005e005500180150013b), (0,
            0xc20157001f00d70143013300f80150017c013f00ae0116007900cc01630159), (0,
            0x92011800c20059005600c10067002000fa003f000b0027012b001000ab00ee), (1,
            0x129009200eb0153002b005d00bc005f), (3, 0x3c010a), (4, 67)], (72, 328, 8,
            357))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 384)
            ([Sum.inr (false, s45Deg2 72 328 381 32),
          Sum.inl ([(0, 0x12f00aa00ed00cf00f1018001320113005200220082009700a100ba007c0037), (0,
            0x18000bf011101400003005a0100004c0107016b00c1016700cb000800830128), (0,
            0xe7007e009c0147005a000b00e3013a018100fc004b00de01840053007f00e5), (1,
            0x7000ab006601630007009b00c40062), (3, 0x1820085), (4, 378)], (168, 388, 350,
            344))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 384)
            ([Sum.inr (false, s45Deg2 333 176 25 253),
          Sum.inl ([(0, 0xa10024010a0005004f0114006800690154002d0153000c0011009b00ad000e), (0,
            0x153015a013000ec00f7002400f70122010b00b5012100c80161014f00b0008f), (0,
            0xe0015a008d01070051013a015c003000a800e30078016300c5010201290064), (1,
            0xf00114014f002e003900d1005700fb), (3, 0x9700b5), (4, 333)], (301, 191, 206,
            58))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 301 191 183 331),
          Sum.inl ([(0, 0x1620163003701170132008a005601420150002e00a8011f00b6010e00ae0179), (0,
            0x3a0099006601530003010c014d0062000a00ae003a0076004a0074000d0020), (0,
            0x5e00d800e0013700d40034005501610078000c004e002e0031014500dc015c), (1,
            0x7f009c00a200ce017f0183015600b7), (3, 0x14b0094), (4, 291)], (333, 176, 364,
            136))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 217 91 95 257),
          Sum.inl ([(0, 0x1b009e0078007001080085013a00d90131008c007e016c00b6017e015c009b), (0,
            0xdb010a003a011d00c2002c015d013f0095017300b80133005801300090017b), (0,
            0x11a012e00410035000b00cf014f00ba003d013d012500e50028016f00af00a5), (1,
            0x14500c200dc0042005200b100bc0184), (3, 0xe20137), (4, 354)], (114, 113, 17,
            12))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 389 78 392586525373068316813723200 61 61 1 56 24 4 ((9, 86,
            205, 27)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 182 221 29 313),
          Sum.inl ([(0, 0xbc017700bf00d90169016d003700c8009300bf00db0021004f007c004a006f), (0,
            0x12f00e000e9003000e9009e00b900ac01540107005e005a0175014e017100a8), (0,
            0x14f01630172017b00080007002d014001070115005500cd00320160003100e7), (1,
            0x9f0179014c0052010a003a01520138), (3, 0x16f0051), (4, 366)], (76, 352, 280,
            168))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (71 : ℤ) ∣ (u 0 + (18 : ℤ) * u 1 + (34 : ℤ) * u 2 + (50 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 599 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 599) ≠ 0 := by decide
      have h2 : (2 : ZMod 599) ≠ 0 := by decide
      have : Fact (Nat.Prime 599) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 599) ≠ 0) := ⟨h5⟩
      rcases hArith 599 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 599 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 599 392586525373068316813723200 71 1 18 34 50 0 ((26, 569, 548, 51))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (71 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((18 : ℕ) : ℤ) * u 1 + ((34 : ℕ) : ℤ) * u 2 +
          ((50 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 597 5)
            ([Sum.inr (false, s45Deg2 35 566 22 358),
          Sum.inl ([(0, 0x14201f8023f0028010e021c004d0173016c0221021901ee00f8002f005601be), (0,
            0xc018f00750243019e024100b7024002470154002f015e001400ae013100eb), (0,
            0x1d1015e00bd017b00870226008c0108019800bc01d101bb018400e300a10253), (0,
            0x1fe00bc020c021001a10073007e014101bf00be0204014e002601c7006300c8), (2,
            0x10b021a0241000a), (4, 158)], (3, 31, 441, 465))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 597 594)
            ([Sum.inr (false, s45Deg2 3 31 158 134),
          Sum.inl ([(0, 0x13100be023200c10045018200350256005401ce021200b500bc008b01360205), (0,
            0x1d013e02500095018f023100f20004002e0108004601950199008900a0017e), (0,
            0x8d0028019b0220021400300118017001a60225000a0153012e017c011300ca), (0,
            0x3c0174013601b80066013901430064006e00d201ee00bc010b011700eb0165), (2,
            0x18300fd01f1011d), (4, 357)], (35, 566, 577, 241))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 598 5)
            ([Sum.inr (false, s45Deg2 74 172 201 131),
          Sum.inl ([(0, 0x3d016c00b0013900b5020100a101070233006b017601c001bf009501e901a7), (0,
            0x1b00023021d0012006601a300550108004c0009014a013701e0003801dd009b), (0,
            0xdd01ff0169012d0233018a01bc0053006f011c008c01cb0059008a00fe01bd), (0,
            0x7e0250008601d5009c017c01e801a50081007000490227013f01f0023f0250), (2,
            0x169005b011c00aa), (4, 290)], (300, 206, 309, 278))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 598 594)
            ([Sum.inr (false, s45Deg2 300 206 290 321),
          Sum.inl ([(0, 0x1bf00b102480220005d0032012001ef0033020001c9004c0099015a023b0076), (0,
            0x12b017d0211003200720206011900e3004b0186023a01480197023000400244), (0,
            0x103021501d3006d0030024b00f50040013801c0001900da002f01e200ef004a), (0,
            0x207014901be000900530001003500e300cf000b008f00e501e000b8018500ca), (2,
            0x930237023701bd), (4, 188)], (74, 172, 398, 468))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 211 473 135 281),
          Sum.inl ([(0, 0x1b402500194020602430004003e008b001d019601d001d400300024013b0041), (0,
            0x22b0223003400d2010601ba00fd001300330095004701e80250002601e60213), (0,
            0x51004b013800b4009302310248017c024400a5023f023601ce00ae022f01f3), (0,
            0x1e9016201f802240198010e022d020f01830094009f010a01830011009301be), (2,
            0x54001c00ad0221), (4, 516)], (75, 418, 177, 253))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 594)
            ([Sum.inr (false, s45Deg2 75 418 422 346),
          Sum.inl ([(0, 0x1fc000401be01b7008b004b0067012f01cf01ae0048005800b600db0123001f), (0,
            0x213021b023d01a9007e0243006a0133021a00fa012001c9001400d801190197), (0,
            0x1c6023e01a5007d00ea010e0105018a0242013c02150244011701c900e300f9), (0,
            0x850116023900cd003a0022024400cf002a023a00070103015b01560132000b), (2,
            0xf400eb00e7005a), (4, 159)], (211, 473, 464, 318))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 41 28 26 52),
          Sum.inl ([(0, 0x1320074021100dc01d601500235000700790123010e0086012f010e0197018e), (0,
            0xbb01e5014c01ac0052018402270022014c019c012901000106016a02150248), (0,
            0x190118013501f0022b01ae0203018000e0012c019700a700a5000f0175020c), (0,
            0x169006000dc016d015801ba008c014d013100980176025501eb025600ef00b7), (2,
            0x330182003b0124), (4, 468)], (41, 96, 523, 440))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 594)
            ([Sum.inr (false, s45Deg2 41 96 76 159),
          Sum.inl ([(0, 0x13d00f300e8018d013c00f300420173018c006200fb00c501cf013a0250007d), (0,
            0x13a022c010a01ce005a023201a500760169003b0099019701da007a00160197), (0,
            0x176019801af010c0162022e005e008f009c00bd0165006d01430099009200c5), (0,
            0x24020f01a9015c01f701870002017601e401c3023a025201a80060018400d5), (2,
            0x8c0079016d0088), (4, 551)], (41, 28, 573, 547))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 594)
            ([Sum.inr (false, s45Deg2 249 371 123 382),
          Sum.inl ([(0, 0x1a101d701e4024d02300099008f005001fd00fd004601840221019a020d0008), (0,
            0x120011100f701980223005b00ea010500b700c701ee008b01af018500bb00c0), (0,
            0x1c40096003b018201dc004b01fe00fe016800a3006d0218013f00bd020101b8), (0,
            0x1be0124019500380228002d01a7013a019300d80041005801a601850128023f), (2,
            0x1230252011e01c1), (4, 98)], (153, 179, 597, 292))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 153 179 2 307),
          Sum.inl ([(0, 0x16a01db0085022400440024017600ad01d201be01f700c100df014b011301fe), (0,
            0x1f5007d01aa000a0099012601f5007700c6024901c400fc0060002d01ea0150), (0,
            0x186003e0202015d0098023701a301cb01750123021201820093020b001e0218), (0,
            0x1c900de025301ff0122015600540205013301150208009f001d01cd01d201c5), (2,
            0x231014d00b70103), (4, 355)], (249, 371, 476, 217))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 144 306 419 540),
          Sum.inl ([(0, 0x1310249024d004901e5024a01fc023d017000b701c501890071003501530092), (0,
            0x1e600ee006100c0005e01980068013000c002290120019900b2016e01c60103), (0,
            0x132005200a9004e002e0090006d00a400d500d70100000c0006004d022a002a), (0,
            0xfe00d301b101eb01ae01bf0213001b0087005f00a10054021a015d0189016c), (2,
            0x3e00ad00e40225), (4, 189)], (86, 277, 530, 498))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 599 120 392586525373068316813723200 71 71 1 18 34 50 ((26,
            569, 548, 51)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 274 138 297 77),
          Sum.inl ([(0, 0x18a0116000100e5004b004600cc021c007f004e01e6024e00960011017e010c), (0,
            0x6e010d004200d600d200e600f400b200c301ee01470045012f012200e900f8), (3, 0x7e0127), (4,
            261)], (248, 402, 110, 510)),
          Sum.inr (false, s45Deg1 241 498),
          Sum.inr (false, s45Deg2 406 231 417 399),
          Sum.inl ([(0, 0x24100f3005f01d8023b017b01f0015a01fa021b000a001400cf0058009201a9), (0,
            0xaf01860016019e00e601de0243015200a700970168019e00060217019900bf)], (105, 522, 59,
            395))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
