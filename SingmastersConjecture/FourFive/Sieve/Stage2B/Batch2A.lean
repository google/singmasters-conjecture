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
# Mordell–Weil Sieve Stage 2B Batch2A (Pillar 6)

Proves `sieve45_stage2b_batch_2_a`: deep prime congruence certificates for `Batch2A` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch2A`). -/
theorem sieve45_stage2b_batch_2_a (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(131, 17, 67, 104), (139, 96, 19, 81)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (131 : ℤ) ∣ (u 0 + (17 : ℤ) * u 1 + (67 : ℤ) * u 2 + (104 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 11329 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 11329) ≠ 0 := by decide
      have h2 : (2 : ZMod 11329) ≠ 0 := by decide
      have : Fact (Nat.Prime 11329) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 11329) ≠ 0) := ⟨h5⟩
      rcases hArith 11329 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 11329 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 11329 392586525373068316813723200 131 1 17 67 104 0 ((1012, 8145,
          6111, 2764))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (131 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((17 : ℕ) : ℤ) * u 1 + ((67 : ℕ) : ℤ) * u 2 +
          ((104 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 11327 5)
            ([Sum.inr (false, s45Deg2 11300 4023 469 2167),
          Sum.inl ([(0, 0x1b720a68062b0f450fe813711ca30fb109c00238291023f91dc0045523f5175f), (0,
            0x257b2b290011143b02e428db24b71ac017de06740e1d09df14322c07281802f2), (0,
            0x17b51d9a27d5155019d80c7508c814530033282c00da12fa292c24ca082b103a), (0,
            0x29a41c050f10177a1ac611e51bb3055103f50c41114c06d5291b03f60a8e0117), (0,
            0x29e24dd247a23111f990b191d9e07b00dc40e2013df11cf1266279426831d7b), (0,
            0x39f22dd19f6227208e327f00a6220cf0f7720c1161211e9107d27e20fca2493), (0,
            0x91910790f39246315aa0ea427cd16492bba18a9231701c70f230aa2286a1469), (0,
            0x218e22961ede15720fc41cab04bd1abb004625a0180d1b630eff092026d52586), (4, 11236)],
            (9172, 9225, 2525, 3289))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 11327 11324)
            ([Sum.inr (false, s45Deg2 9172 9225 8804 8040),
          Sum.inl ([(0, 0xc515ce21fe16811db41c30243118a1124d0bd8201d251a0857125a25410661), (0,
            0x4ef062c09fb212029c416d70fb31fb20c372a08028f1ec12c1507b10194229c), (0,
            0x9622a2a2997200d285f25a111a42c330f6f09af0b341b79252418a21b9812ff), (0,
            0x12fc18990a00167216210141246e18a616cf1d0102af138e26191e4e18c81595), (0,
            0x22eb1a2d0336123b243f269b1c990d4721fe0416244407ae102e076204d809b7), (0,
            0x2bab1ccc0fde081e1c652476061905630aa025941f890e2502d90661223a0ff8), (0,
            0x216a05780ae01a2b15fe246b2bd315d80eac0689286e0a2b29a52a5902741b03), (0,
            0x14b41d7a0f6109801cdc14f81e8f01ad102d0577111420ad1af904241a0c270d), (4, 7980)],
            (11300, 4023, 10860, 9162))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 11328 5)
            ([Sum.inr (false, s45Deg2 508 4271 6439 8914),
          Sum.inl ([(0, 0x216a1063022828280af7093b134410510f41265f14f6274d22df0363296d156b), (0,
            0x1c9b075f1fb107820d57148110d4034a25db1d890aa01e911c630bd50d2512d5), (0,
            0x21020f1028c41b692b490c4f034e1c3e15b31c6c12aa0576210b25f70ec6126e), (0,
            0x2401095b0b8e1584212a188d284c0b70228a2a9f24da0aad04431a0000ae2786), (0,
            0xfd01d672bbe0d0310072af92c0802b12310027010170f580bbf28690ca80566), (0,
            0x23a51c9d1b2a20d120a310a00a5501d303060033164e106000af175e12471489), (0,
            0x29f514941ab4114801b001951f6a2a89195c05c302c901ea1bf326000da81488), (0,
            0x9841465180800db19460ff129361674158f269a16350cba176a1877127026ac), (4, 789)], (1387,
            3050, 752, 7752))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 11328 11324)
            ([Sum.inr (false, s45Deg2 1387 3050 10577 3577),
          Sum.inl ([(0, 0x21b72430040d1ec423a326ee0580077314a6100726671bc30a8312fa06ed06e1), (0,
            0x1011141a16f02b1904b42184088c220a0e45093803601147267b2b2d1de31f9a), (0,
            0x18fa0e17295c0a1c0e881dcc1ea200e7285c15f61236025203342b7e12ce0912), (0,
            0x26e4081511920eb0289f217711ac1afc2c210553034914d31be8103f22e91030), (0,
            0x250a26cb068d263124f804a729b628390fd00980268b1793275816a6043c26d0), (0,
            0x21940cbd1b1d01100a4a054d20d116d209f90f690a030a7b172d15ab0e7628ac), (0,
            0x11011be4227f1da32277015925be0b3b1f0212eb032d218b155b1b89101907b0), (0,
            0x2c302b2c158f1a7415c013662bcc1b220a7f1466056a28f825a0137e0b4b0638), (4, 3721)], (508,
            4271, 4890, 2415))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 4313 8610 4595 62),
          Sum.inl ([(0, 0x9d22a923c71a830a252077053a250a1b5e1498189113311a8f0dd0063c1a17), (0,
            0x20202742076d215b1e652a4b0d271c3216240afa2a48172d0c65091227ca2920), (0,
            0x2a5d17332a8c0bae03851fe30b30005a220d0d2b06d60105132115d829c014ac), (0,
            0xf3221f41104090921822705275e016106301ae203a8280f12cf0cdf05800d13), (0,
            0x1b0c006b1cf9078f25eb21b8263f10fa027f2b422090074c1f4b16ef28d60c7a), (0,
            0x19651bf2022202d10e55108923431dae042b21be176402c6174c25dc0ff604dc), (0,
            0x7d10112041f0790255407e61b030f4f006c2732232b1ac20729261c02950241), (0,
            0x21f61d2719e70bac20d20ef90b3e0bee26e41b540cdd246f172220e508e50ca1), (4, 10020)],
            (7076, 1699, 3570, 3481))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 11324)
            ([Sum.inr (false, s45Deg2 7076 1699 7759 7848),
          Sum.inl ([(0, 0x19e21d5115f615881626137f1aa118770bf50e5517e62204040603c505322459), (0,
            0x202d26201d13204c24b81d4822550c4f10ae193b28bd21801fd6037a17fa257e), (0,
            0x122e117017f018f727ec107108bb26990528138d283c16282b3023d519b51484), (0,
            0x18c1291819ff1a27079f002b1f751c7724ef1d0c25bb12ed21a619140c160e86), (0,
            0x187c078922d0141a1338196b2a5e02231def09a528d4100617552790068402c0), (0,
            0x6e024cf00e71c43167b1f6a02a00aae1b8a0d9b028410691c640563223e0883), (0,
            0x62c13f716400c7b23b91b51030616451bd51daf233508172404203703d31d09), (0,
            0x7f6132722922b7327b11c8718121e35038d06950f3b036c201826a702a12b75), (4, 10784)], (4313,
            8610, 6734, 11267))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 6984 5669 6490 4236),
          Sum.inl ([(0, 0x12542c0e08db24531b862a2522c00ba014e6097f215129e22ab21447126d27ea), (0,
            0x1451119c02ab04ed142523011de7169b103e18d3152a1f110533053e18b01e4e), (0,
            0x1758088c0c93277f0af318dd052e0f9f19b01fbc202f06ad0a5221e600a30f19), (0,
            0x23f11dd50c100b9f0c500bfd1db50e5320c5246715c2161f1d8400f7141b120f), (0,
            0x7ca0857249a19a0195024601e5100430e1b297e0b74025618130d0111b61875), (0,
            0x854196627d704ef248f25452a2324cd1af502f5203e0bb923b920d920df0224), (0,
            0x1c5623621f4b14f801a225362290091a21041e46043409e4204f06aa2948036a), (0,
            0x1a8076d0864163b24fb0aa3036a28ff12022739109a1612058922f6146d1f53), (4, 11080)], (429,
            8808, 402, 2630))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 11324)
            ([Sum.inr (false, s45Deg2 429 8808 10927 8699),
          Sum.inl ([(0, 0x7f806e7048a0a161c8b256f24d128ec00142a7e0e2a02cc156429702c0c26c0), (0,
            0x1eb61f2c2042201b14161d3f0b4a1c5912911b8d004e1e680252262f1bed108c), (0,
            0x9e8046a16dd2ba310e3041e157f21d907d6118411ed21f71c2b0b2208a8260e), (0,
            0x171ac91aab2bb821d10e7823891ff523a719ec0ea11e3d2b9325ed2b122735), (0,
            0x2649095c206a00c801131de705bd0cc52aef145e264818c820241f671d461b14), (0,
            0x20b80ea51f6412a10c23159a2709296d0ef020bc1f5815e9061e20491a2c106c), (0,
            0x2780199208a6195a1eab1c710fb5174926c8271602cc1c0f107d06fc18b41cf8), (0,
            0x26f51a4506980efb29462835203e2945158322bf06e9120924d313360046237f), (4, 6692)], (6984,
            5669, 4839, 7093))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 11324)
            ([Sum.inr (false, s45Deg2 9609 6429 1346 1953),
          Sum.inl ([(0, 0x20081dac064817f916750351136304fc0015171408061d830d3300f31f861d7d), (0,
            0x7800bdf12180215030a0b460aca0c0f0a081d2400f02aa41a140d4b037600ab), (0,
            0x89e0b3d14f0270b21040e3426fb16890be10fef189827ca0a482a86268b2990), (0,
            0x1f5226ad1f5516571d6e291516dc1369200828371d4827ce2a0507b51acb14e4), (0,
            0x4a400770a1d29d31ec1199a08c8285d258208220db409a10d7f05fa0fb20af6), (0,
            0x1a9317432be6272f167c22e120620af90d8420dc04ab145c1e5a21740e252046), (0,
            0x26bc14c22b610dfd213f10ce111b224a08441aad0cb6059609a901aa1d3e10e0), (0,
            0x18070339069b09611e770c9107ad10eb23c715b21a81022806be15201d48208d), (4, 2406)], (208,
            4622, 10219, 5152))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 208 4622 1110 6177),
          Sum.inl ([(0, 0x18de0bb5206a11e71d2f24a7205203362bf902e92a3614000011280223f0224b), (0,
            0x2202142d09200abd041c11ba0fe32ba72afe0cdf1f202a0a05530a2224fa2bb3), (0,
            0x2bd900660e0c14e01bde21ed242a0c7e0dc02c3700c3068206c01ac10df10d84), (0,
            0x12912aba212010641bbd09bd1b262926098c245100430b6516cd1b9522a404d1), (0,
            0x1fb80e08021902b818f10ee6248512fb1e671b1f011604e81f5803870af025d1), (0,
            0xec11f2014d323492473107c10b8217d0fdb28a71dc21baa01141b4b0f631947), (0,
            0x22a9002b021608f722271aee2603081107662b99238e249f1e302934077819d8), (0,
            0x1ade171618cd0d3b045217d210682b5422902b7200351b6919d5224d21861f28), (4, 8800)], (9609,
            6429, 9983, 9376))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 6720 6579 1054 11192),
          Sum.inl ([(0, 0x58e0205226202fd04331176267706b2019700cb104923a721460cbd046a176f), (0,
            0x155100eb11fe0a700de909c1098513be2777122228951320237f0de008a4241c), (0,
            0x22720c8208fd08981963014f1c89147a030326671b470d9f24990c81175d09af), (0,
            0x4ba1fd72509086f0c381b400d7c2827255a049504e52977067218b7229d1379), (0,
            0x21aa0f4e264225fc04e2027005811669114018ce0b2e28f71d9d04a01d641dc6), (0,
            0x138526850bee2b052aa024cc14f418fa096c1558039709e81787116d147029bc), (0,
            0xa752afa176902741a9d135810180ba90631099c0f8228961a1a08730c2928aa), (0,
            0xc9d07242aa825941f0b248c22ca116a15ce1db201711e7c0fec246e0f8c064f), (4, 9884)], (4178,
            3610, 8495, 6606))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 11329 2266 392586525373068316813723200 131 131 1 17 67 104
            ((1012, 8145, 6111, 2764)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 2891 9437 32 4565),
          Sum.inl ([(0, 0x25e0f741b86125614c6196605a602c41557055017db107f0b1a1b2617951e91), (0,
            0x6201f0c1bb2173d2c1123d207f70942299f0f3109870bac078815fa22dc077a), (0,
            0x1e5310181957211328f217c8012820d30d5519530def07d7274a100319eb0fec), (0,
            0x5350d170d0c0fe31ad823891842172e24511cb620a212cd1a6f012812290499), (0,
            0x2bae136212d224dc1b6429470498193808a302f3057d102427751c2b0b940b71), (0,
            0x4fe10ba25fb0347136e246511d722a623ac0794104a0b330dc50b6a16150eba), (0,
            0x8a4266d0ccf1f5b16df2797084812fd175c13e211be283c143b126f229816f6), (0,
            0x2a2f06842bb5231c0f2e13680cf3276d1a7712d020b313d61856105d0eb31787), (4, 11046)],
            (3409, 7397, 1067, 8034))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (139 : ℤ) ∣ (u 0 + (96 : ℤ) * u 1 + (19 : ℤ) * u 2 + (81 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 2677 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 2677) ≠ 0 := by decide
      have h2 : (2 : ZMod 2677) ≠ 0 := by decide
      have : Fact (Nat.Prime 2677) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 2677) ≠ 0) := ⟨h5⟩
      rcases hArith 2677 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 2677 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 2677 392586525373068316813723200 139 1 96 19 81 0 ((529, 1518, 1932,
          1070))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (139 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((96 : ℕ) : ℤ) * u 1 + ((19 : ℕ) : ℤ) * u 2 +
          ((81 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2675 5)
            ([Sum.inr (false, s45Deg2 2281 1001 2498 1898),
          Sum.inl ([(0, 0x6c8062906a903d403a6059801ee0996008e048b064f05a109a7085a044a03b7), (0,
            0x78c08b906f904c2029900a9012f031202c10666057d05c206f308ee075a08eb), (0,
            0xd205de033f0527060100bf05be086d0455044606110a3f023b011804a309b8), (0,
            0xb507f60646083705f70640057006b2089b06230150015106be0605050b0a15), (0,
            0x1e037e06e6045e048b07910814062b099803af053b0a4306ad0893085b05a2), (0,
            0x2c1024e01bf09ab03780a29069c0256011906a205070063036603d70542060f), (0,
            0x6d9002d025602f3077308fe03570764055a040109f90a4406cb0502003b016f), (0,
            0x460132027204540113043108f10885096506d7095801a804d604b1019a0149), (1,
            0x967011203ac06d90772095d024509bd), (4, 2517)], (613, 1330, 804,
            1300))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2675 2672)
            ([Sum.inr (false, s45Deg2 613 1330 1873 1377),
          Sum.inl ([(0, 0xc304b9036606db077a011107cc02d609e7020a00f50898082a09df01b10666), (0,
            0x7360348001c08f504c80564092602350a5503650a0f0537012d040206af02d6), (0,
            0x55079d02fc085e028f0393017b03ad00f709d206aa008b08540077035403f4), (0,
            0x58009820a1a061a016909420786032c099f040005230a64072708ec03bb0992), (0,
            0x8ac05ae089f003505dd07c50434075d0a6d0297066406480a030992043b022b), (0,
            0x8d4013b0834082b09ef06bf01a5092f09ec074b000a05900678030e06420499), (0,
            0x50f04170039030009d2078b000f0532041807810a1807f9075401dc02a9080e), (0,
            0x8007e105b7073306aa09530118075604240858074f093f02de091804b505e8), (1,
            0x59c02ef003806eb07cc080000320a67), (4, 1505)], (2281, 1001, 179,
            779))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2676 5)
            ([Sum.inr (false, s45Deg2 659 485 291 2414),
          Sum.inl ([(0, 0x26902b305550380075906f7037d0a26049d094c03120a3d079e03a1074d097b), (0,
            0x8b40315041608fa031f0571017d03e40497038d095901360263036600040063), (0,
            0x201e8002207b1038f016d06e50154005d03fd02be01240907094109f00753), (0,
            0x2a402b508690a3101c003c9059008080a030a2108a200d808db025d0a000960), (0,
            0x98203a0095705c507dc01690981012b008b03ec03990519064c04d103b703d6), (0,
            0x88c0805074d0063040f027c0a39061d0642043609040281049d07f501cc04be), (0,
            0x281055e04b20984025f075308ac03d70a290a120a4602a40a1f09c90a0d02c2), (0,
            0x7d201e1076d084402e9083a040701820533008901b4053e0871031a02a706da), (1,
            0x51906d6045b03670444000d057a0643), (4, 240)], (2404, 1630, 2053,
            5))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2676 2672)
            ([Sum.inr (false, s45Deg2 2404 1630 624 2672),
          Sum.inl ([(0, 0x58c02d3039f021008e80624090701ec03c9015c0a590a6203a2017407b80506), (0,
            0x7b3006c033802be01d30466050602de09b10245035d05e7045d00f809900234), (0,
            0x66007209b3017b02e805a007cf03db009804b508ba03c10474080a087708cc), (0,
            0x1ff0a42079b04df0120094605a604b802b906e207670a0207b80948081706d9), (0,
            0x7c0084601a3075708b903a7015d02b206c701ce0194021202f105ab04c40a4b), (0,
            0x255028806bd028307cc08cf0624070404350647071b03420a7204b4019f09bb), (0,
            0x48602340496074e0027042b04b8093e0531091f0810074008bb096e0086045b), (0,
            0x89f04c501e2015e006a01a405db0492072c022905f702cb02da0608080103fa), (1,
            0x92e009e07250514022205b107020560), (4, 989)], (659, 485, 2386,
            263))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 2642 649 1638 529),
          Sum.inl ([(0, 0x4fb0228070807200137077007ef061e094407370669008f044506ec07680963), (0,
            0x83302ce035c038901fc05960945081008bf059001c900b508a703d401290775), (0,
            0x4af04ab0646032909f3079b025e0196062d0204048a02730670075d06c70573), (0,
            0x5c3001d05690269076608f907fe04e003be0435061f0980072804dd05ad0297), (0,
            0x8d900510728085c06c9017103bb06c40a570a3b00ef07fa030c04f6091d0564), (0,
            0x8e704dd07ac037f06b2039408bd08d90129042e039202d2064e057109fc034b), (0,
            0x17a080f056c099c06dd0a5801e7009308da045a03dd045c01fc086508a3087a), (0,
            0x18f049c04ce08ab03b50624087a018c004f007f076305970853083203030615), (1,
            0x29d035002ae04b601cc01fc081606f4), (4, 1377)], (2528, 1189, 817,
            1978))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 2672)
            ([Sum.inr (false, s45Deg2 2528 1189 1860 699),
          Sum.inl ([(0, 0x2c05a2048f0958044e00c602a909a5096f046507c1071308aa04bc068f0492), (0,
            0x6e003b8044c02e808e1087a071c012600e7034a03d706a506d4075b049603d7), (0,
            0x85f04df041c018401a3072605ab023209a003040257006707860919020401bf), (0,
            0x52d091004fb0820068e03d507bd06680450073005390158026e008a06fd0729), (0,
            0x56a00f0092b02af03c908b809d708ff0287074904ed01130605065406ca0311), (0,
            0x62507e00147072b062f01e1018502aa0754019c05fd0725056008c80a62024d), (0,
            0x46904a7014f00ae07a208ab031809f70675051102f2041a04c6018608c20233), (0,
            0x4d006520219060000e30946096b010a018c002d0a01063407d707f906eb025c), (1,
            0x5e5045409d5089306fd021903dd0a02), (4, 382)], (2642, 649, 1039,
            2148))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 353 1304 2111 2477),
          Sum.inl ([(0, 0x67b03e40682008b02e608a5096d02a8062c05fb094303c20a47012709a408d0), (0,
            0x5d6045c022803e1070503300a49042605720784083d0091011601e0002105ed), (0,
            0x7b4016c04c202ea0117087b093109700416025b022500ae08ad08f501f50027), (0,
            0x74504ed053805e205bc085a085307d300e4087a011f0a4b075b03f90a6a0324), (0,
            0x8a800c5010507760138092a070d01df05ba0616098a02c9019d023e04140373), (0,
            0xf50485069c060a040e094f094c00e7054c084800ac076a015c076708870701), (0,
            0x27304f106580a0c0535036600cd079d08a305960684093f050502b2049609b4), (0,
            0x4da022a04b500590449029c059101ce04fe08a60218025009d0023906a107f9), (1,
            0x47201c0085e01ce03dd042e02030690), (4, 914)], (2550, 1411, 195,
            1207))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 2672)
            ([Sum.inr (false, s45Deg2 2550 1411 2482 1470),
          Sum.inl ([(0, 0x5a406dc06e4076e063406f105110a23047203530a5106dd0618058001bd07c0), (0,
            0x87d00de09a307c600e509bd083b081f040b0008037300a7002906d00913023a), (0,
            0x6b9031907590253071306dc06f705020531077e079b012a031704b707970280), (0,
            0x45205a507ba08cd00cd00d103fa053d095f0150018104f00905077207200a33), (0,
            0x862009e09f0021d09ab009d038006d5033e0279038a08c909ba087e029b0879), (0,
            0x907041505320543058b01080308097f00f30726013c03cb03230323024b0105), (0,
            0x9d7031006ad01500a2100f2076903490177066e0a6000ff037e028908c509ab), (0,
            0x8980a2a01550a65091202eb00ef01000a74049205f804c30800088a099700f2), (1,
            0x4370823079e03ab0193023401d00109), (4, 2249)], (353, 1304, 566,
            200))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 2672)
            ([Sum.inr (false, s45Deg2 973 2379 1688 2477),
          Sum.inl ([(0, 0x30105b102e90320029607dd030507e4068b088c030c044309a70865004904ae), (0,
            0x88c07f7055d04b20a250153061d03df024b044b041307ff01ee02c401c10961), (0,
            0x3b403d105be09cf01f5005e0a1902d604620a5c00e5069103c200b1055305e0), (0,
            0x9f803f40a31070e002e00900346000304fb04f4022408ec06c100c2009a0791), (0,
            0x890042a0475008102cb087907960a290431049c0a51098900f0053404f809c7), (0,
            0x99d05bb019706c202080244052c000f057b09d004c7072809d70a1302580968), (0,
            0x811036703f70150088c024f00fd03700870036907ff04a504a5043b07830103), (0,
            0x61905f9043101780485099100c203fa0a04088b065b02300a25013606d40461), (1,
            0x4f0038a0a6f05cb09e1018501fd0246), (4, 1319)], (2557, 1246, 2345,
            513))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 2557 1246 332 2164),
          Sum.inl ([(0, 0x5ae007e04a209fc07fb0210078c049004bc0998098c03a0006f01fd07040984), (0,
            0x376032e054d042103cf098707cd02e105c902b4089804a706ed01d301e60751), (0,
            0x214053a0930012708b90170021c03c2058509a601770439061a081f066203c0), (0,
            0x36200960319075902120a4d0312038f0305015402e806d607cd06dc032006a3), (0,
            0x54208900135093101ad098207fb085407910784069406d0055208f106b20363), (0,
            0x9a0041e03cd047805b308200102097d05c508cf002d04f1009a000a08730965), (0,
            0xbd07c003f900f3068c054801af040002e906da08200959013b081b05750368), (0,
            0x456013402ae009f073009f7091004d104ed08a5077306d3052706e106ea075e), (1,
            0x752031405ed06aa071b080e0a1e0440), (4, 2149)], (973, 2379, 989,
            200))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 2484 1492 292 115),
          Sum.inl ([(0, 0x852078509990a2b03c702440069038a03a90920085707850232098202f50341), (0,
            0x77504120430006f061b0087050e01cd001f08c5031b05dc097f08b6057606ee), (0,
            0x17e07c805ef062209f8091b0330029b029802b6082c04d9078903d801150032), (0,
            0x1fc07f102ac03fd0468032905d80401015d0570046101b9015c05f808c30213), (0,
            0x4290a5606cb02260a2f03f8030d038f047c04c2086f02fe062c04f40a4f0957), (0,
            0x75a012c00a1080009cf063f054b05d4035401cb03e9005805a501bd0a300618), (0,
            0x2ad0955069a01fd034906e90024098c00ec01cc04a600a7082b07380001055d), (0,
            0x3f4083d090807a60397078105f80085056301cd0873051b035c02e7069203a1), (1,
            0xc8016906d10144021307cf034205b1), (4, 2603)], (925, 2626, 317,
            391))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 2677 1071 392586525373068316813723200 139 139 1 96 19 81
            ((529, 1518, 1932, 1070)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 630 1204 657 1430),
          Sum.inl ([(0, 0x4d005e2066308c8035606f60419006102960702077c0379081e060005cc02d7), (0,
            0x3807db06bb02d801bd00230568072007cc08b70a2703030655092d049c0399), (0,
            0x750037102c60a3f06dc056908d30939081602c406ef040b069a0231063005db), (0,
            0x9260895033b00a5093e014708e605a10497008808d60668003a093303580979), (0,
            0x14705f90a42093b0a3902a4031c07a5076c07130527033601cc072304cb09a4), (0,
            0x590a37034e058a090d042104de0777072f09d9003e069d016304890a1e06be), (0,
            0x8b7080e021b0785083d08fb09d4002304b9010e0a410700085002ad070b06b0), (0,
            0x4ce0667022f02d80423020d017f071a01ae023800f4021d099e0714095006f5), (1,
            0x1e0162082009cd0139050a01d405dc), (4, 565)], (2509, 2090, 1753,
            2565))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
