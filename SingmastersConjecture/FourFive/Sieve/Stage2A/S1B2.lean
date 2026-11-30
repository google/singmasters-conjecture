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
# Mordell–Weil Sieve Stage 2A S1B2 (Pillar 6)

Proves `sieve45_stage2a_s1_b2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B2`). -/
theorem sieve45_stage2a_s1_b2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 16]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]),
      (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (7 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 3]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ),
      (0 : ℤ)), [0, 16]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (7 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13159 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13159) ≠ 0 := by decide
      have h2 : (2 : ZMod 13159) ≠ 0 := by decide
      have : Fact (Nat.Prime 13159) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13159) ≠ 0) := ⟨h5⟩
      rcases hArith 13159 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13159 hp h2
      rcases hComb.2.2.2.2.2.1 13159 163800 1326 1 665 859 1231 0 ((3554, 800, 11895, 2700))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((665 : ℕ) : ℤ) * u 1 + ((859 : ℕ) : ℤ) * u 2 +
          ((1231 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 + (7 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((665 : ℕ) : ℤ) * u 1 + ((859 : ℕ) : ℤ) * u 2 +
            ((1231 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 + (7 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (39 : ℤ) * u 1 + (50 : ℤ) * u 2 + (72 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 16] (s45Deg1 0 13154)
          ([Sum.inr (false, s45Deg2 2176 1103 4114 5898),
            Sum.inl ([(0, 0x30b6137421a12b7f00be0bbe30e6237d00fe26a730c82a0826dd251b0da31109), (0,
              0x2c0d28ff22a62576136b21f807430adc2e361ee61312163333290b232ca30d69), (0,
              0x2b032e2006641e5d057f0312290731c30ede1a860efd28500a5e19e513d21a08), (0,
              0x13d7134029d228dc10141dc61c2a2a211aa8077a0e63147011212e0e01dc0898), (2,
              0x13f30b22a1a2c1c)], (5728, 8835, 12928, 5557)),
            Sum.inr (false, s45Deg2 3827 9311 2288 3971),
            Sum.inr (false, s45Deg2 2871 4562 5093 4429),
            Sum.inl ([(0, 0x2afd152f08f81c441b6b1c122e4e11872e5032ef112c2fd100b014e5139b1fd8), (0,
              0x12d93273122812e905c42733157326071af430e3029004851a8820a8247e2229), (0,
              0x25309c71adf0ec71dad071e26520e83165e28dc28772d8621b130fc0f8b185b), (0,
              0x222f0e0516bb206832bc06ff1862268f15e600ec30090f77254e07130b992273), (0,
              0x2cdb068a26732a481e592bb21285096a289d02401766088f0341048124bb30dd), (0,
              0xce51c3c1e380e252b57310b1dbf1dee07271e4d286a22e616fc01cd0ff70619), (0,
              0x1eb21b19302a0b0d0b3b0b990a7f1e5e2904038903440bf31a8c17bf178f0c3a), (0,
              0x2a4e31d2272a2ea403fe298e257510562163101213941db820020c08225e0e18), (0,
              0x1e0c06ec0327290e2d9609c01ddc261c17850a0a0c3e032225b70c7c124d106a), (0,
              0x116612e50fc01b911de42290000822ae172e20d3011023b50f7d134e13812e6b), (0,
              0x106202a500df1d8f0cb716191b5519d613c42d2b284c2ab800382bc4172520d9), (0,
              0x1c901f850dee13910441104e175013262fe81c282f8b062d219a04c429922cd1), (0,
              0x2f7632ba0ece1d0a20d52ad4037e2d57104c26d830371ee8062a247302531ab2), (1,
              0x167c0d1621762cd703fc144c0ecd131e)], (12912, 5387, 208, 9949)),
            Sum.inr (true, s45Deg1 2546 10527),
            Sum.inr (false, s45Deg2 12689 5043 6136 3072),
            Sum.inl ([(0, 0x2bd179924960ccf153c1b292448096d29e8313c0ad00b5224af019f08012fb5), (0,
              0xe2d102f0d4c1538236433550fb8127f32fb21eb0ce81abe24df02eb217f0993), (0,
              0x25d31476148c05dc266127aa2e160b32038410331acb320b08241bb021032d72), (0,
              0x7903320185205e91f0d0cd02d49264e0bf61417147c26cf108104720f8e04ed), (0,
              0x60a29a0148f2e4101311c8e1b19204315b7161b0909153819c2216b03990ae8), (0,
              0x2527228b1ef111f02b0001880b360b6d2af422d1244202a7318c06f6175b1eef), (0,
              0x4e605a30bac2168096d0a1431fe2c2a01fe101330262c3d116c287429b21a9d), (0,
              0x4e5288e0cd91d3f226f2abf30d8226900ff0f5d0f0d0e75300731542fc00488), (0,
              0x22f70bad207a12f52f6c110521d226bf1a84013e02d014b511a71c9e064830eb), (0,
              0x2ba41faf30db1d4510232bee101f20cc1bd914b60ad708b929e4158e1d4d1d47), (0,
              0x2e0c1ddc26ab03d324d1332f29970144000407e2003303e60f672c0e2d3c0975), (0,
              0xfe6146e268e2b0a19242ab7088a0d2c3356121e1fac03de03f019142f98088f), (0,
              0xa48001612b030791869283a1524280916e50f000bb8010d1e0d254c19ec0d7d), (0,
              0x28ee0925334a25f019f923ba0fed26a52c410ac1135400fb0dc818202a692942), (0,
              0x23d009f0156c0d47071605c111cd1caf02bc2ab320593121233311e505b31297), (0,
              0x21701f6f186f28830e7a1a3827ae2de008011805122f19351b4731d20bbd2d0b)], (186, 12557,
              5633, 11295)),
            Sum.inl ([(0, 0x124e19ef1f5e05c9273c07402b9b27d20df6078328ea05f32eb801eb07c10f74), (0,
              0x2f8606db281b238313b325572f702a131ee42f6523e304a21e2f01b405eb00e4), (0,
              0x1fcd0bda12be0b9618b01243174e024814782172091526402cc0203c0297182c), (0,
              0x8ce07aa2739049b1083072515bf101a2e7a30f228ff324324ee1d182b900889), (0,
              0x2f9a0fc81526126e2036170f2158317109ac2a470b5703280e4f17430dd41e9d), (0,
              0x2efb047e0598019114ce27f129a2047f2dae323d01fa0d3d139a0ea1029d20ea), (0,
              0x2e4c3152083217c72760296e137c2cd52ea30b0d0d9318b5184106f010b116bc), (0,
              0x316f1c0c0cbc0f5b0d2f02aa29871222260f2502116b12870ac41dfd1473010d), (0,
              0x17250ae42bbb0fb41f98026403ec0a9f26f3141d105c0c660cd325dc2deb2123), (0,
              0x28931a3618dc2012258c2a8c190910d4006d318410382539230a033f17db0364), (0,
              0x13421ad91c381c4d2cb9107514d830f323880cfb035b0b44004e238b00d51e2f), (0,
              0x61d235b0b7024fc03f331a708d42245124720622f552692176f0cf5200e2319), (1,
              0xc992c4406a5215b2d2113e91d130535), (3, 0x667050b)], (1480, 2335, 7008, 4850)),
            Sum.inr (false, s45Deg2 12738 11792 7456 11807),
            Sum.inr (false, s45Deg2 2672 12358 89 5733),
            Sum.inl ([(0, 0x222a251510fb1fa71b410d11046028ac2bf01632161517bc3118187505ca30fa), (0,
              0x161731dc05731d6d1fb20ee624ad266725302d05225e267b055b14b4161b1e96), (0,
              0x11e12afe1c1900e205931b2a090617a411541d9f2ebd29aa087d038d08d92f74), (0,
              0x119a0cea2aca23670efb27a31f47055708392a791a1e1bc21651145f105801e4), (0,
              0x23ba09061afc1a8c10f529d923691ea609832cb720c91b2031ff1d3c1ca319cf), (0,
              0x14510620212318bf02ea215e07cd00c214a9172c040f28f90d640df908eb1110), (0,
              0x1d5722c619121bd90eb22ec112a1317514bc06fb0b861e7a037206df26451fd5), (0,
              0x21c18ad01d81c582d020ccf152c32832559036521e32c5f318b1e450f0517a1), (0,
              0x1b1b325c2caa05a929ed02212d60077f1064004604ed24b71cc10ae505b81169), (0,
              0x2b972e482366134c2d11044c140c2dcb11ba3152145d12e91eb82405170622df), (0,
              0x149a1391088f31c01148201b03cf0cdf038f0f1f288231cf09b7017405fd0fac), (0,
              0x2bbf2fda1a242d89081f1057019731aa11a31e5c012a311a27f707dc09360fb5), (0,
              0xb8126df1d1c0e251b271dfe0b7f207f157925062a4211a42b350d9f0a1c18e4), (0,
              0xfc61d7d2e83205624a7164d26892b3a18ac0b4922b62f8d03642315221b2326), (0,
              0x2cc80acd172f08fa32f6308124d71cc32d22235c0cfe280a1df724021075244e), (0,
              0x18290c390c4b21ed1a16123b01fe0a5214fa02de10781ecc08d2286e12432e24)], (2337, 7730,
              11188, 7608)),
            Sum.inl ([(0, 0xb9502aa2e261dd3132a01ef324a01f2231f2b581fd82a2714f42fea1126002d), (0,
              0x18fb200313402b4304cf03890afb0d6c1ff527fb18b70ad418ca23f803c50960), (0,
              0x2209242626661c302c32218f202a17fc293d0d43243920c229aa0e8d001226c3), (0,
              0x2f2521602607043800e10749155e1f8418fa0e511216200a261a099a2a4d2681), (0,
              0x156a23381575228107500ae30b9618d308f52736239a0dcb2f30085e08770ab0), (0,
              0x1b1614a71b552ace103322ad0ec8305e014a27882e2632b72544065c2b7132d3), (0,
              0x19082cc5306d31f507d11bde1fce0b89297009c5066e0247130714940c4a0b76), (0,
              0x3196282a1fc42026232112ec019e1343167c0aa624be12ba1dd931692e7f09b8), (0,
              0x56617142474164b0df206482e3406dd19f8026f149d231a020506c826b52f5e), (0,
              0x2752153427220f09249502300b1f18cf28ef0b270381029222f21d541f2700a3), (0,
              0x11d8045d006a0c5e0fb52757180f1954247b1163033e27cd1c710925160f1898), (0,
              0x1fc1407142b1d282920201700b80fcd10f527ae271502c62feb1164136d1525), (0,
              0xfac241024ee1b8724c6240e152425f719d82a0021551d2b23b420ba0eb30366), (0,
              0x1011c7829a4146d108c1ee031ab093f01952f970d7f09a51fa207030c4b0243), (0,
              0x9872ae40efa22561f1c293f32cd02000c5d00bf14b70729269d301424cf2238), (0,
              0x47f0cbc275d2cd30ab7096011df016c0bac2b8e06700a920dde1ba815fc1bb1)], (6261, 5676,
              11346, 9052)),
            Sum.inl ([(0, 0x169f31092100143a1b0118b0132925b81cd727012a2700be2bf4222718861ab1), (0,
              0x110a2d96016d2d1c1ef30f13007b058e307b2fc40b91210722e40c1414ab19b9), (0,
              0x294710101ece147d28770d1c3065282f290b0607068d31c330c227ef331a0abb), (0,
              0x118229eb031e091e1dc0319a00111e11198f251c06eb25e5038016d519f90eb8)], (3385, 1745,
              10421, 8762))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 3807 6710 7079 3471),
            Sum.inl ([(0, 0xf00844140810520dcd313524f0053e2dd70be3266616a9327109972b4024e6), (0,
              0x28f7136b04e62a7e1a701d0a07062e5d029b308d159d07d315022f3105b10003), (0,
              0x31b0e5d16b1163e26b301d72f0b0201100e311d02ed20412e9014211b162fe9), (0,
              0x1e181e980480048b14ad2586257429ae2c5321e222f72ce829652ee722d31130), (0,
              0x88711bb2d1321fd2f780cc6312c19da20371e7522411d2b0dc51ab108350c17), (0,
              0xa531c1f1210162532fb0e940a501649203110801fb224cc23a82a0a17e30238), (0,
              0x302f1c062da2090921c81a3612792bb7083611b5253d053f2a13172f2f782248), (0,
              0x33510c803db104d2d252ecc1e0c27ed05ed025e0f1d1f9b0924165929ba1de0), (0,
              0xc5e2ee3301c1c5e32c82538121113a61d1b062f0acc216c104d037c04951643), (0,
              0xc002d4f2b5d050301672fdb1eb40b9632a0300c11cc3016141301e20d9400f4), (0,
              0x321209f230b114e00db8226906f20bbf0fa6189124b5242a131d13a7075c2b9a), (0,
              0x26531f63200a02a3108019152f230d68117721212e8109d310891eba05ee1885), (0,
              0x289b01611644100b229d18891cca239316dc1e0b08f625f822a41081260d279c), (0,
              0x31d902370b6a1d3617d720b81bee1f382d4f23941dc91746268c20e931df0ef6), (0,
              0x3820a2f23692659001c20821ba40e900482012f2785227916fb1cec231629cf), (0,
              0x106202ce166f0cc519be16b902b0221605460acc2db509511ba829c027b521e5)], (7122, 10866,
              12962, 6463)),
            Sum.inl ([(0, 0x204714fd27821e2d1bf3105912a42bca1c08325817e41f0130f1167e181506f7), (0,
              0x16f317a15bd29e312090c362db030d2311501ec0ecd11fe07a1291c10ce2da6), (0,
              0xd1112131dac277a0b502ed31556256d0b8710ae261d12972b1500620c2d32fa), (0,
              0xd7033141897297604662594068921fa131d001511020b7a28bf235431ac1af6), (0,
              0x244d0d36243f029829e6185502892d06081827c223330a2f05ed208213120d8f), (0,
              0x16da03b217a82ef50c0608280707082e005e001629bf1d16330f2b8e16120020), (0,
              0xc30881284d192725a71ee42d99132c248e30990c0c1fe210b80c39281c05cd), (0,
              0xffc2f98055c0df71955012c0d8f169f325e11be11531f0b05062df30b180889), (0,
              0x25af04f02cde0f602a5d111e170316af292d06e514540b452d572e1d11cf3087), (0,
              0xcf0087023e501b227d2181921cf09430434131d1ca113992d911de211350a0d), (0,
              0x13361e3324d626e40a2d03fc02a910f90452255003e027f42c6219c22e0520ba), (0,
              0x1f641c810d11093804360109181417f90fdc14621db1191a13461ea0128323b3), (0,
              0x198d02c12e8b0dd80fde15fc0ce829d61b17171a053f23f3193d179128640a82), (0,
              0x11c6159f256622261dae2b950dac1a0801f214a60e9917181cb92ea024ad26fa), (0,
              0x32092d630afc01982568102f203521b6164113cc00bc3195224903c900472b08), (0,
              0x234921372b291f6e0d530ab12c131b36020e0d461da108931b151715048506b5)], (27, 9790,
              8682, 12894)),
            Sum.inl ([(0, 0x149402ee06a22cd60dc8297719cd233e08fe2f4011900a50027e1e4e111b1aed), (0,
              0x1cde03402a8616b91f822dbf1bef022822060477131507850c35086d1cc20c2b), (0,
              0x17cc12e802a715e032930b7522b60f8a072e2b8e18711ba3206413291e7625c7), (0,
              0x25c30f28314918fe0737281c1a3d03fe21ab17f905a10dca04b7158d02d51329), (0,
              0x4ed310518ea0c4827110f88140c0f28251b01a92c44227a0a7907222bc91ef8), (0,
              0x2f5b2d8c1aed23a22f521a9b29f0064430bf1620151c132d214a2fa833152bfa), (0,
              0x15de247f1e261ead32d5139222f81eb6069f16270f1604bc078b1e4a0c0b08b2), (0,
              0x2e012352d830fa619470e4d1c1c1d5f0d7b0bed1cbd0d062d4e10f11fec29b2), (0,
              0x2c1319d519d6272902f3114d211618a331451f3309422994245514bd32e00c49), (0,
              0x1cba135b01ca1dc51d731f6502e6040c1ee92de82b762d57076d0bd32e50329d), (0,
              0x19982a5e0ca4146d08ac10e511ea0a611ea2114926cb21ed26c811c419b40ea9), (0,
              0x1b27208f23461f7328140be81408099f32d0157d2f8e21a121b41fc923ea0124), (0,
              0x30c2a5119890d6200e1312430791b151182070c06b429e6217b2d321d791e7b), (0,
              0x10351496007032e8141c2ad1043e250c04de0dde302e18f6182d218b281f2dc7), (0,
              0x2eb0224f1b7c0a7503b5316d086608de24710c692f262b5d0f0f0d7603ea2a3e), (0,
              0x1ea3020300214c80971003910780a34195f1e500d601fec14e302bf322f2bcd)], (7615, 9573,
              8669, 11522)),
            Sum.inl ([(0, 0x2f4b184c055222a80597227428ab283109690b23225409831d80105a2a33302b), (0,
              0x2f2128c108de17d121692854051a1f9720821c9012f5251715ba178e07851c9e), (0,
              0x1ca216d227710148270701e719cb016622ea0cc0192d319a27f72781007c0319), (0,
              0x262e05282dc2034c13af2f18056207e11f6c2e181c5428d5075a0b5b1e140760), (0,
              0xbe202a07dd2b962eb12284052430e503272d2a09e5163a139529902ded0ca5), (0,
              0x3f318402cd1556063f01f63008183f1e79259c22950d38302c188d11ab2696), (0,
              0x17801b221010ba61e0b05b5333b012525220d6011e42dc20b52138205e91419), (0,
              0x287532ae1d8417a02532133f087c1a93225316372e6f0b7128000ae023fc17b9), (0,
              0x207a25203135097722cc05c80ce32a27100a02aa2e2319d325d022d106420d82), (0,
              0x296824c1100d332326e00d9409822f1d0e832f9d25e30c653183107412ef04c2), (0,
              0x11ff1d2327eb04f032b6037708a013f8333923101055067a1a860e781672288f), (0,
              0x2b6e308b2348058c32ca1feb17c232430bc618960c3018f80802218b17d9048e), (0,
              0xa2026f1072f2d6306b510822a35185f1e63019e19352dd2134613da26772cf5), (0,
              0x127808b217ca3225132f266b0cc21ebc00f628552e3f0a6d292f14b814982b21), (0,
              0x100c239320811b3a1ab3273d18af188115a81e0e2c211f552af62e261be30d3d), (0,
              0x1d752f4c050c0402141329130367246b0cb7267b09ae334b2cd5086e09c53056)], (4616, 13044,
              6067, 4132)),
            Sum.inl ([(0, 0x1e49012b131514a32d7e0f71142508fb1f2814a8332929ef217222260d36026f), (0,
              0x24702f7b1002213e0f2f229410c90c6524ea1dd029fa292b054a1f412238289d), (0,
              0x1a510dcb16da08081a1407af02f614fb249100de25001ed51aca2b96006d2a22), (0,
              0x222012792262161f1a4209ea25cd1b570ad6227b2c00261f269d118c16011903), (0,
              0x1d891ae813402d500d9c327a2ed000f80a1a227119ff2af532102f062240197b), (0,
              0x113a0eaf3331079017252b8122a72a6a06d6230c09d523c51ef40ec131630d88), (0,
              0x1809281f26b1308a00f732ad253508042e7824ac0c7f16cc23a82695220e3099), (0,
              0x24af1ae226cb064a220a2c242ffa2c5c325b003e1d1f1147313429e20db830ee), (0,
              0x214726f2326b130917dc2b1601d408652c571a6a0e1a120b2cac2f4a224c107a), (0,
              0x1b2c124632661296117e1bf530821dee1dff0600291a195d0069315b0c3f2d8e), (0,
              0x80e11de0ec9217a07dc07e627c129f90d9e0f290d3d1af7201929ae0d5802da), (0,
              0xe7b00a01b671ba430772b5417961a622f10320d1b5c0036050a0bc01fc7331a), (0,
              0x279f1a0e1f350f0d205127562f6b2ca82fe716a325f82db22dfc2d3f12811e11), (0,
              0x1ecb00e819c82a7d0ea909a512d505b831d203411dac093a2d7b1e3a089b126f), (0,
              0x18030b1a1b5b1a560b07018b05fc1d442b9907ec1cda0f7903ad1dc60dad14e2), (0,
              0x30db19bd06a406c9196b0e67206a0d1a32e128850b011a022a402aea279d1d30)], (7532, 5756,
              3766, 277)),
            Sum.inl ([(0, 0x1fd61df101950d8e1704164208fb1878309b04d50898043c187e07032fbb2a67), (0,
              0x2d0106a828ac33051f5e227913bc252d01fc26c202ea1c4a10ee3322084e1150), (1,
              0x25531ced2009294706ac1e5c192206d2), (2, 0x313d222a1d492d7a)], (5207, 1370, 9369,
              3644))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 13154)
          ([Sum.inr (false, s45Deg2 5207 1370 3790 9515),
            Sum.inl ([(0, 0xe3a0f3305f3261715ea25331c51213f14ff0f7e0df91b310dba1e3732a42b11), (0,
              0x29b115952c0e1a151e6f27fd02ce03d82ab12a471e750aed1f00275103d701bf), (0,
              0xc2f1a1c230b2310322014f202fb259b0de2142d08f41fdb2d8a23fa1510267a), (0,
              0x2f83250b122c13b125ba23ba01e00b92148d0c982afb3227054818e0335409f2), (0,
              0x28020f42079d152e2f000e28157f1d0e301c08850e9229233301033d00b025d0), (0,
              0xfc303eb05972fb70b291c0c2ce617811b232d373318036606122abd191a20c7), (0,
              0x25632c9b1aa3330d300d258c0faa199e07e8100c23361eca242302181c9f1f1f), (0,
              0x1c762e6311e230d62c1416ef2490120d2e0025811b66054f25212a8027701555), (0,
              0x4104c1315f2965196309d610e606440fcb0e3b03370cf41e261951231a24b5), (0,
              0xb0b173f20b007c3224c0b5a1e5523d81c9e01bd0e73179c0a0d2b5b0874248f), (0,
              0x10251fd61d3910550f2b0005182f1ba50625288d28850a9f333c21061c620179), (0,
              0x301c2f290b25301d2f640e6122ba0cd916e0043d1b831d8e03f20ad609f4134c), (0,
              0x22181cfc07b32a262d4f0a651dbf0ba82238327017e2082832f42c69281225dc), (0,
              0x68919b527772ae2173519f60c6d15c728e8324210c020f31210097604aa29e3), (0,
              0x6c4120f25ee1530071a25a815ef228d05192e3a0d790b7a138727650269081d), (0,
              0xd851a362cff00a205420c892739060b02b82aed0ee821250760272d01e02c2a)], (10465, 11160,
              3363, 10725)),
            Sum.inl ([(0, 0x1c90d5b03432295151b1b2e2e8f00bd20241c5b186724ee044a232105880d78), (0,
              0x255a19d80f4b23a0015e03062d28097223001d3a14bc03b312c524a40fa92abb), (0,
              0x2d8d2671263f32cc0bff0af5201617be2b5e2af31dd129dd185803af09330b94), (0,
              0x75c2c9a0b2b015620ad202c039c2a1328c0334b190317a02f592f71313e217e), (0,
              0xf292e800d092b5211e42d7728a40e1325fb05841a420d0100e41b0c1615008a), (0,
              0x228128e7231f13b019120ab603e120b622270ebc1f9501740a2c19532d0b1642), (0,
              0x1d5e113e0dbf177715860a5d1eb006d814ca192e10f300fc011d2d3f1630029b), (0,
              0x15ee04772e800ee62d05152c22b1323232542ceb28ba0e2627b11140121b2a12), (0,
              0xd0a2e52119f1ade03fc189c1f5003ff115112790dd81a9f20480ede1b042f19), (0,
              0xf8801c213fa0a52226e1b4a05530e1110ce2acc09f21f7425c5232d1ab52d6a), (0,
              0x513100d216a14e52ce81d680ba11ce1314b0f6c060c326008cd1bcd0684303d), (0,
              0x5c90f2a0a93190a2da8333412061aa01456017e0ceb17712b0d1b7713e820fb), (0,
              0x25501029117218a626ed1f100a562a1a18e50a82062d025e1c90035a19cd0df6), (0,
              0x1f72165a03dc32852e0f1e221cda2eea1766154212b111d4193c0458078e1b42), (0,
              0x2c192dd6220523b82aed1d11242a209005fe16f502c403b018ec06202d021b8c), (0,
              0x5e016870f7501d92b102a61308230b5108912fc11ae145c0de819a615ee085c)], (12971, 8902,
              4491, 1661)),
            Sum.inl ([(0, 0x29f2d2c0b5f087327ef1e0a2f4a0217244e221d09553041092b21f431bb12fa), (0,
              0x15f0e451a511f8907ef0f5608852a8e0a882d402b94181e302a1d3200b10434), (0,
              0x81a14971b462f6b1f161b741acd19ef32cb15b32dfc109c15c72b970d1b2ffd), (0,
              0x13c41373058c331a1806016618d52cb1212002d42fc10aa90f1029892a0e2b03), (0,
              0x1a2301c029a631ee315202d5119f00d717c90f0c1e5c1c71303800f709bc1805), (0,
              0x308d0d841d6f0dbc27862e85048f22d02f8e1585185b2fc7218011b513850df4), (0,
              0x178e0cab08ea24ea0608014927e8017916c5016807d725c1289c03fe2d9d01a5), (0,
              0x14ea212107c22bdd19e40c9500130aa3267b156d2cc51d1107c42f5c1d55134b), (0,
              0x2e5e32f52ef92bc31d6e01a8048d0a7c1cc92f761f08214e07d80ff93015039c), (0,
              0x16cd18dc09df115f18fe227920f10a2d15772cac28ff28fe2e4b1ae11e160f2d), (0,
              0x1c762c4b1f490b7d15d40d851fda0b541fce13d90eee01aa073924ff24882af8), (0,
              0x2d980dd8132b252e245d09f532f613792ad41a311a4425f00bf429a721f31261), (0,
              0x1d500ebc305f2b111137166914c232ba2d73147728830ac90819110d324e2c41), (0,
              0x1cbc21de2e0f02551a4f2b0704b90197277e24eb1ec016911a411d492e3518c2), (0,
              0x1e980b741b9c089a1ab02cd70b4e0289150b1ea2169e03d513701e8621750fce), (0,
              0x259204351a2e25f4056d289d018b056f32ec140b2e4820360514028f22f527ea)], (11533, 11379,
              2308, 107)),
            Sum.inl ([(0, 0x2e12054e007d289c067d28ab2e3a310f20e314cf0471143f2011139f27000a27), (0,
              0x19df26c0032f22e428f829f02a6629c80e8c0ba91ba20ec1057626400bd70522), (0,
              0x144208ab138f039a25f9112e2a5c037b13c91e420864244a2acb11690530289a), (0,
              0xbb40fff0530332204ef335608a82037247e15161fe312251aa90deb213c1f31), (0,
              0x5d02eec2e0400d32a052d192fb40e342c9e1db332ce153013a329b916320fb6), (0,
              0x161b0bdf3030078e021b0fdd32132d632c461c620bac04d21dd82259230c017f), (0,
              0x25430f382b86293d270426a32adf044e24d005a62cc20eca07cc05b91e941372), (0,
              0x26c60e57083c22540ccf2e101e1d04a31e2d2ce626550ca41b97056025ae0dc6), (0,
              0x7ce0cb5053601ac1ef225e60332149d2a800921122b2a34306e2923126c0871), (0,
              0x12fb2d8a2ec531ff2029071d0cd900ff19e32c22100d14312dfd190d1e9a2175), (0,
              0x15892f0e2c3421242aac00c422742d4c0c5908a405d317a128080ff212880257), (0,
              0x1d82321f0ffb10ac074031ca1de2326824f4065d1036295a189312550f5f2707), (0,
              0x18d60605224019a922111bb623fa003c0f6a0b111b5414fb302716a828951007), (0,
              0x77c1ed60c4e1a8e12b8089e30f630c218760cef194d019c02910aae24643365), (0,
              0x1f3d070c143709f0094d32d207d11623206a0266156228381f900b690fe505c7), (0,
              0x2a6164c2fae09c7317004e11d5e24ed0245094b0ae21aaa23b32f5d1c0500df)], (6692, 11116,
              8207, 11690)),
            Sum.inl ([(0, 0x189a2fae12f9242b15f2069b06bb27410b150bf1024d32d119ab2e02128b0ba1), (0,
              0x2daf2abd2ad009880dc216fe0397291120141faa079f232d2ecc022a038b26f1), (0,
              0xd182f82130b32422b8c15883222156b0ce51b1f1c511f89183e2f8324932635), (0,
              0xfb10d972a5b22472e92100d0a3504492984258e1c4e06830de0159a077822be), (0,
              0x1a41308308c08e8105d18f92f8c27d70c530bff1f77303b033c2e2e0cdd06bd), (0,
              0x29cc25151a98334c00be019120d522271c6d20c51385024824dc24e912582cd2), (0,
              0x2c0817fa16a608330667312e154c122e0a421c29025817b2210e223830d9136b), (0,
              0x2a302f722381fa415bd0bf218b52ada18c930ad079b014212900f1630af1c06), (0,
              0x2c9a323a2571106f0b5525f32c460d660e05199b2ee0091b1b8e232b10c51abd), (0,
              0x18b32da40b932cef2ae4200b1f0700f521d91dc108702c240c6a1d7c256b0065), (0,
              0x1ce1049b0841167111f504be1395228f15742d6c26f308c806f62af80ff62446), (0,
              0x1fa0331414702ec82a4531241e9929dd17fb03ce05670175073620e11eb12820), (0,
              0x214a1a96045420b7099c0070030f24de1b4924c9079c06892fd320aa1950010f), (0,
              0x16c6261617710a6b2f3b081d065421282411074a24cb1bf304a3070004e10f32), (0,
              0x2d4b033711d727632d932a832ccf28ce14332a8e187f298205341a4e206b1450), (0,
              0x214427e626b719d91ba521521dec195100c10b4b0ddb09bc17d00648218c27d1)], (8774, 3582,
              1330, 9539)),
            Sum.inl ([(0, 0x14b2e80335f09c711df0eba02d8226b31340cf01c3507c1310b295b15df0299), (0,
              0x4a40ee102cc2d2613bf141b243d071114953078030b2d87049e0da622ed1704), (1,
              0x12f1661158b222218a31676231c1032), (2, 0xd482b1a20940758)], (3807, 6710, 6080,
              9688))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 13154)
          ([Sum.inr (false, s45Deg2 8782 10307 12583 9922),
            Sum.inl ([(0, 0x14992a3e106f03832ea321d4311a1e7c02692ac6236c12eb27812b8622bb20b6), (0,
              0x7600b101c5101ba07ff16262024062c222a07e000631e6305fc1a6705b41dc7), (0,
              0x1caa0084037b26c914fb2a42077f158d086604bd22740c5e25f902e82eca32a4), (0,
              0x112727e8196a06592af91a0b25560d0614bf13e73051155b0fac0e8a248a0211), (0,
              0x1d1708f5160b1bc516c81a3f248e310919cc2b630e100a9f00dd236310411165), (0,
              0x1c8c2c4e21a1206323b1097226741270266c01ef0a8713691ecc03f50b8b0110), (0,
              0x25dd006126f7038e185c2cc9089d10f61e5f261822ba1cb41d11057303340376), (0,
              0x5db0d0d004f175826d21f980ec41a840ad30b6b1663077c17480ec9186d2233), (0,
              0x310c27110bf717cf183f22282ba622c30fcb22e926ee246f2f25012601272540), (0,
              0xa89046a1f4a07fb1ade29fd142b18152c5823c9204c26ca319e2c131aa303b5), (0,
              0x2a11253007227eb27922ec231c002c220e5082d0f4c032204be1dd41d60294d), (0,
              0x7c724b41d9f1199088d3238009107d7265602d7103a226532011db5332316ed), (0,
              0x25e221a525ff10e5161627a30b8213bb1d4432cb0fa803c12b2326790a832bea), (0,
              0xeca192d2068280c0ab21cf12f2521812eef1f432e9313b730880448137a1700), (0,
              0x19fd1036285e1515116e01e8046804851e6b2703248223ab002d1ead0ffb2f90), (0,
              0x26ce15fc016c319d22a0311e0ba706c315101f3a035921e5171d192b2b142921)], (167, 12774,
              3491, 9392)),
            Sum.inl ([(0, 0x1b912b9b01600257228d02f41d450b2808540a2305012e732f490bcc09ef1c60), (0,
              0x16431aec2c972d6a1f492d6303791f7106a02be91efd1c2214d33078090b12c6), (0,
              0xa1d09132d7731a6303e1ec300540a1001841e900e1a1f09263a25f920a01d48), (0,
              0x8781db70ac110e628c4159a224607c21f0427f42421135d0e5d102b01f70c6a), (0,
              0x2d9e2ff1270f2c5e31da00a916721bbb24a90594248323350b752e3c07613010), (0,
              0x18c9102e2a1e1971058104ca09262f8125ff090418b915b922832819306c152b), (0,
              0x19f42d4f29f824890738064e22401f63252319e52c702e4c19861cb90e821f66), (0,
              0x2dc01b9722fa041625192d5131fa05e11b0921d830b61c6707ea272d26ba2f8d), (0,
              0x2ee80caf179a0336021a170c12481740280f2eed054e275930bb067b2cce1e37), (0,
              0x8161529037a1e5b25da235f0fe8088132562d6f2da8008426ff226105ed0533), (0,
              0xa652d9f083226c605c7123d08f52eeb2ca9324b130108ea2d522784118216cb), (0,
              0x2735244e158e16a632fa205d28fa11a007c004d7159a2d1018e00b620b580687), (0,
              0x7db20c10cd52f7d27b90ec5293604d82b6a2ee9238309be0b120c8a18942583), (0,
              0x282403ef134f115d2a6e08192381325d2336177e2493065b002b1377292e1835), (0,
              0x2585289730310ecf05021f4a31eb03650f9c033713f91f7221cc23002936183e), (0,
              0xbb30b4d1e922d0e0f6732d904b224ce25772e5c0b090a1012b11f8514d91c9d)], (12101, 5633,
              11892, 5609)),
            Sum.inl ([(0, 0x1aa250b26b000cf299a32632ae80eb812d105662f3f25b213f527af33590b25), (0,
              0x14171f3c30d0136324af0bec25bb31040b650df2255128f31e4e10591dc22ecb), (0,
              0x33101f9d2851296f2d1a331c2f5923bf2993226d0b770762079e215016050d12), (0,
              0xec525a02612050b266e325518300d78271b2dd81a6c0c482a5b08c804e805f3), (0,
              0x2265243213b2128110402569137514592036244a1517219512ad233e2de02ef1), (0,
              0x6270b752edd271f23a608cc215e23a711cf177e16f40aa71e352423222d1dd2), (0,
              0x2eab2a652ded10ca1f5f21e9301222ec2565121f30500762152e29e63287023a), (0,
              0x1aa1f071d230a90032307b20c8521840a00259d14d011640dfc07cb00801b9c), (0,
              0x2bfe1c78050509bc01820fec23cd28ab25c6017b19fa218f0d8a2fc810d90de2), (0,
              0xb3c06b3043b1def16501d671d8a2bf22200295d253916c1144f2ded172d08b9), (0,
              0x1db92884202d2a9216f11ad13151206f156c2a9b2cfe261f0af41ef221551646), (0,
              0x4642c14306d328332131ac70a0217c71b1222de0af12881199a1d9127591368), (0,
              0x23c21c69232014432c41017114300bef303833140af7202c04cc0b8301a92aff), (0,
              0x18ec097914fa07c514960d5e1d3f0da50f1f1c57314c0c5c15481f2e03cc2b20), (0,
              0x16b20e4013f72b95137923cf1ece1af229e627642f3012711cd52a6f07641c09), (0,
              0xb59045432cc024b295e005b1bf931c92923198e0c942db6288106930d0c107c)], (1157, 3829,
              8816, 6115)),
            Sum.inl ([(0, 0x2b521921211a28fa04b60edd0e67071b0f99037b15dd21780fd222bb2009029d), (0,
              0xe8117ad2ee002ac0753031b189b17dd17562a9d2e9c13600dc933070f051c2f), (0,
              0x30212e1112762ee3086d0bd8179f204221391cfa05912ea228190ba40d3d2825), (0,
              0x3fd10c41dfe287f2939301721541fe31bcf008d287c0b071b830322149e074f), (0,
              0x2cc224f6114d1f1d1a6e22c82857268c175d29da305a112904a220b4010a2534), (0,
              0x140019e8004b1ec51b4b14352f5420fd1e1815de2b5628c004041df50dbc1a7f), (0,
              0x2c7d18b2134d270225382942216c1dfe066425ec029d32981c7a15c1179c1bc6), (0,
              0x215d260d325f059d09f917e8123605f432c42aa21f4e188b317c10c824d00386), (0,
              0x2be409a51be71e6c13ff2ed521461d230a6227b705701f291f8008170a39059b), (0,
              0x3280184409d21dc71576120b0731270023700ca9104c0cd20e2f21062c393101), (0,
              0x1618184d11ef17f217750df60dba104a11371e692e4605591477235c294c077d), (0,
              0x14e306802b3218052b8b1db128b028a428fe058f04a117670eba1c4425c70a8d), (0,
              0x6b41f750c7003052afc16f51c050f55256f32e6279a128f0c3a19850d0d0327), (0,
              0xe83333147426b72c881020316232fe15d81635258a131b0704305121a72861), (0,
              0x24b2289f25d50fd92ab1009010cf0eed0f472e4511bc29bb315f312f2be301dd), (0,
              0x1ff118552bc407021e030dac2b0823b030b92a480901223028df28b02e7c2a48)], (11617, 1398,
              5608, 1071)),
            Sum.inl ([(0, 0x2cbe29f429b21e6823c41b5e24aa24d30fc22e852b3b2a7307b9034f22e632b8), (0,
              0xa8916b01ade2ffb2da52ea216ad200c1c842e63180732de23f327ea30a827c7), (0,
              0x2cc01a4e0e8811bc23bc0fd715dc2dc726fd19ef0f6918e9229a1694151b00d5), (0,
              0x7291d48066029c610852fc31e9211171d9f000327560c9b14f8216e18df2cae), (0,
              0x1e350589115c24ea28bb31141de7295d070f0a1a2cfc2d661080111732da23ae), (0,
              0x1fe80e83319123ad0b6a08b1019d29b1318d156507fe22350fc31f8a2425078b), (0,
              0x1d7710772e812f16175719b2150a231506a92ef10b76148c2a0927fa27e40231), (0,
              0x575195f0688183e25f70fed0e1616f42e102b8a260c2ccd29671daa167906f0), (0,
              0x9d317032f5c23e32c350bd025570ad6275e05131ba00aa909510c712eb91e66), (0,
              0x19e105e81c7525782701027e29d32a8f118e06d116d610e10b72246e2aa12281), (0,
              0x32f31e102f50068620a9145a035d23e62c4729bd2b5a1b1d22ee11170a630e03), (0,
              0x2b700941114a31bc082a11c112d0013f2c8c113824d924e720ba320a1c15331c), (0,
              0x3d42d3321f5132d2bdb176c138d018b09f20a4504502386230830c005322240), (0,
              0x2bbb0e41122521af2cef09a307dc13d312c10f8a0ae0109d0deb0ef201ba28b2), (0,
              0x183927bc051b10ff1160307200d1165d2f341ec815b32ff8279b2de708fb2b03), (0,
              0x2cc523a50a70068006db284614551f972222159020e910cc19e50a952e6b2c86)], (10974, 5869,
              12888, 5494)),
            Sum.inl ([(0, 0x15cc1c60133010d30c121ca6109412581d7a0a592ee332a608bd17ad1b642ecc), (0,
              0x25b70d7d179a1ada11670ed617641647165a2ac519e91ac1299d21f2178100da), (1,
              0x23a30c6b270902662a500df007470a2a), (2, 0x225f005c170c2432)], (4267, 10837, 7970,
              7281))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 3]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 157 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 157) ≠ 0 := by decide
      have h2 : (2 : ZMod 157) ≠ 0 := by decide
      have : Fact (Nat.Prime 157) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 157) ≠ 0) := ⟨h5⟩
      rcases hArith 157 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 157 hp h2
      rcases hComb.2.2.2.2.2.1 157 163800 323 1 269 151 291 0 ((124, 129, 67, 47))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((269 : ℕ) : ℤ) * u 1 + ((151 : ℕ) : ℤ) * u 2 +
          ((291 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 + (2 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((269 : ℕ) : ℤ) * u 1 + ((151 : ℕ) : ℤ) * u 2 +
            ((291 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (15 : ℤ) * u 1 + (8 : ℤ) * u 2 + (17 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 3] (s45Deg1 155 5)
          ([Sum.inr (false, s45Deg2 110 46 7 145),
            Sum.inl ([(0, 0x110091005a008200790026003c00300059003e006b000c0085008c00920090), (0,
              0x140047008c0010007200270049009a003f0020003f000b005700950098006f), (0,
              0xf004b003e007d0084005c0073002d0068002e001a007400360020006c0004), (0,
              0xe00850067001c0037009b003b00200068004d0004003a005600200027009a), (0,
              0x670095006a004c0023007500950010009c0056002600820050006d0007005b), (2,
              0x4100560039006d), (3, 0x260046)], (141, 149, 77, 68)),
            Sum.inr (true, s45Deg1 13 67),
            Sum.inr (false, s45Deg2 20 1 40 133),
            Sum.inl ([(0, 0x6c0021004f002d0084002f002f006d00820001002b005e00850014006a008f), (0,
              0x4c00700046000a003c007e00380004008e005a00750036008500500021006a), (0,
              0x66000a00700085001a007e007d0019002e00750039004a0015005800620080), (0,
              0x30043002b00760088000d00520041008d004b006b00130035001f00450099), (0,
              0x6d0030005800680072005c0035009c005d008d00240090008200650063004b), (0,
              0x2d005c0034003e00580089006700470075000a0014006d0071002800720075), (0,
              0x7c005200520008004e006c0008002e006700070068003e008f002a00820048), (0,
              0x6b0043003c008d003600980001003f00260030001100100055001f00180061), (0,
              0xf002e0045002b00050053001a000600510038000b003a0073006f0073000e), (1,
              0x7f00670026000d00080023007b0088), (4, 151)], (21, 20, 156, 4)),
            Sum.inr (false, s45Deg1 22 75),
            Sum.inr (false, s45Deg2 49 6 107 6),
            Sum.inl ([(0, 0x5b003c009a005d0062008600870071000900700066006a005d0096001e003a), (0,
              0x8e00970066000c0076001a0086008c0025007f009b0035008b007400440092), (0,
              0x9c0024005e000b008b005300760075003a0087002f00210014003f00860091), (0,
              0x72001200100078001a00190092005b006a0018006a003700450071006b004e), (1,
              0x7b002c0004006d002d00520063009b), (2, 0xc008100340007), (3, 0x8d007f)], (60, 38, 20,
              120))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 155 152)
          ([Sum.inr (false, s45Deg2 60 38 137 37),
            Sum.inl ([(0, 0x830005005300820038004f003000900038003f0088006e004e000e004b0039), (0,
              0x8d0092003b0037009c00720066007a00970021004d002800040062002a0051), (0,
              0x660095002500490058007000040023004f0075006d002400350026001e0077), (0,
              0x50002d0043000a004f0074004600490030002e002a00410020000c0033000f), (1,
              0x5e008d0069006b00810029001b0033), (2, 0x16000e0059003c), (3, 0x82003a)], (49, 6, 50,
              151)),
            Sum.inr (false, s45Deg1 22 82),
            Sum.inr (false, s45Deg2 21 20 1 153),
            Sum.inl ([(0, 0x57004e0060005b002d0075001d0036008300780036003100770072006a0062), (0,
              0x1f002d0060005600670052004600900039000a00030071000d002f00690037), (0,
              0x3700190058008e0073008a00940037001c00310007008a0094008d00530037), (0,
              0x36004600360060007f00080006008b009c00820024001c0029009700960099), (0,
              0x7000770032002b00810040005d008c0015007c006d0021003c006d00030079), (0,
              0x6c00440050006d003b006c00400044008a00510025008d0092002c0099005d), (0,
              0x3b0092003b008b00150003003d001f009500440074005d0077005900630018), (0,
              0x7c00640057002a0053005c001000220042009600320026008d0024005a002a), (0,
              0x6c00910013004a0029000a0013000b0052008e005500530010000300830079), (1,
              0x31001500960048004d009a007e000c), (4, 11)], (20, 1, 117, 24)),
            Sum.inr (false, s45Deg1 13 90),
            Sum.inr (false, s45Deg2 141 149 80 89),
            Sum.inl ([(0, 0x6a00210010007700380013006c0025009700570073001b006f009b0089004e), (0,
              0x45001800890061009b005c00370042003e001f002d003c0011004f002e0037), (0,
              0x6300480086002a00960079001c005f00250007000c004c005500470023002e), (0,
              0x1c0008002a005b003a007d008c00940043002d002a00130074004800420067), (0,
              0x5e0063002f000700570076007a00820023001000210080000800370001003b), (2,
              0x79002b0073008e), (3, 0x900013)], (110, 46, 150, 12))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 156 5)
          ([Sum.inr (false, s45Deg2 155 31 36 68),
            Sum.inl ([(0, 0x2100060055009c005e0056009c002f00610052007c00970034001e002b008e), (0,
              0x500049000f004f004400340083007f00800013001b0078003a003d0072005e), (0,
              0x510035003e0019005b009b0093008d0014008a00620078002b00180050007e), (0,
              0x33001b0010004f0015001b0065005e005d0090001f00370017008400400096), (0,
              0x98004b00610035002100430027007d0090003f0049004e0094007c002f0079), (0,
              0x93002200950068001800450068004d003b0006003c00250095007f00490071), (0,
              0x77003d0095006f008d0047000e005d0044008f00840034005e003200990049), (0,
              0x48001a00860014001c009a000b003100990029006f005f000c0004001d0067), (0,
              0x4500200058001d0084005a0057001800370049003900660026005a0039002f), (0,
              0x87003400580072002a0075008c0083005100200004006c008600720008001f), (0,
              0x50007e004a00670062009c0008002e003b00780054003e003800590060003d), (0,
              0x9b007000200075007e004b00770079002500320067001c005e007a00160017), (0,
              0xf00310052000e004f008b00160005007c006b002d009c0003009b0058005e), (0,
              0x380050003a0086002b005a0058008f0084004d009100330075001000440032), (0,
              0x320096003800190026004b0041006e00810066004d00630015004000980033), (0,
              0x290027006a0027009600520039007800250011005c00900066003d00590083)], (41, 30, 31, 61)),
            Sum.inl ([(0, 0x47003b0029004d006700860018008900540094002b005c006e0062004e0096), (0,
              0x1e00070046005700290069005d008600520084002000560051009100570044), (0,
              0x6c0045003a005400600052000c002f001200530018004b005600520045003d), (0,
              0x5d0090002b002c003b0047005d00810069000e000c00190040000500300070), (4, 148)], (70,
              35, 45, 125))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 156 152)
          ([Sum.inr (false, s45Deg2 70 35 112 32),
            Sum.inl ([(0, 0x13005e00130001000e0063000b001c008c00250035000d0017009a001f002a), (0,
              0x3500640028006500890087004900340010006d005000950090004100090074), (0,
              0x66007a0013005100660091006c0014007800780062007d00450016007e007d), (0,
              0x2600950052004d0017000c0016007b00700022005f0037004d004100920023), (0,
              0x4b00850029002c005500510065001e006c00270087000b0092000b0088009b), (0,
              0x57009c0046000a00460072008900590022007a0046007c00640057005c005c), (0,
              0x590003006d008c000c0016007c0021000f00900054004100840041002a0011), (0,
              0x800020000e00940026005000100037001c00180066008c000b00840005002b), (0,
              0x68007f0080008e001a0087002400380086007e003800840070008600880095), (0,
              0x8b002800230022004500310067007a0045006f005e003d005c0056005f0020), (0,
              0x66005300620013007a00120059001c008f007a007600610020008c00670089), (0,
              0xc002e0080009600730083007d001a000200100003003d005b000f0046007f), (0,
              0x66006a00240086002e0072003a0001008f001f0077002d0049004e001a006f), (0,
              0x39008e009600560011008f008f002e000300630043000d0026008700420037), (0,
              0x860059005f00820012004d00950072001a00170049005f00160097006c002d), (0,
              0x340010005100960054008100730072007e009900630005004900930018006a)], (24, 105, 102,
              105)),
            Sum.inl ([(0, 0x6c0030002900980047005600380066002400330049001d0027002300440076), (0,
              0x37002b005500430029005d004a0071007a00080026008400970085000d0022), (0,
              0x600058000d0099008f005a00320031004d0021004c002d006700850012002e), (0,
              0x42006500630046009c0064005f0065008f00650097008c00160015000c0017), (4, 20)], (155,
              31, 121, 89))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 9 74 153 106),
            Sum.inl ([(0, 0x17002d003800130003004b0052007a009400760074003a0014006000990061), (0,
              0x550013009b005e00350027004a002f0040009600050086009b001a00970037), (0,
              0x82001f005e000b0009006d0069008e006d0090002f007a009b0085007f0057), (0,
              0x340060005000040022002d000700300023002300420028005b008200910073), (0,
              0x8700540028000c0017000b000b004700310063004f00960092006b00130019), (0,
              0x1900880004004900320033005300170086007f00700097002000780024000e), (0,
              0x55002c008c00490045000a008a004f0080000f000800460094002e00700091), (0,
              0xf006200130026000a0026003e000400760004003a007b008e007500890074), (0,
              0x65003e00520036009400760010004a0057005f0098001d008a008b007a0001), (0,
              0x6e0036002b0092004800580096006b0042009a004b007a0021000900990061), (0,
              0x2e006c0014004d008a002100750018003b00870053005c0023001f00140009), (0,
              0x61005000640003005b00270069002300850080002d0057003100890048004b), (0,
              0x9400160065007f008c006f008f006c00950081005f00240054008b0048001d), (0,
              0x660049003b005900110032004400710047006e0014006300880072004e004e), (0,
              0x520066005f004e0049005f002a00070065009a001400270084001300810087), (0,
              0x72008f002f00620041004500560059004c003e001d0043004f002500070074)], (140, 15, 127,
              8)),
            Sum.inl ([(0, 0x82000900170022005e001c009a0081008d007a007b00520006006c0024007c), (0,
              0x2800960077005d006500450008002c0080003a004d00390012005a007d000b), (0,
              0x3d0078000e0003004b00920070005800720051004b00890022002400630031), (0,
              0x8700140074005b008900860054008f00710099002500560038000500150024), (4, 155)], (40,
              118, 66, 45))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 152)
          ([Sum.inr (false, s45Deg2 40 118 91 112),
            Sum.inl ([(0, 0x89005300590025004400750010001e004d004e0087005e0098001600220060), (0,
              0x4c0009001400600044000c002b004f00200075002700130004007f0095008d), (0,
              0x61008c001c009000170021002b007800660070000100940026004e00630021), (0,
              0x44002e0045001000050031005d000500920037008600600097000a002f0073), (0,
              0x570039005800250029003200560028006e003e005b001a0059002500670043), (0,
              0x570079000e0071004d006c007a0066000b003e00290050004d0048008c0098), (0,
              0x62005000600094001c00300038008c0047005e006900790035009600480062), (0,
              0x41000f003f00240081005700550004001e00030025004b0075004100030067), (0,
              0x3e0046002f002d004a001a0072000b00710031008e004000010083004d0096), (0,
              0x860003000b0096005c008800350015006d004000400077005b00920084006e), (0,
              0x2a00790030006a0090008a006800480077003d0015002e0088004d0059004b), (0,
              0x190012000400070095002000480097000a00340021008e0010008b00270026), (0,
              0x5b0043005c004a007600100071000300620085003a007b002100200060000c), (0,
              0x80003a009100860048005f0061001a0065009100050089008f007e00020045), (0,
              0x1b0076003e005500180075005f004f0007005a0067001c0019004500710021), (0,
              0x8c00290010006b00970052008d00190065006d0035003900280008004f002c)], (129, 125, 57,
              101)),
            Sum.inl ([(0, 0x28007c006200270022002e007e008d0058003d0036006400070089006c0091), (0,
              0x23009b00020021008a0093008a00870010004c004400400008009a006e005a), (0,
              0x1800420015004a008e0077002f008d007d00750037008e0086009c00680054), (0,
              0x4400720058006300480076008a006a008a0003005d00790076005700360054), (4, 123)], (9, 74,
              4, 51))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 113 65 36 67),
            Sum.inl ([(0, 0x7f007c0036008c00850016003a003100550091004d00890056005b00610015), (0,
              0x8a0046006b0010007500780084003e002e003700730061008e001e002a0045), (0,
              0x21008400500042003d005f008000050040007e007b00670007005a000f0047), (0,
              0x15001f001f001c0071008f001a00020070006d000a0047007f0071000f0041), (0,
              0x250022006d005100180046000900050083004700050021003d008200180092), (0,
              0x79004e0013001a0019001c006500540074004f0010007e009b006e00030086), (0,
              0x9800170094000b006500410006001000750053001400290044004a00410061), (0,
              0x8d002b00990027001000980093008c003d005a00650040005c00730053001f), (0,
              0x400087004200300072003800520032007b0094000e004e00370086005a0002), (0,
              0x2b002200930044005a009c00460067005200520085000d005c007600760043), (0,
              0x4002d005c001b006a00630043008c001d008700670008008c001d00860069), (0,
              0xa008c00060092004d008f0099001c00140051006c0014007e003d00110057), (0,
              0x290084003c001f006e002e0068005c001d0042009b0061008f006300730046), (0,
              0x1f005f003e00400020006e00700091009700600052001d008b003e00760071), (0,
              0x450080008400760092004f004e00710054007e005a00430068002b003e0019), (0,
              0x1a0087000700460023002900210067002f00550036003b00370082001d0032)], (142, 33, 145,
              37)),
            Sum.inl ([(0, 0x3f006d00200022008700880022007a0005002e0014009a0080004f005e0051), (0,
              0x4b008a002900510019005700240006008300360029004e007f0094001b0056), (0,
              0x540047004500380017002c0045005c00010067001a0061006a001e008c0047), (0,
              0x760022006e00980032003d00380012007d0033007e009b005d007300440049), (4, 124)], (26,
              29, 141, 36))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 152)
          ([Sum.inr (false, s45Deg2 26 29 16 121),
            Sum.inl ([(0, 0x82006a000a00180001000c002b0061006c002900770086007800410076009a), (0,
              0x7500730001004f0083003e002500980070000d0042002c006b006500450062), (0,
              0x73007a0023003b002b0067001d00800094008b008c00310096009400130011), (0,
              0x6b0032008e007c0081001f008b002500060070001200410060009a0017005a), (0,
              0x54002c006b00370095000500340036003a005f006f004d00960054004f0078), (0,
              0x95009b00420091007f0082004d002c0054006200300009000b007b00170061), (0,
              0x6c0050005c0066002c003d007700630058007a00620090003c005400910052), (0,
              0x990073009300860029009600720035008300210010000d0020005d00410028), (0,
              0x28003e003800540076002a0048004f002f009100370019008b001e00470060), (0,
              0x9b007000520089008b00260035000a000c0010000d003400450046007f0089), (0,
              0x76007f006b007f0017000b0056001c004e00330051003a0010004d0081002e), (0,
              0x520041007200570039003800160049000e0034006b0059006600460076001e), (0,
              0x86006f0081006a0091005200460090000a0085003a001e000d008900650018), (0,
              0x8b00290039008500870066009000130097009700440075003300020017000c), (0,
              0x59002e004f002c0003004a0012001a0063003f0030001600910032007f0081), (0,
              0x17004b004200030070003a005f0049000d00800057007c00030005008d002b)], (84, 6, 17, 74)),
            Sum.inl ([(0, 0x5300690021006e003a0027002b0012008b000a000b006b007c006500320094), (0,
              0x700400005003f003c006e001f003f00550074005500060014001900470049), (0,
              0x4b000100450053002300320056007b0063004c002a00440070007d00910021), (0,
              0x970002007c00080072007a00290084002a00530055006a0035006e001f004a), (4, 50)], (113,
              65, 121, 90))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
