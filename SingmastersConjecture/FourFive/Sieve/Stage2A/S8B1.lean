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
# Mordell–Weil Sieve Stage 2A S8B1 (Pillar 6)

Proves `sieve45_stage2a_s8_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S8B1`). -/
theorem sieve45_stage2a_s8_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (708301994400 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]),
      (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]),
      (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 12511 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 12511) ≠ 0 := by decide
      have h2 : (2 : ZMod 12511) ≠ 0 := by decide
      have : Fact (Nat.Prime 12511) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 12511) ≠ 0) := ⟨h5⟩
      rcases hArith 12511 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 12511 hp h2
      rcases hComb.2.2.2.2.2.1 12511 708301994400 526 1 384 378 513 0 ((8559, 11629, 9447, 7973))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((384 : ℕ) : ℤ) * u 1 + ((378 : ℕ) : ℤ) * u 2 +
          ((513 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((384 : ℕ) : ℤ) * u 1 + ((378 : ℕ) : ℤ) * u 2 +
            ((513 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (2 : ℤ) * ((0 : ℤ) * u 0 + (192 : ℤ) * u 1 + (189 : ℤ) * u 2 + (256 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((708301994400 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12509 5)
          ([Sum.inr (false, s45Deg2 8965 10847 9625 5213),
            Sum.inl ([(0, 0x22b90af21b3e2bc721eb21972c7c281818cb1b8716b1040c0af60c3e12ce197a), (0,
              0x61159e0a7e03c40ce908da08cd01512a3a158a1c4a1007220c2e2518b21b35), (0,
              0x8d827692176015e26c023742fc700e418ef07c726b51a5225ab064a11e62d02), (0,
              0x9b906cd01450d0d036d284f0e692f6d17690da706a62a3f1e4227a22ebb1c63), (0,
              0x2c300e680bc80bb827f6189605a7239e04c224c0148d2da31d4112ab1d800ada), (0,
              0x307d11db1ed71c2d20eb2fe22e8d15302e1310d909853021210a196a00e62913), (0,
              0xd90179c11891c890b2028b91a1d12f62e6a1d3c09bd058a05a723bb057c2442), (0,
              0x22d825c015581525108726340101144506241c891f98240412c81bd405341b03), (0,
              0x1ce00d8b28fd01fb2942256d1c5219040e2028dd264c2379245a1e9a1e5b1d9d), (0,
              0x27a1cca0d7a0958119a2a642f6c0866147b2d830d3a29ff0db023c80a842619), (0,
              0x149d0ccd26aa289321b4246c10062e2a116f2e6a005b0ffc021b15e800311027), (0,
              0x21592499003b185730de00dc06fb0acd17aa08ec0f0b147f20b91b502e1f0053), (0,
              0xd952e0f06231ab007ab07d90e7d1ac8194303fc04be24e6152c1b03201513f8), (0,
              0x9d7055414520cfc10590ef9081808751b1d11cf0e2010a402d1246f057c240a), (0,
              0xeba092106ee01aa026420a823b32acb14842c9f0d00088a107d001906d10831), (0,
              0x2b00188a244105010be209ca139e0367100e040327ee2ab6118b2c9c0f0a19d1)], (3246, 2268,
              9767, 6999)),
            Sum.inl ([(0, 0x2f0e2290200a1f4e0a9e25b8167a0f2b222820bb14ef266b2a3a1799109b2de6), (0,
              0x2b6c21b81ad9180716d8044309981d4d275402a40ace05ae00dd218e162b03e7), (0,
              0x296829b02bbd1fa8287a23c52c4616152813286b0b5203d50e6e15b40cf01c37), (0,
              0x181902762afb0d0521c71bd50514283824500686228e26b2204e194030132173), (0,
              0x121822701156114201b80ed32551176a26062a1b1ae20c8a06a528a02f5d20de), (0,
              0x2e14246010c61c3f0cdb2948081601a307b92eb027781cf10586255c2ed02d14), (0,
              0x303202e617322adb1290081f1d58073b19d325d019a812441fb912a202342149), (0,
              0x25361ed91d0e156b28831cc3213e0397105a04f205bf2496281f100e1b8c17f6), (0,
              0x13218370ec20df5285806d70ed6288b177f0fa80fc92b0f2598161e0c912e8a), (0,
              0x309f0390062a12b018620f41287502ed145f2e25082a12370d27291215321be8), (0,
              0x26fd04a50ec512e128ef224027dd0b122ee11db5084a25fe302d2b5d2ff10bdb), (0,
              0x2d2f08fb1e6f0a7430a30a0e26c209c724af2be91fe009c324da1edb30d72f14), (0,
              0x29ff070310002e4c03d90d4b1e120736206d05cb04d51ccd00ea047314d2014d), (0,
              0x16000b881af1063708680c0f058f1d9b00f7224425c4009621592735124a2bc3), (0,
              0x181828630a612d76231f2c5211ca1e380e1f2d9c25482df01ae425d901fc150f), (0,
              0x27742ea00777264405f719f529740ec902132fd720b9285b1b7109241c65225e)], (3410, 5115,
              6967, 10112)),
            Sum.inl ([(1, 0x2239202913541a761b31151812c1304b), (2, 0x1a29259e27540341)], (7994,
              9897, 3601, 1611))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12509 12506)
          ([Sum.inr (false, s45Deg2 7994 9897 8910 10900),
            Sum.inl ([(0, 0x1e3f24c410c8276e138208dc06ae0ad103de2f1e16b600901b812f3b1116180f), (0,
              0x191c217f1a8722e221d31f630c322f5722f71391110c03ba2c281e3d03cf045e), (0,
              0xb2c28520123274918ec27b411240be010f023e42cc5061a10e5156a248e2ad3), (0,
              0x305409621f68097923090ef0255a0a9a04191f5828fe2fd32f4a1cdf302c2a6b), (0,
              0xb112c2320c2212a2ba11663043f17ca0f6d1da70a492eac15cb0c42023e0691), (0,
              0x431ed62f69190f02ed1fdc18e11cf31328077e035025501f5c212e0c811ba1), (0,
              0x1f2c0170254d0e6e209011c103e527a41d211cf520a315fe067929ae2d4928ae), (0,
              0x2c782f971e7311c1018b0a7704e514912a1b248a1e381a1b11f92dfa075b157e), (0,
              0x165603ec2f1328862a3912aa1d8d014d1271144f02ae2a9f23202429078d0e9d), (0,
              0xaaa1e55235c2adb17fa185412a8206318bb0c672b2221aa1100046c090d2a7b), (0,
              0x2e8d1e2c19a9066801682c1d2e1b13c1108c19ed0019114c2e952c3c038a198a), (0,
              0x2ec11ea52690263617652e682314125c24d823d419991dfb047c2d8c1527086a), (0,
              0x32713c12fe5016a02f210792a6e26942f7c22ff095c27d4259f1480056a0eb8), (0,
              0x1278158f1bb714a42ad816912d1a1f8416080d581c3207bd201528b4044720f4), (0,
              0x2db4002017c81d3d2ab91bc71b3c2e0f309025d81324191b02d02b3b13782568), (0,
              0x1e08022611b22ebf2eb90a222206305b1c4b2f982b11137b12ca0d2a0ad12b34)], (2854, 8502,
              9295, 4848)),
            Sum.inl ([(0, 0x867286b16780d0f195e0d2d17fc046423ad12161c72026100d0118f19f323c5), (0,
              0x2a0027140caf28e412270c8127292c842ced2c931f432236097915252ce82d82), (0,
              0xd582a01309e158e26ec0006304417da085903581bae241a13ec062e22461e87), (0,
              0x1b6f2c99231c190d2f702279231927c6278d08f420790ca809a82b070d7e18ec), (0,
              0x2d3e27c60d9e212b200a26db1c54232c2d301240287d2b2f0e4102be2d170d72), (0,
              0x196519bf092a28a900870e222a0c1ac72fe0057e09120d9f2215169122991593), (0,
              0x26060dc002780c9d10d01508006608b92e3e106620941dc9115905900cfb0e0c), (0,
              0x2cf01a70076f2862023317422ee60ddf1d0a2cdc090a10e80ba60f8329301828), (0,
              0x145f15a207032d69061d12b604b61ddf105c28111de42881200e042e2607230d), (0,
              0x29c706fe028e2f2a2b470d301753007821eb125e14030d8303d1293704b6271b), (0,
              0xe2c185d2aff217c0c47084420d219062ff3001a04882de30b371af10014305c), (0,
              0x46406d2167519a6186004f8301824792ca428d62914201b191107b4001005e0), (0,
              0x2cf50b5e228612481a8c1ee623f11d2c08eb1c950f102b9a0714151720c01b9a), (0,
              0x217518d9278906991398215116220890261e2edf0b42254a0ff31a58086922be), (0,
              0x229e004f0a8000990da625af05920bba08bf17f1032d0865258d0ca02ab51c81), (0,
              0x284e03ff07b92efb176e1e8c00c511b52cf60b762a49150a2539250b238f11a0)], (3028, 2753,
              11729, 3975)),
            Sum.inl ([(1, 0x25011f8d1e36054711ae035f19e70aa6), (2, 0xff7235e0df6289f)], (8965,
              10847, 2886, 7298))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12510 5)
          ([Sum.inr (false, s45Deg2 7487 11381 5925 2679),
            Sum.inl ([(0, 0x295026324c3000219970f001dbf01212bf209dc056c18c415f00e8505821e5a), (0,
              0xba621f4024823522908281c1ece2402048b0f6415301a4108511e6d058b19de), (0,
              0xf7728d32ed512b22cb51d5c0dae08ba29a70a160f9b2ab006bc05860f772600), (0,
              0x2b41040f263f2a191e4121491fbb045f29942bdc30431c53031a057710720a82), (0,
              0x1266284f16530549198c0084098b23ae0777232703b206050ce40b6403cb02e9), (0,
              0xc7513202b3805450d50256c1fec220530de20e610352a380b041cb52a0a2013), (0,
              0x1a1b17df0ad11f0006d43076300d22482b8b04971710304518cc244d21c609ad), (0,
              0x301503e02504297820f3244b23ca0c5a2a5514831fa224890c6c062a2bcd24a6), (0,
              0x5a20bfa2eb92320307429a125cb0bc82e6506131fd012ec200f118f1f273049), (0,
              0x2b121671a5a0f57288e2aa815a11c692921160c29de303c2a49023f07a42401), (0,
              0x2e12203c04fc2b3f18bd119b1c8a04f10adb2c320689032e280f06da06ff10d3), (0,
              0xf6227b213cf0604206b07b52a9720f602521f6c22df2688301e247900c8022c), (0,
              0x92117de1f0b0d3115ee03b72ecc03422a131fc816fd0f5e038c131e0ac5057a), (0,
              0x13fd2571131e2b8105672ea725e215380226000926c1267f0b7d11d60f0b1d15), (0,
              0xcff0bcd15f407eb224315da11fc1fc81c2902d40aba1eba1000229113ec1c4d), (0,
              0x1a7e19b0217512791fcd22c0150f27190eae2c540ab909d2308c0ba02bd204bb)], (7007, 6452,
              9808, 11398)),
            Sum.inl ([(0, 0x1e82252a1a9b12ff23471d5812342477157112b6170309c821062cf92fd91bc8), (0,
              0x192317a32ef90bce19af107f271408ba1a2a1b911bab0dea058b1a6d0d5f22d8), (0,
              0x1f9e0f7a03a22bdc138a08cb15cf1356132720f4181b114d29ca0e0007ce0baf), (0,
              0x1faa2b0915b513920ab316e5187819e119401ddd1ee0000c23b901921aa401cb), (0,
              0x1b8e0b2428b6149b0c1514a3075f0d730aff123519a120e4044d144b184c100e), (0,
              0x262608a805d50ddf269e2f571d141c9a201f0a9b24f201bf1d7a1cdd04c31b4b), (0,
              0x300d0e2c074d143702af25e10fd308df0cd1228c23492a0e149b26671713100f), (0,
              0x215e2c1625fa11e2180f1fa80f731623001e0b39129d17771af705b614c61674), (0,
              0x1a1b0ef21a9c1f112216173206e401e707f91aaa089d06a4267c16c42fc12170), (0,
              0x24600f711a69141a20ef03b8127c274c146b273e1b6919a30d1e17c923190fc1), (0,
              0x11d701b70cc9103b058d20f20b3c22d00e7f0a9e1fef229e209a23690fe3221b), (0,
              0x8442c5321f308841cb8164709762d280a44269018320a030bf61e3e1ef919ba), (0,
              0x938182f088612df06940d372c1618100e530ab727681979143b0d6f0ce60c10), (0,
              0xc6103152fed064811ad24d721c91b56186e25d41d9123d20a781e66178527c8), (0,
              0x48230511d491092070c1a2f0fbc2917255a15811a2919ac307e140828cb1426), (0,
              0xe1a23410a122cbd15330ec104f4223a0b2d033b12100b91108a18b61fb10d59)], (2937, 9099,
              482, 705)),
            Sum.inl ([(1, 0x1a2f1ce5065523b91f9721ef1e4e0a6d), (2, 0x166a02b127681b8b)], (5141,
              9889, 7831, 4654))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12510 12506)
          ([Sum.inr (false, s45Deg2 5141 9889 4680 7857),
            Sum.inl ([(0, 0x1dff0d7424832d0a1c5a10c2095c16d40f4f2b141e9428d82bd7168630a200b0), (0,
              0xa642a392e5e183c2e021f1a1dd3045e18b7170200f323a302871c181ce9205e), (0,
              0xd5e22d901651d4402ae1dde1b720f4024d804690d2c1fe32d9d071d150d1e9b), (0,
              0x27b2198225232b0a051f10a3296d24571ef70d52120b13f10f28008d08b91254), (0,
              0x25b1203a264d22450daf060a1b8c1c7412c3292d178116162404096e056f26c9), (0,
              0x240a101806c728b62e3322f627b1095c06fc1fbd275d2804154015d81c211096), (0,
              0x1cf8068b0ce40f931f0807552b3f2b342108211402060eff01ae0cba127303eb), (0,
              0x22510158190012d72a3c0d930e460e9418b717602e591afa0f9c11020127257e), (0,
              0x1fd01f8b23b410701671008e24db1faa037500d923340ced16112b8328d423ef), (0,
              0x292324b52fb9000e162d2dad215e2b5f17bf1db3144e0828139e1d580dd717a9), (0,
              0x2b32156b1ca118130209305306132980162a2acb0a212e3f01d4174326e92e90), (0,
              0x1824671cc8302c1cb718c527570ba00a441da20844278d26a61dd818e2306e), (0,
              0x2daa0d9a13df11d11f07080b1e600c5909c008fe0c00064c03c4276322721b4f), (0,
              0x192501cc2d8316b11f7905de21f5201a068b249e090330dc00d60b4d30601d4c), (0,
              0x185a0c6a244504f70eb924352e7c29132de80fcf1e262408146f2f02203226e1), (0,
              0xc151ced0e4b05a52a7e11f02503163c1f3b02e91d87243b0f59309308641574)], (4963, 9788,
              3146, 10298)),
            Sum.inl ([(0, 0x3bb1f28234e01631ffa00cc245100a4154921be114c08db2f031da1110209e1), (0,
              0x2c84231612f30fdd04441f53137f1f1d23ba14610a6e2c27277930d81c0e2737), (0,
              0xd2f1b2713cc108916b00dc71cc005482d3e26e72d3b058007311ba40e8f236e), (0,
              0xcdc0c400347006e083e26272b0f17e80a6e10840f8c08550d1e287728762d06), (0,
              0x27142a3b2fb00700185c2e4d14281ca5110d2ddf0ec224fb11a8291a255021be), (0,
              0x81a2f320a9000531df208c418682cf4061b12b627fc2e4127e21b542e802d0d), (0,
              0x159a23e9296b2fde28f706ad1dcb247d2e972b6e1f081af324e007d72f100580), (0,
              0x93f24211acd04c211161c3723eb0c0b17580da11dc2101619490f7007572727), (0,
              0x74113010bab27c52238293a1f7d28f909301fe20b492e1114b90f5710641c22), (0,
              0x2dd09e21cfb12be010511f2118803c924b20fd10067115926562526102c04b8), (0,
              0x1d1613501dea06791d2703a9134f053002df27c21c2f24bf13332cbd191c26a5), (0,
              0x2e65225e0b13197c1e5817082f8d23ad20b01a012a0b18442cc60db906da0bf1), (0,
              0x40916b030781a1326891c9629ca232d0d8f1ea31d261c68103b03772bab064c), (0,
              0x19ec201d2e762e2627cc2d2629590ba9078d11a3295d16bf13361c2f184f11a4), (0,
              0xd081b5e2faa053619170ae91f5d1aaa19e211b40d1d2a1910ef0d2425dd2b2e), (0,
              0x16551c56113f02a82afb001e01291419168c18f810dd02cf24f329da2857268e)], (3751, 11991,
              9445, 12077)),
            Sum.inl ([(1, 0x164d283f12ef24640b60153917c704c2), (2, 0x125d2a060cd92d4d)], (7487,
              11381, 6586, 9832))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 8103 1115 4817 3089),
            Sum.inl ([(0, 0x28501ae907c122aa1ccd2647070e0f460204271023f128921b30288d14541c26), (0,
              0x1de41208054f29f40021302a24ce2f1806ea2a21224e27ea13f4217421c208b2), (0,
              0x7911ea0148e1757179d0e842c4a1e62155328aa299801c32fe8088b204f1240), (0,
              0x17681adb03be0d8c2f6c0be522a80bb40d760a43146d17cd0c3d035606c01121), (0,
              0x1f7f170624170d0a23c4002f0e7313a51e1d07a22750050607df1b502f612ef2), (0,
              0x1d9d2fad1ffd01ca1aa00a42210c22cd0fd5059c04c41747032d026c19db1ec9), (0,
              0xa2b1f8809852c7f23af0f4e1f502b0a12c3103b001f297009d12f92266a2f0b), (0,
              0x6815160167060f047c24e22b282ccc297f231b0fbf126c305f092f0b7b0f15), (0,
              0x22301df018a70fcd195f13211f3509a221ff0e430a3c238d2b40015d0fa42024), (0,
              0x221326980cd2219b1b6c009f0e0d2f3a1b052a950e9b149206182ca429f21d17), (0,
              0x17f005d62d1719c312f51e5d006202d1145325c92245252d308a21a9112f1230), (0,
              0xebe0d86174011ba120f02c70c6c1ed4246d282618981e9d057b02d928bb1acf), (0,
              0x29e909ec179207940a1f20e1197a18661272031c1af705a915fc20a4092e079f), (0,
              0x1f370c6f0d2a2d820140306c220e1cfd1d21282e126b2bf22fdd0a1306c925fc), (0,
              0x202a0b36300b26ac1e2a2ef5296c128523e1005a23851cb116df21df18160305), (0,
              0x22250ae9176a1b8d19761d0006ea21c62633204a1809174a262622362ef4047b)], (10020, 11903,
              7573, 10441)),
            Sum.inl ([(0, 0x3008129b1fa423250204221e2dd90fe516b90b462afa195b1546282f1c1403f7), (0,
              0x1b301b19003015de2d3626571054155b29600f881717052004e6222e250e03a6), (0,
              0x1b1024117ab156b087e28a61ea920eb15bc24142cdc2c750b2130182be50a3f), (0,
              0xf962d2414a3264d08ec1d5b1479081200430d6c06d51241067d2e91180b0287), (0,
              0x8a52283086916aa1c392fea1efb05ce2a650eeb10c9304c0b8c18db22df12bb), (0,
              0xf8c0735029f12d80d83274c0200129b1a0c1cc21dbf051d23591e6415aa280d), (0,
              0xd2408fc2395139020ee2f4a1cdc036b0c7916332b2e28d903f123a314021402), (0,
              0x14712c492f6a0072073226c319992a3503b00b55241d0d18117924ab18922a01), (0,
              0x2f8a177a1dbf101429af0b1115bb1c9113361f1b1f9600ae2ca8287224500f8d), (0,
              0x24f725ec29fc27222d4c0d8922a2000a236023d92b97195e14062dbc103116f6), (0,
              0x11731c86043f2e90028510a40c1d06e118db2a761c870d56160d15b6027d2d8d), (0,
              0x1c5f229e09741ebd00170598190c14a611c4257416d8277c241105dc1e7b0d7e), (0,
              0x19a208c3128d1b9604891f731b33292f0cab0214017424ee112c277108f224b9), (0,
              0x2d7a165401b623a60a652a6921ea163e1c4e2ddd12ad20211fb722fc18832384), (0,
              0x60502f9307d15b20693097b1c0619ae04d41de82f8a0d7001671faf29462fdf), (0,
              0x14271e87031b13c9076e13b420442c0d0e9c0847129715903091192027dc0edb)], (7699, 9126,
              10294, 3656)),
            Sum.inl ([(1, 0x2ca308611acf1e8a2a931a951ecc256c), (2, 0x198b0e250d320810)], (3100,
              3080, 3902, 2122))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 12506)
          ([Sum.inr (false, s45Deg2 3100 3080 8609 10389),
            Sum.inl ([(0, 0x25f10e3a1210045a12fe2b5829d00e562fb8204b0283145203d903b815c71d4f), (0,
              0x2722124a10a0135c2aa2239502a900451ce0174124711dca2d072cf60cef1a4c), (0,
              0x2a180e72303d102c1f3d036b14cd1a39003a00411c91039500f01d170a8f1e60), (0,
              0xcc804b3188907bc161100e21fc3016e0646048004382b6d2d950ea72d551101), (0,
              0x36304fc127716c614d821180dfc153b26d712a01ea0105722c62c790a9d05fb), (0,
              0x5e10b900a7b1d3b271729ef1ad106e5199f11391471239f18a6062b1d8e1d7a), (0,
              0x1d0e0fd4228f26e30c182f211410045b2d762b99292c11ac2538161f10351a9f), (0,
              0x160323cc15462f982ea504a91aae172d248e095f2abf0f6510ad0e5824de2038), (0,
              0x2f5330a0027b2b920dd7174813cd109f1c861fe007aa2eb6088d2d7f0b3203fb), (0,
              0x193012a217612853094a073b25261bba2f2513c8278f0f49304826e7264923ac), (0,
              0x99e2621255f20f128b406272c1b084b06f020e70a3c0a651c2524602dc41b34), (0,
              0x10e11c38166d21a42c03048d1ba101752dc5156008df159600c427ed2eb61384), (0,
              0xb021257161b128d0306081714b22c30299c152a252912ce0f7c0dd31e7b0794), (0,
              0x28491f940b90200a277815ab12f2174e14ea203f224004cf13f3003c04692642), (0,
              0x141c0dfd093a05d5304906322b340e14226718152f411ddc0fcf2fa8249b041d), (0,
              0x20dc10201d2c0a5e003722aa20ff16c212fa27782b302c8d17a104ce1cab279a)], (12102, 8585,
              10926, 3164)),
            Sum.inl ([(0, 0x1f321ce02915284d121d15e023e721621fa7050705872ed91af216701d7a27f9), (0,
              0x22ac058416602c4d170204bc21a82b4c23b00ca10efc278c0dc919bc00b2212a), (0,
              0x577112e0f091ada2d08288b0e7f26471b2f25ab30050fab1e1f0f1d1055288b), (0,
              0xe7d178d28030a1a095e1b781732251c2c07205e24c1173928851073166d26de), (0,
              0x2a3a0bdc0f6f183a24f1207d2e9a2329003817e52584159315bb235420b00de2), (0,
              0x152b28be0fd825530f981ac11ca911ca07d704ba249621dc010221d621fd0a08), (0,
              0x13140d2e015209dc0b77208e12b21e4b1a3408bc293213fc1b8f011f041d0501), (0,
              0x28cb27bb26ab19af20262c900aed0d85229d156201f70b1601232b2a04e728e4), (0,
              0x2e9f005a136e2e14107b09ef23271cfd1f432f252163094517f8024f16db0944), (0,
              0x6bb02e52d7f0b1818f21c09294c083e024323182f8b086f2f11132015cc0a90), (0,
              0x2a7d17e92f1c1a0722af019307041acc2ef20f1910e906ef03b72e9211ae27be), (0,
              0x21a60480248225dc1a452bb60fde1b8420a4035f07df0c7e1add27a52a5310fe), (0,
              0x28a6051c02e528a412b8287618f312e72c2e008b15172b662987221b146f10e1), (0,
              0x841054c20c620f029600107046103e32211234a064028f8281719ea2ddc1645), (0,
              0x2cd52f3923bf2f25203404402f6f09f7040c1a6a230206ca0d691cbe0dd62724), (0,
              0x12cf1dff2330233d1ebb2d6330c026de0852204c1ab22fee245310bc0a3917da)], (1961, 4388,
              5526, 8743)),
            Sum.inl ([(1, 0x20f50a7d1ab3193506010d8c152324a6), (2, 0x1f8b2e6305ce1851)], (8103,
              1115, 7694, 9422))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 5073 1311 5460 11881),
            Sum.inl ([(0, 0xdcf21690017115f2a6b128e0cd6188c29192fc403a71033224c18080ca20f56), (0,
              0x28a104ae0612214d0c142c4b2bcd2c4714d01a162830301a0df82e970b802e0b), (0,
              0x1a8b03780e89248900c40d9a05a328340fb5235b16ae1b980124083a0cc40a46), (0,
              0x229f267e0131276f2a001d8103600b3308d326d32b0b16412c670af500e310ba), (0,
              0x27bc1c461d401b2e1acc0bcb07af169e04fe03511867050806b0118d0b9c1dd8), (0,
              0x265d03b5150612e330962df604e4282104ef1a5623c10a0b1dc922082a250b30), (0,
              0x18102d1c23360d0e17211b0a061111d109b71b05291c00ce17c106f024671007), (0,
              0x1df2307d0f310b2925e5024d2b991fc11f87142602fc30a71b941d3416fd0594), (0,
              0xee418501d0c2cd713be09f1105c02d328af24cd03691deb1ab71ff623b6300e), (0,
              0xc162d100e0900310d971b0b186d12f50e82210015810ca822391c0d25ed2951), (0,
              0x15d704a908f527a4173b0fbb021421cb0198240c18c1159915c8000429f824aa), (0,
              0x4252871155e01bf30052dc127051f1517701e6613721fdb060901e019d71c6f), (0,
              0x1f0805dc0eab0b4d25981cfc0e491da7103c1c3801fb13dd121b21d30fa90daa), (0,
              0x25a161a0df01f222e2317b20b56133b0bc62c992e6a25d526f302e428312f0a), (0,
              0x1ac067421552f3e031806d61d88131c22c1014c119a1d6a17e10fec04992bbd), (0,
              0x15c2018115030c041b472fc4074f01851a30139d2e083056048314a10f6d0ebc)], (234, 11170,
              11830, 9114)),
            Sum.inl ([(0, 0xc8315882dcc0d3a0d911aa6240514f2074b0732107720620d4a014800602343), (0,
              0x27000a02252e0b19027c081915dc0b1f036329de14a60cee03790d7e089229b8), (0,
              0xf5726240981202528660bfc119724c12a2709cb279927b1304019550aeb1c06), (0,
              0x137086b139420e0145a0b3916a7158c0fff051b107205a604ab0fcd287d241a), (0,
              0xeb61a4b01b030d313180834107c0a4d249d062808922128265c02f42e3c26d8), (0,
              0x2ac7293516c90d9405e50cb1156c295a192e17900c9505ea2ffc127600251d5c), (0,
              0x1287260405ce267a067f2c4a00ce1f302f28149e2fa40a0b1a2a07981b891fa6), (0,
              0x1eb70c390b7513b908430d9a1527128e0bdf2c0b0fa01ba11924135f1e6a2e21), (0,
              0x18720b171d8707ed0a26268f12b02fa01ec8241f243329f22f3a12ed1eb308b1), (0,
              0x2dba21f205fb2a1e2317256b0b930f4f169216dd26110a45010630a8058c2187), (0,
              0x2687120220720dca022e088514aa0b3d252d125d1b30097406ce13a223fe1339), (0,
              0x1af14462e051d4e1974117413f53051140402fe2abf012b2f831cb22fc02b1a), (0,
              0x2f1d300207a013f302be04a00c390d270ab317550abf13f42e9b04d72808202a), (0,
              0x11bb0fe507bf0a9422420a0606c814c42f0b18c328ea1c8128e520d123051f8a), (0,
              0x246f1a65280227f219190de722e12a960c5b27f404f302ef186f287f152a25d3), (0,
              0x240eef04892ce002d60a8a2ca928c8032925a726881fec027102981ca6165a)], (3222, 10699,
              2133, 11787)),
            Sum.inl ([(1, 0x24a90d2e0506228119c7061b1a3e0b22), (2, 0x20d51b5e2d9911f3)], (3515,
              10814, 7027, 2651))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 12506)
          ([Sum.inr (false, s45Deg2 3515 10814 5484 9860),
            Sum.inl ([(0, 0x7cd1eed2b952a1912f700bf241714900eae07be224c0b1a11370607292f005a), (0,
              0x24301ba104042529253d0dd4078f140a2f5820f204c304ee2cdd1d7e2f881a47), (0,
              0x1336217521e2092310a12e2526661b9c269425631a40148b2b8c29e50bc018cd), (0,
              0x172c1b7b06e2263b2e87177423e630641ced0cb7046926ad19d60d3d2c8b2a46), (0,
              0x1363140b13492b452e4f025f17bf2c1b06f8292e17ca252409f10e101f640d87), (0,
              0x2f7b09d4089b171f01bb09602acb14230fdf18161e6f08461cd218151f500cba), (0,
              0x1628018612542aab17af1aed2ddc23df0c90120626a6209d26d3139c0ced042e), (0,
              0x61e03a1189b0b092958001826dc302a14e5084009f92ac600951ea31d880407), (0,
              0x1ddf1c3800cf30cf271f24d1105c2220296814421c4a1aea2db220fd20010ea2), (0,
              0x27a4302910b80f5716f6027d2e2f2b1e0fe41ee511ec1ffd1b3c1dc31cc0206d), (0,
              0x12d2067309032b9f1cf00b43087515352ba705810edf19a909fc1ddc1cbe1e03), (0,
              0x21fc23311496219f02d525ac1c0e19fa1a2a299e2dc5026d07fb18132be11ff9), (0,
              0x19970e5908741f25059f2e1c1c832a2c26cd08b5018b06582c87007e1c240f9e), (0,
              0x16d04341b352fe50c552b5a1853162c2bc52de70b40213209d2152d1bd6125e), (0,
              0x279227d11a4c16b812d1055b23e30d4f11c611831170301e26ab02a92b1c197a), (0,
              0x16102b122b1c06cb23b01d5213220afd18180cdb2faf2b4b06c0019d138930c3)], (3954, 2754,
              9827, 10504)),
            Sum.inl ([(0, 0x20c21f6f0a512fe1057d2fe505d813d907d603100508206a0c072e5d18de214b), (0,
              0x238617840b400bd617bc0d7a217518d01ea80a562e6d2de5251b1d260ddf04b3), (0,
              0x617044803ed225e1a050bfc2e2904450cb5134209212373265824bb001c0d80), (0,
              0x1588107d281516861a7e121b1f1417c50d3113441471183f20792cd2135e1b5f), (0,
              0x1eb704d8132630231b3f1a5b2d2204f20faf10211b1e0ea011722d13018706c1), (0,
              0x48025e012e9126501e606d42c01213527232bcd14920838165801ab17ef1ca6), (0,
              0x230811ee16cb210f1901156d1a9d099118c4143e1a0a03de306310ba2d5b0a18), (0,
              0x206c10df0ecc259828e505a105af228f269b2c4f0f90099a0c0608f51e361597), (0,
              0x1089123018c50d9724820dff12ac2c5e26a209620a8f0a5f1bad20ac2a871cb6), (0,
              0x2ea90d5c115215e42e8919e4222922331fd31d2e2982199a0d0a1f6d22452fd2), (0,
              0x1cbc02751ed71a132bf11abc07420ba1286628a82fa30fbe206d0d601f202f03), (0,
              0x1fb121d713322b562cec2ea91c692e5a24b60aab0ad0162929d423e62e2c0e5e), (0,
              0x146a23050ea911312ca1268a0c242bc317cf2e4a1135066e2f9c22d422ce281d), (0,
              0x95803a200c2171328cc0b901c41155e0c150a7230a31c8a1c18111b0fc62e33), (0,
              0xa7a1b2a17d8169814ab26f830ca27c3184f2ac40119131209cd06672dfa2c48), (0,
              0x1f2111000a240881172e08c619bf219b03622f172d2f148719c72d0c2e4625b0)], (3586, 10997,
              1610, 11365)),
            Sum.inl ([(1, 0x42725081472060e26aa033824862e9c), (2, 0x63f051e0f6b2fb8)], (5073, 1311,
              7051, 630))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 12506)
          ([Sum.inr (false, s45Deg2 8690 1523 10360 9649),
            Sum.inl ([(0, 0x11571791219f1e701dc7235e23510ff52fd121b80fc11e781d740fb115ec171e), (0,
              0xba029d908410f9a1ce20e2b1b8512f502a628c71af81a38266820c0083c25ce), (0,
              0x133a0e4d241b1b5a0abd166d14052fcc080709281f2e144d14400b9f1bd60951), (0,
              0x206d02e9084b0f151fb019b4212f1e5604f12c3e29ef12291c2822c424751bcb), (0,
              0x26aa305a137b0493283c1fc81b340b6d309b184e228a23b615f10d922f801e33), (0,
              0x1f220b3210d71ccc187a1fe12e4020022475046e14b518ec0aeb2a6516bb02ff), (0,
              0xb681995181021d7025800af1b5214d1263a2f0512b8228a2cc50b5f0cd91ba6), (0,
              0x192b1afa29880a1e303d2b060a4223b51a6f040c0db916901374294a2bcb2539), (0,
              0x1bb21a8f1f7f215008570377093e1cac0c8a04f109a8240e11162e90177713d4), (0,
              0x1a0a2b4f29441af015fd1fc8116030d91032127c188b26d01caa1b2c0ec22f4c), (0,
              0x1cf50cf3101b1c8615a6304803722450138e0dde2866028c29bf04c010140715), (0,
              0x1d892d51292512b8163c2403282910092c221d0a2b3500ee187c1d300afc238f), (0,
              0x1b880f1c1de9147713530a300d6c22081cf21d732a1112ed255a15080ded1c8a), (0,
              0x2782047202b4041908562adc03240ac7130f1b4b147f0d13084f09710ca4274c), (0,
              0x902298113c400132d1a2b24212d28651bd312e3243e2e3c270001720205272f), (0,
              0x7a81c8808bb2bbc20980c5b2062244d23d10f2c2369256216e71e0b09211455)], (453, 9130,
              10665, 9315)),
            Sum.inl ([(0, 0x9ea0ca009cb0159262502ea2e6e2ec8027908c60f0f02a716aa193d096a220c), (0,
              0x26e0167f30ad14a61c6a09da132323350230037b1cfb10b0030411480b460f1c), (0,
              0x2ed10b8b234c2e140568138e21a415451a062222291b14f913d329be1bab0ee9), (0,
              0x248d167214411c210de201b404f813ef16f225f62d4a0cb90cef1447245608bb), (0,
              0x85f2a49059614c5063e292c1a8b026e0e2d050b13fe05f621b721e1187a1926), (0,
              0x2b492c0d300d1bc42d1321460b2c1a851dd40dc10ef419352f90257a24e41b5e), (0,
              0x14e215b826ec042e210d246d287a23eb0e170e090f99181a1250238e16b60692), (0,
              0x1feb07cc10421a5c0cc62050048d136d109f22c8086500ff20ec1581034706f7), (0,
              0x2b57205d127e0ff82e8b19d3013b2976032b270024872cf3102f230004c913b8), (0,
              0x19951d9426c91aab088d26cd2e84127919e801e00a330d2830d819b524de21c1), (0,
              0x1a411ba82b1e2ae815450e8808830d351e6b0c2c2eaa2b9f28a606fa209c1fe5), (0,
              0x26a30ce32ca0234003652b410e8b05791baa253f089d11942eab194f032909dd), (0,
              0x188504f50ff8224a086b0e062df41530023b1306217125f61fd32e582e1925be), (0,
              0x81426040ddc2f87279f1ecd034915a920882371292e2e02106f22d10d4b2719), (0,
              0x248c28200467139a0f350f7e24c4261e0f8b081317cd07571c4703de091120c1), (0,
              0x2cb2120f120400ce12f72cc7068f1241272f0b35154800593001142c0b5e2815)], (1968, 9156,
              9701, 6790)),
            Sum.inl ([(1, 0x237b2dc002bb172c2e9c17ac212001df), (2, 0x24c3116409d2021e)], (686,
              5589, 4549, 12404))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 686 5589 7962 107),
            Sum.inl ([(0, 0xc43253309e61c300c400cb7138d16651e071e221f2718f81f361ad1296412e8), (0,
              0x70c2ce91c5b06911af020bb121f15220cc213f70cd703860219300005f03005), (0,
              0x205c0df601af1da6040f0e34291c0cf626a52b281e0f215c2c1b279f2d570569), (0,
              0x179211c118af14fd1460175d24d30c282c2d275222cc05731378188320c402e6), (0,
              0xf01244a2e0a06ae1fcb24682c4e1e2119ff20491f4b0e32167706f128bb2ba7), (0,
              0x1ac008d11f1c1fbb184c23ff1a3a0a7f2d692f0b2a36015e17460cee1bf518fc), (0,
              0x2ec41eea10562cc727ae0d500b17281e126009d121f91538231c0b462c832ab1), (0,
              0x293f24d60f9a0b322cc22399283020e52a2327721e0a187d1b211e5014cd05e5), (0,
              0x1e9117cd10ce302c078b1e2e2da011271bda30cb1ec026691a790e8c0c1618db), (0,
              0x2bd00da611022161180a113f01f930b723e21de91b4b2cd5117f1e172de92270), (0,
              0x8ef034e00f0092a265624d30e9b04e405530672163b175d21ce0dd61cb22724), (0,
              0x2491208d035d08ab09940c011aea233305ea14682e56025b01b805fb21db257e), (0,
              0x170507c918a8107013841aee0039224927b10bc4221927c730ac175d2b850f14), (0,
              0x11c20f4201230713231c001902261943189d00c4080d23781afc17f6084605bf), (0,
              0x93713c11f90184f05461c850d37026303f413c10dcf30c930d9183706381b12), (0,
              0x145a046006571a3504d0026c2fe91ef00de22a59295816ae175e09a629a90d2c)], (8075, 8785,
              7195, 10328)),
            Sum.inl ([(0, 0x304d19210b1230b62ab216b418a50c24174c0ddf1c7e258d113e1da923982ffa), (0,
              0x1579057a2bf02d3802501fa31b5a2e981467109e291e1fe5091f1bc307022f96), (0,
              0xea624df29ac2a4e156b0acb0e86237627900d0f00f20ec806dd2bc6190100db), (0,
              0xf131fa8008301670542016a09851a7812250b370d9510ed0e3d1a6826c300d0), (0,
              0xd4407e23006149712882c2e17451a9a02b31039262e18641016264e0acf1271), (0,
              0xdfe1d5a2311148d202025f7226029241b54037223662d3d29132be7093405f4), (0,
              0xb350d5b1ecc2fd31a4502c712f5203600c904cb09cc28d92de32ccd14850ef2), (0,
              0x2fd32eba10db15cb29e22658129c22122c3b2bcc2e3f0e8102801ec917720bb2), (0,
              0x225f034600530c1c2c4005551c1e2e6128e71086180c2faa299e239d05de0782), (0,
              0x177f064b115c2a6d2bc913820a5f2ebd03f70d6e0e69264b0410221b2190003d), (0,
              0x2c3d2aa02f8b15e8297308731ebe09dc10880b2e0f2a04090c201c991dee16dc), (0,
              0xfe017c702f601ab018a113d142a036c0a310ab70e7b29802d4018e126921a37), (0,
              0xf16215b09071e2b1c3a106519b116c90f4c30d810ed300e075501200c250ad4), (0,
              0x2a650207294c2dc60b7c24220eec0de70f222e501944002c03c00a782aa11a86), (0,
              0xe2d160a14be29aa1181228f2e3727142fa31dbf2f310d60205003cc1a7f0b1b), (0,
              0x6091e2f1f1f0c3f10991f5d2660007327bd0ef029270387149f2d3818510699)], (7152, 12040,
              7310, 10470)),
            Sum.inl ([(1, 0x1aff17cd25f315ef0ba429bf0811100e), (2, 0xbe9048c12b4184e)], (8690,
              1523, 2151, 2862))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 4896 808 1355 11652),
            Sum.inl ([(0, 0x1167239a109811481a9f1d2820be120f16a31aa11f152d94212126db2f8b2ca8), (0,
              0x13b2bf30908070909d216981bfe1904250021970c200a4c0e161d121f8c1bdf), (0,
              0xe7e1cdc0b7a2a11185c1313005c1132261604b30aec12f216ff27c510111baf), (0,
              0x66416b81d69304c06a82aa50d5f17ee1a0f1a9d1aeb263b080405661c641cac), (0,
              0x2b6614590bdd1f3d1a1a264a21fe2fbd30990e3226e401de187707b9069703bd), (0,
              0x222a1b152d2a1ba3279a1032026202ac04b6192505e71d43120104dc2725286a), (0,
              0x11612bae2f5b1a742a3e2afa082d1193039f0f531cf6289502bf020223401edc), (0,
              0x14c60dbd29192c8623f5210b25c628640cd50e022fea1c1723fa05a72b5d00df), (0,
              0x1a00003022382683261a03bc23cb06c511e1258f0e1e297f05c713ad25e01f37), (0,
              0x2afb17ff0877093a0aa11bf00e50148511030e190c9d28dc00310f18210f11fc), (0,
              0x696177815d9133b164a26d20c0f2181236901b124d41ecc19e114cd0dfa1b9f), (0,
              0x2bd05f72cb603281a0601d429cb29a02a1a06e12fb523f41ea028050c8f130b), (0,
              0x2bda1f722af2169021f1258a21f913e419e114c2293306972f2c0ed51d200a5a), (0,
              0x7be30c61fc52af82e872c3d2caa12d6241b222f08dc07ef1e971445180f13ca), (0,
              0x8da0be01857049c05fb217f1ea511ed09b4076922172ba326381f1f283c156c), (0,
              0x212621ce1e9d2e3d134a2b540f310b6b2b131f9f2d3d0f2404ba2add1de427f0)], (5893, 6303,
              5036, 1735)),
            Sum.inl ([(0, 0x145926b71d8b1a4722420d99048c2f461af928ba1e790e2c0877180f09c61b78), (0,
              0x40c1f1d0c2a24251a0508e00eef27351f8625900b442b430ca026d90be007db), (0,
              0x13e0179a111303071190116b268b28632e9b103300c5209411051b98192c1c2c), (0,
              0x29ee0f222a10199217c420c6296f2372156d24c212df10bc2b1726c6109d1562), (0,
              0xed418b4149325c71b630e3625a32228241b0ff222e42d5a25e32634044d13d6), (0,
              0x2555224e14851a4c037b201d2d2c2d151a5c2b7b09d52a5a19fa0693206c2b22), (0,
              0x189c15880012111d09df08f7131b112410731b132c2801a62a7f053720a82a6e), (0,
              0x19192f551cce25d7016c1d790e62044d1301218c2e160dc322f52d842fdc2d9c), (0,
              0x22d0b8328721c142bbd26241b8f0cf815762d5222151f9f2ce51f800fd621c5), (0,
              0x2dc327e02928081605ea1206073d2a860ec6304f00212f961b3316bd1b310ff2), (0,
              0x2a2a046a22fc2d561f3e255c1a690738048028860c3a2fbb21bf163319d1136a), (0,
              0x11c7295f05412a032cf61a912fc211a518e700620506281a0f332d4009d72fea), (0,
              0x236e20ab0a1c039d13c5073f01b3132e29f22e960db20bb12a280b412f682d31), (0,
              0x114013c908aa24da005a0b4e1005218812c6097e02a22af300b70d271dfc2342), (0,
              0x36706a70c7911822bd8060a1e0209150b1f1ae223b23066062a30d90af4047a), (0,
              0x15580fd3201b138f1b8a025627691e80272b11c10db9171f302a2105285f0aac)], (5399, 5463,
              6410, 1035)),
            Sum.inl ([(1, 0xafd07a921a320d107ab1fde18b30bf7), (2, 0x238d124c24c40d5a)], (11539,
              4023, 7863, 9816))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 12511 10009 708301994400 2 526 1 384 378 513 ((8559, 11629, 9447,
            7973)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 9829 10216 289 10039),
            Sum.inl ([(0, 0x186905242c5f0594108d13cf1f7c1d5d0a6b25d71d8d0052122a29b61d42236c), (0,
              0xc61efd11c10dd61523252f30230b6f210a26520d602f920b3b25c62bf21806), (0,
              0x20f52e1b23dd071e2a6e03432fc6083b1c7f0c4f2b94174f11072b82151e2ab5), (0,
              0x5dd13e51eb72aa0210d2aba092305fe2e392eda0f0d0e8c226d294a09460787), (0,
              0x1f25203a1c7c0d0c25ec0460123c2e460b8e033307bb09ce0a9e1b1a0324087a), (0,
              0x27af30221bb82b7d12532abe14a1004a18142f120a0117082779192821100fff), (0,
              0x186c2cf4173b040727fb26ca22dc1a70012b266e23cf18ae14cb0a46112925d9), (0,
              0xda063604700d7916201a871f88174d01fd068c0da8188b19e2250728ae038c), (0,
              0x2dcf104a2f031e030f3500ce07b113e529d50738203d23750a3415fc09f02bd3), (0,
              0x30561c31018718860c4f112d2d7f14cd0bce0ca21f861ba9008c2bd306211881), (0,
              0x201922c518d02ece1e25280f2fc00bdc1d691f8f07ab24cc13dd1fc90cb10c7e), (0,
              0x20600ec8135325990da9050624a727cc29401c0f1d0b09480ff21d4e15be018f), (0,
              0x29a40cbd2a5f1fe51ece1fb403470fdd2a6e20ed02c60674019316aa2d8423a4), (0,
              0x2fd516d5241c2c1d1b901616010a209a14f12e361604086627270f6f19660133), (0,
              0x4d126291a082052098a16d213692cbf13d32ef618b1061303d6232b256c14bb), (0,
              0xc3e0c700d5c2d940af8207504820005280314e12c8b22c9255f2ae80d9e212f)], (7181, 12095,
              10460, 7031)),
            Sum.inl ([(0, 0x2bd21c3f29d41c5e20b6272a07202f2f0095184a11d1113b058b106f2dc61ef8), (0,
              0x1e9b0e3e0be42efb15760ef82596003f20c30a550f2a1fa22cd215791ac324d2), (0,
              0x1591167b1d4621dd12011998071f04a1081830d811a8229a23a324242445013c), (0,
              0x43b2071195f3032173510ab0d9e01670794227610ed2b0107d521c51b5803df), (0,
              0xb21223b1f47309f0b8d1277241611e028dc0886135e18aa2b2e1b372d4c2059), (0,
              0x16c5058208d22ecd2bfe1f82004306d60bbe243e231e02472b150a5a0e942b36), (0,
              0x133c1bc718621f32297f096015661f4c1d5925271e4425cf222f0f3f1f6c07eb), (0,
              0x14012ebd2c2524f80e2626851c7f0c372d2c087204ac27c10cb3168b14eb0724), (0,
              0x1b63294b0e25098011dd029b1d32189c17f51074085f25d803b924d621da04e7), (0,
              0x25fb15202bf424b51b590da817da24b429d00b8b1f741e0e276e13f50aa32271), (0,
              0x242306161da123a5158a197e0f282e6004031df902ac1b8121c913150d2930ca), (0,
              0xd6002a5113f15a42e0c014a2cd12771213b14d8218d25131809013319ac1935), (0,
              0x4cb11b02c3902c730822e4b2cf7083424562dc1266b1ee60b060d152a26309c), (0,
              0x23611b0620ca0b3126861c5505c30d4b1b7327092cd22f911b2b18a806661f63), (0,
              0x25172ec01a890b9b0b67084516020be61fee141c24fd043b1a460ce513a41094), (0,
              0x16d609c9058d24682cbf13490d3c15801f330e620df32cca13f118910f1230d3)], (5566, 11857,
              7138, 3754)),
            Sum.inl ([(1, 0x19aa05d905e523a9209503b62e06222b), (2, 0x2cd8287f1dbd1159)], (8468, 77,
              4961, 1355))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 547 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 547) ≠ 0 := by decide
      have h2 : (2 : ZMod 547) ≠ 0 := by decide
      have : Fact (Nat.Prime 547) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 547) ≠ 0) := ⟨h5⟩
      rcases hArith 547 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 547 hp h2
      rcases hComb.2.2.2.2.2.1 547 708301994400 344 1 288 298 170 0 ((350, 174, 515, 171))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((288 : ℕ) : ℤ) * u 1 + ((298 : ℕ) : ℤ) * u 2 +
          ((170 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((288 : ℕ) : ℤ) * u 1 + ((298 : ℕ) : ℤ) * u 2 +
            ((170 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (0 : ℤ) * u 3) +
            (2 : ℤ) * ((0 : ℤ) * u 0 + (144 : ℤ) * u 1 + (149 : ℤ) * u 2 + (85 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((708301994400 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 547 219 708301994400 2 344 1 288 298 170 ((350, 174, 515,
            171)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 542)
          ([Sum.inr (false, s45Deg2 467 370 400 366),
            Sum.inl ([(1, 0x16a011700560120011d020701f70097), (2, 0x200001e01710156), (4, 217)],
              (518, 95, 466, 308)),
            Sum.inr (false, s45Deg1 12 126),
            Sum.inr (false, s45Deg2 161 458 409 507),
            Sum.inl ([(0, 0x14f006001c100eb0114007901210164018d00210197007b017b001e017001e6), (0,
              0xe50080000e00ef014201c6001201a8007200fa00f6010d0216004d00bd01a9), (0,
              0x1b301b7009f01bb005501a90107003c004500f300db01e50142019c00ab0179), (0,
              0xa8019600bf00ff021e01cc019c00130160020d01880070006500f2008101d2), (0,
              0xbc016301600122021c00dc00ea018b0203001d00aa015d01bf01fa01320053), (0,
              0x107013c00cc018100f3015801bf017901fc012b008800050108002500a40006), (0,
              0xa8012801e1003c001f009a019b00cc00ad0089006101b7016500f100e8012d), (0,
              0x22001780049021d0124002901d70153014b0030011801250092019400e20037), (0,
              0x18a0181013101190110011c0218016301b101eb005c006000d501660163016f), (0,
              0x1ad0007004e016000720005020d01e5005400e50189009a01a90134004900ce), (0,
              0x1090026014200ed013501ab013601a200c201fe0123015d0005006102080116), (0,
              0x2160114004f021400db019f0173017d00c501ea0198005002160070009e0051), (0,
              0x203000e01ff013f01de013e019d019400eb01c500c5002f00b20207020801d7), (0,
              0x15000fb014a00c0012901c700a2021f00a401f0014601ff012300e800320088), (0,
              0x9b01d801a002090059017c0141004d00b60137008f01830004009a01a60005), (0,
              0x14b01ee00b201ce0103016f005e005500e4008900a4012c00f0016801b2006b)], (379, 12, 187,
              317)),
            Sum.inl ([(0, 0xbb02120039008301a3021600b201e7003d01520071009700fa00f60065009c), (0,
              0x10e01900024009901d5015200a10138000b00d70076002e009b00c301a301b8), (0,
              0x1ba002101ab01f0003a00e0001701a901b300ea0212011d0191010400e101ef), (0,
              0x1a80129002d00d900a1009800f1004700bc00f0005800ee01c0011c00d001f0), (2,
              0x1ed012100290211), (3, 0x64005b), (4, 545)], (545, 243, 471, 248))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 547 219 708301994400 2 344 1 288 298 170 ((350, 174, 515,
            171)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 542)
          ([Sum.inr (false, s45Deg2 426 268 274 445),
            Sum.inl ([(0, 0x7f004b00db019f004301c10172009100e601a0019e015b004c017401bb016b), (0,
              0xc9009d00fb0019003e009c009901af007600b100be005300c2007c00ee01ff), (0,
              0xdc019001f2012001e100dd002a0189001f0107010e016801cf021d01c70221), (0,
              0x50021300bf019401d600a8002d00d900bc01cb00ea01ec020200ff006e01b2), (0,
              0x113005a01860012009801b60100008f01a000d900f8021a0172001a00ec01f8), (0,
              0x1e1003700a0019f00d400fe0094020600c8002800f1014d0153016a00ea013c), (0,
              0x128000601db01b801640008009b00f800e5002f01c401740052005901610166), (0,
              0x4b006301e1021300cf0119020800a501fb003a00c3008500c1005f00f50066), (0,
              0x65003d0155015a01530200007f009c00c2005b004f01b401a1017e00870207), (0,
              0xb7002901c200230045015400ac016d0110013e011a0119018a0103019901c8), (0,
              0x67013701fa016e003501cf012c021f0173001300010022017b015f01f40059), (0,
              0x149016e005f00b101cf012001d301b7013801fe013f000100830024012f0102), (0,
              0x21c020e0118013f00700055016c01330194000c000d014f002f00be00da00ef), (0,
              0x221014c00ca0159012001b10196010f0158020600d3014000410088005201f4), (0,
              0x1d800f701f100e1010300e20133014f0212002d0155018d013500c401960043), (0,
              0x1e4013f013601ee001f01bf00c301f001a401690039008000cc01b201620077)], (73, 307, 449,
              381)),
            Sum.inl ([(0, 0x1c900a7013a021501f200f00008021001fc00d0019e014f00d401b2011b0154), (0,
              0x17e00a4002500b101af009001a000800081018200e7011800bb0024009700c8), (0,
              0x12001c0062017301c0014a01f90092004c0020019e021201a801820190020c), (0,
              0xae018f01c70107004c0217009300bc01960102016b013a01370065005600d9), (0,
              0x3010201bf009c003200e201ac0102013f00f20009007e01d6006600150109), (2,
              0xf901f0010a0119), (3, 0x18b01bf)], (235, 519, 311, 236))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 547 219 708301994400 2 344 1 288 298 170 ((350, 174, 515,
            171)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 235 519 236 311),
            Sum.inl ([(0, 0x1af010d005e020a021d01c90007006c014b01b200dc008c0016003601a8018f), (0,
              0x25005401f6003a01e901f3005d01f9013b001d00f3005d012b0073010800f8), (0,
              0x116019600a301870093001e021d014300f101eb021200870140017401cd00fb), (0,
              0x11c004a020001700023016a0179015300aa01a201db007a0003001b010700d7), (0,
              0x7200b501a0010401bc008501da007c007e015101100162007300e2006d0115), (0,
              0xef0134000200b9021300e4002a018201900212019e002a003b00ab01ce0121), (0,
              0x67017b0142004f0129013000ce002c0023009d01b8015f018300ca01d20093), (0,
              0x1ae01e200cb011d020a0032020a00430140017b010700180028000901e000ad), (0,
              0x660094012b0195018c00140217011e011601dd006d0187016f015f001400f4), (0,
              0x196017b0135007101eb0219018f00fd012b017a021e01cc01c5013d01f4008b), (0,
              0x2200218010e016b0044011a013400ae004c01d201ed003101ab01a7009a00d7), (0,
              0x790182017200ea0191012701f901010065013000e2005701d101db013200b3), (0,
              0x152017500ff017b01ed003700b6020e016d0222009a00a900be010001d90128), (0,
              0x120017200b3008b002d01a201c60116006301c0016801ab00020213002001bf), (0,
              0xa7012a0192012e00f40136008700cd007a00fa003f00de01f5002300a2004e), (0,
              0x5a0215001101e000500145007101b700a301b501d2011f00ba01fe008300b9)], (249, 114, 444,
              346)),
            Sum.inl ([(0, 0x60013a0060019d0075010e00db0027012d01a6002501b10005014001d7005c), (0,
              0xd20158018a005e00e60177018601d800a4007c00d1019c01b0008000e600a7), (0,
              0x13100a4010900bb011b01de01b000f6008c001200fc0010014f00cd013000c5), (0,
              0x16100360152010601d900a501b3019800bd004b003100f90157019b001500de), (0,
              0xfd01200166015c01d0000b00bf011e0091009d00fc010e001e01a0015600cd), (2,
              0x2200b2015b009b), (3, 0xc5017b)], (426, 268, 273, 102))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 547 219 708301994400 2 344 1 288 298 170 ((350, 174, 515,
            171)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 135 16 373 362),
            Sum.inl ([(1, 0x55007d0102014300ff015f002f00bc), (2, 0x8e00500042018c)], (66, 225, 287,
              497)),
            Sum.inr (true, s45Deg1 517 331),
            Sum.inr (false, s45Deg2 459 340 163 164),
            Sum.inl ([(0, 0x125016e002600680108021e00230099019201670026008600c2022001ed012d), (0,
              0x22200d1014700fb01bf004501be01e2001d014c000800980202017400300106), (0,
              0x1e800890133019d018e010b020500f801b300d5006900ed01ef012a004d003e), (0,
              0x10b00010094000101570198011401d6013b000301e6017200ba007b003601e0), (2,
              0x14e020e010b00cc)], (62, 32, 120, 94)),
            Sum.inr (false, s45Deg1 297 39),
            Sum.inr (false, s45Deg2 283 380 527 144),
            Sum.inl ([(0, 0x16d020100b100fb018f006600a301b701de01d6018501e001a9016800ab009a), (0,
              0x133019f01fc00d001e0010100f80005014700cf014f0099006501ec01c20054), (0,
              0x149011500830075017f017d00dc00d2001b00240126008b00d9014700bc0206), (0,
              0x7001df013701b601ff004f021001df001101e9016b01a2009300dc00580091), (0,
              0x10a019d007501ca00ce00c4003d01d40117013101af018800780196013e0026), (0,
              0xd5018f012e00eb01370128004a00ff003d011f00c001f30153018101e801c4), (0,
              0x4c00bc01af01fe007500d2000401820208007f015100e701d20084013c0130), (0,
              0x1cc005e017a00ba021201c201ff017401fb01f30028011a01d30143010a01cb), (0,
              0x1f400360021015d0069015900bd01b60066004e01ea0130018b0075017200fe), (0,
              0xf20077017a0081012f005c01dc0054013e0187017000910120014500fe0122), (0,
              0x2000170038002801b201880193002901910121011b010700f5019200370006), (0,
              0xf0017e0180013f008600e10009021d0222009600440103020c006d01c301b3), (0,
              0x1a000cb011700d101aa011900c6016a01520068001800a200c101ef01390192), (0,
              0x100069008900e90005008301d70057003e01e70207019d020c010300610185), (0,
              0x20d0170013d018000e50087011400bc00e4012c019d00ba005b010700820061), (0,
              0x119002601c301c4008a0190002600e90077004f020c00ad0178019700f001d0)], (267, 172, 13,
              89)),
            Sum.inl ([(3, 0x7501f1)], (487, 244, 283, 304))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 547 219 708301994400 2 344 1 288 298 170 ((350, 174, 515,
            171)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 24 250 98 468),
            Sum.inl ([(0, 0xf100da0154007700d500310009002b009e006c018901980034011701430039), (0,
              0xf00fc00c601f70166014f015c014d01d6005701e201c30018007b01d301c4), (0,
              0x1e1016e020d012001a70158000f01ba015b0125006600bd009500fd01b100da), (0,
              0x13e01d701b60160013c01d6013a00ab01f500bd009700a5022201a6018a00cf), (0,
              0x3c0089007701ef015701b90135001c005d00fb002500f20084010d00dc006f), (0,
              0x113003a014600a2006c00af019b01d10098007500e3002b012500d300920070), (0,
              0x14b011501e30189003a00ea00f8017900cf00d9000701d4013900bc00c10106), (0,
              0xb4017601db01b50012012800dc0198021e015a01bb019e017b002000db0154), (0,
              0x1aa0195018601ed009901cb0174012101760118011f01f6014701fb00d80064), (0,
              0xf600e001bc001c0151001b00240188020d020401050086000100a20011009d), (0,
              0x1d9016701500173002400c101e0018a01e7006b0090021f0023014a00fc011f), (0,
              0x188000701ce0058018d018001f2013400a300d101ab001e01e800b7018b012d), (2,
              0xc1016b018400ea)], (385, 182, 544, 162)),
            Sum.inr (false, s45Deg1 525 73),
            Sum.inr (false, s45Deg2 468 508 24 307),
            Sum.inl ([(0, 0x13c00d100bc01ba012c002900a6015f00ed0207003c01ec01f3011200e701ae), (0,
              0xa40207015b0132017400a1014a01970014001d0020000b01a000d001cf0032), (0,
              0x97019f00020221003e00cd006601c9014b0085004f000b01d9006900840200), (0,
              0x67004d00a501ad00820056014101770146007b009e00a001ab01530035008e), (0,
              0x1a001220031016e01b4003800a6005a009f0218001e01cb016301cc0065020f), (0,
              0x20a01ea01b4000e012900430010015d0012017700e9013101d301a201a500a9), (0,
              0x21400a4014a00ec002a013a001000450139017901b001f700370113021e020b), (0,
              0xbc00c40052012601990199011b001c00c3011e015e015f016701f20071015a), (0,
              0x196005601f6015b00bd0068010e0052001c0109009e018500550102005800e7)], (72, 172, 487,
              37))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
