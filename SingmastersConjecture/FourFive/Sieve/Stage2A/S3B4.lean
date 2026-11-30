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
# Mordell–Weil Sieve Stage 2A S3B4 (Pillar 6)

Proves `sieve45_stage2a_s3_b4` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S3B4`). -/
theorem sieve45_stage2a_s3_b4 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (30630600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 1]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 1]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0,
      1]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 2]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 2]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0,
      1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (2 : ℤ) * u 2 + (1 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 4153 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4153) ≠ 0 := by decide
      have h2 : (2 : ZMod 4153) ≠ 0 := by decide
      have : Fact (Nat.Prime 4153) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4153) ≠ 0) := ⟨h5⟩
      rcases hArith 4153 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4153 hp h2
      rcases hComb.2.2.2.2.2.1 4153 30630600 489 294 1 310 350 1 ((1246, 3589, 2594, 1832))
        h2 valid toJ hM
          (by
              norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((294 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((310 : ℕ) : ℤ) * u 2 +
          ((350 : ℕ) : ℤ) * u 3) % (3 : ℤ)) =
          (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (2 : ℤ) * u 3) % (3 : ℤ)) := by
        rw [show (((294 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((310 : ℕ) : ℤ) * u 2 +
            ((350 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (3 : ℤ) * ((98 : ℤ) * u 0 + (0 : ℤ) * u 1 + (103 : ℤ) * u 2 + (116 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((30630600 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4151 5)
          ([Sum.inr (false, s45Deg2 436 1815 614 3020),
            Sum.inl ([(0, 0xec201f20cea008e0e0e00b60f840b9602d50ffa070100b70558014c0ad805a4), (0,
              0x7210cd10dc70525064e054d0ace0a590a6c065a009d028a08220d470f20042f), (0,
              0x7c80be90a8900450dd6035b0b320b3702550a1a0f580dc107d10f9d0b380c4d), (0,
              0x8ed080e09dd099c04b403db022201460c3a0f400fd10a5b0e6403f30a8d0136), (0,
              0xf97071e02530c190a83074209450936047d0e410ee10c60002a08be055209ea), (0,
              0xdc30c4d01ec0cfc08ef0cbb042e052d0c34026b0203081e0fb90611028e02e9), (0,
              0xf26100b06ff0d0f0c4c03fc0edf0eb6028f08d50b07066701ff10220bdd0dd6), (0,
              0x37d0565019707cd005b0ac20f160a0206d70418092d0e1e04ef058104f10992), (0,
              0x55403d002670ce204d0018e0ec309800a2e0a6400040e12008107c40ac40863), (0,
              0x954037d04c001ed092903b701ab0b1a02eb0f1e0d4f03c007ed042b0a480aa5), (0,
              0x5210c610a32026f0a1703700613057405a80d9d06110dab08ad0a0f0cb60fdb), (0,
              0x3850c6d0ae60ca40eb0069904340fd4004e00a400770cd8048d0eb206a60d6f), (0,
              0xb2f0ee706340c3a09150b5802950bb9016001ea06360e6307d104b60713031a), (0,
              0x27c06300a470448003d079d03d90c950b33007b0cfe1028027c086a0d35029f), (0,
              0x9350a390e8d0da60545039102bb011f01c708b50f060ad60e590a42007208e7), (0,
              0x9520c840abf022a005001fc046d06930100101a06750c0e025d0a9907010d00)], (2996, 2684,
              1926, 2378)),
            Sum.inl ([(0, 0x85e05a305be0c1c0fbd0857013d0ca80f90026f03f50a7b0f8b066a0f7707ef), (0,
              0xde004a809a30820036a09b402060cbc0fc50b6b013e09c70d250b00048b0f8a), (0,
              0x3ce0271031507d500ab061002be054108920408020002af0ed4045d026903c1), (0,
              0x90f0b1d05d3022f0f37069b03f803f00c6004910a9108b00b6a072b0d5b0161), (0,
              0x6430fb20d860d1208db0522053a020a0fa20345015f03c008d70d7309db0e2c), (0,
              0x78c0f290cea01190ca0039807f10ba60f80081c0c820a1b06f20d7e034803f0), (0,
              0x25a0d7c02220b8e0e8e09a203e000b202f202c30de205c90e4309ee0c4605b8), (0,
              0x3d40c1800cf0256017403c2001405f00a510bc4037005650912080404090cac), (0,
              0xc1094d02420afc007d0a2a0f9a08bd0fb509f1027902c3028607850fe10629), (0,
              0x9e908e20eea03c70a82076c00150c0c0373029b0e5f0286032a045501d703fa), (0,
              0x32c099003720e9c0f020eef0c1a0e200bd905a4028504af01c2051004c202b8), (0,
              0x14607c0059600d00a6f02e20d0f10020a9209b9055608840f6603e00dbf002b), (0,
              0xaba01760c9208d40c3f0cc40c35011803e60e970144092e088c0d960a8a0ecb), (0,
              0xe760abe0a9a08ed0c170d9508b3058d0f5805be07140d870d8f04c50e3f0a94), (2,
              0x2b0bb00ace0f97), (3, 0x33d0123), (4, 2217)], (1352, 3976, 1864, 1831))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4151 4148)
          ([Sum.inr (false, s45Deg2 1352 3976 2289 2322),
            Sum.inl ([(0, 0x6750f4000f208420fce0123018508f205a9080f0df909fe0cb90f9305c90ae5), (0,
              0x8190ccc0b4b0714010309a50c75062e01e1015b068b0075090602ba10030674), (0,
              0x1038084704160ebe09900a7e0046006a01ae098e01170e5304c208a40eb50ca0), (0,
              0x1850f2003b505cd093704cc0b3c04de03850d8d01060d1a03ae04b80e16020b), (0,
              0x4f700f70e66087a03550f1a0ac60ba607620f9007ec0caa0e980b3c0a4003a6), (0,
              0x3440e2f0b5904c3050c0df606f30567091b04e10ecb0e8f0e450fab0f5b01e3), (0,
              0x2320e9a0c60073000d90d2f073b04a80cfa06ac0d020e9100ec096c0d3c0750), (0,
              0xaa40ca20ea802db0d8002df00a30ea804f00e1d100909fa0e390b04048c0dc4), (0,
              0x7b8067e024805150e870e07005600bf060006c00ac30acc0a820dca013d0e5d), (0,
              0xfc801bb0b220c260a040bad09e0066d0c6401ba085a0ccc0ab909a705760f78), (0,
              0x5df0b800c7205640cbb03660b5b0e500b0704b50fcd08c1066609910e630f7a), (0,
              0xa760ce20c57049706b5058c085f0eb906cd035905f302ce0dee0c6306ff0cb6), (0,
              0x2ef0b5a03cd0a7a0e2004c20c150dcf060c0d9e07fe07d0029f065d0e7c0eb1), (0,
              0x66303fb08b61012001a0f8804a1097a0f380b2704e70f500938042e067d0d60), (0,
              0xf3a0039057d080c0cf80f280ecf00fe01250d0404800ac803b605450885005f), (0,
              0xcb205610ecd0ebd027d0a14099309870da407cd0778086507ed0cf5071d075f)], (1285, 1893,
              3146, 1335)),
            Sum.inl ([(0, 0xf590a93025e0da201f2042602c001d904d9029c0db206920fd303e70f840702), (0,
              0x5cf0df60a790de10c460d9301220af0090204ae01490df2015903ce030b036b), (0,
              0xf2b082307c7099506720ff20a73018f00250d530a340be600db013203a20c0e), (0,
              0xb19025b0de50f3a0e4902a9036f07e60e7e0034072b0f0202d5075a0e0c0890), (0,
              0x3fe051005fd028004a208e70ca90cd607ea0f1f01770ab40b89093b06a30f87), (0,
              0xe4602fd0ac906660a6b00c907f50cbf016e0e500e550d5408f1102e0fab072c), (0,
              0xefb015004020a7d000b0bd802df07e3087305a40abb05d3091601300a020de4), (0,
              0xf810ae610190caf0ae1091106380d6a047106df0c370e0d02dd0ce901760702), (0,
              0x490b860f4b030d09c70d71046c09ba021705260d6e0b820390085c0f38097e), (0,
              0xc2d0f5f0abe02fd0fb602180bd2090a0e71007704ac056f030d043b0f7f0f26), (0,
              0x1f2057f0ef20f980e710d6a0266017f04f10fd9045b0ea009e00a4b0b470575), (0,
              0xc02068c0d89083b078d0d390b860cc9016b08fa0fc00c6402090c9904ef0490), (0,
              0xb510b6402a6012b024906560d4b058a058f09e501da103406130572086f0bb1), (0,
              0x4840a440e600140044404a1082802e00c92063208fb0f840f4108ba086f0a3f), (2,
              0x9202f0034c0032), (3, 0x65b088d), (4, 930)], (436, 1815, 3539, 1133))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4152 5)
          ([Sum.inr (false, s45Deg2 3543 1443 2199 3061),
            Sum.inl ([(0, 0x57d05890e60070a08ba076406020c1c0c38004801f208d7054e0df208cf01b8), (0,
              0x7330452096a09b20e5606d106f10e2d07ea046702bd084108d0064306c9024e), (0,
              0x6840dc70a7d09d4042e0857061f015401da0c1b0edc0db9079f0dc408cc0d8c), (0,
              0x11603b30b300ed90c1e0c6f070d05d806ad01440e9f0c15073a0e5d0c410e5e), (0,
              0xe770685027f0df008d5030d04b40ff10b3f086b02660eee02e90a94032f0939), (0,
              0xfb0aa60c9a0ddc09b80f4107b7021402f40ce40102036b0d610c08004e03c1), (0,
              0x600bc0ac80c0506fd03b80f3409ff073303590872087f001502440c450687), (0,
              0x967079f0da703640c340fe303270509090d06ea0561033e0f1f0e97012a0d61), (0,
              0x3b0c890bee023106170a58063803fa0ac102a5066a0186102601f500c30b29), (0,
              0x4ab0e80013a10380307032b02ec0810077b080a0bba08920d410b3700f80945), (0,
              0xe75070a04fc02530eb5078f060a059d0df50717052708d503cf00af07d00128), (0,
              0x33803b50a3900700a4d03c903b405d9078501180b0b0cb30e430eae0bc50879), (0,
              0x3b802ba00c300530c5f0abb0c990a6902d108370f8e0e2d011c09fb0da003e2), (0,
              0x1038070c075103600349011d00a40cfb0e4200f30192011000f906ce00740d39), (0,
              0xe530dd803b205de0c72080c04b1047a060403ba0aba0c9c0e300fe30187011b), (0,
              0xc8b03be02f5077f0b4303270fe20130069100710db50de407d509920b76054d)], (3140, 3647,
              2250, 1514)),
            Sum.inl ([(0, 0x24207fc0d85002900a705b306af091a0c7a0db6023609950797036009e00226), (0,
              0x69c04870f700aee08770ac804af0da70cf804590d2b04e30b260c810ab31029), (0,
              0x3d5086c015406740253029a0f660425071f05690e370c910c7909950e9f0b7c), (0,
              0x9370a6908a00c8c029105db0bb70e67009e0f2e007d096f095609440d020086), (0,
              0x64f04e807d208160b3e011202ae0cc00390007c05b9017002e700a9048a04ec), (0,
              0x6aa0f1b0d15070f06f30573047b0bf609cf03a90d900cd1036601f6087e0b61), (0,
              0xc8c023e0320005708d206eb03e4067308ba05d30bfc05eb029b0d550c110fc9), (0,
              0xf830a660e0c0ccb070b03e607e50c330df50bc50e3e0d8b06380d9b06d20eb3), (0,
              0x5ef0e3107f404c00f81087f00610222039f0d630e4104f30f2f0d4604a002ad), (0,
              0x9080a890de2010c063d0760098609be0cbb08a403ea048705980fbd091303e2), (0,
              0x100207e102650a8500f8001e0beb03d9037709110a8801b60d1908340dba0405), (0,
              0xbbb06cb0ce50a3303e201730f100fb40608088f0ce804eb0f1b018d0e1503b6), (0,
              0x3b30d22067a0dba05df0aad001a07d70bbd01210d290b2b07a404650efb04c0), (0,
              0x1d400c5041303bd0a160eed0cd70dc101700d5402c708eb058e0426026b0372), (2,
              0x48f0fc60a0b0fe6), (3, 0x90c0234), (4, 2503)], (354, 2190, 26, 691))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4152 4148)
          ([Sum.inr (false, s45Deg2 354 2190 4127 3462),
            Sum.inl ([(0, 0x2430e1608290a8d09a2063d016601b604bf06d10555083e0b5b03c10dcf0307), (0,
              0x870d6c03f40e120c5d0f8402f10b6407ab0f710c950ecd0cc3042b039f054b), (0,
              0x5f508000d7e0d0304010954054407b70aff0d80022a077906660c9b0c17085d), (0,
              0x51603fb0ce30dbd09d3074d06730ca70b64033c0aba0c4d0d3305d7045b02b5), (0,
              0x7750d800b0404380533003c091e0ff60a290e11058302a3011e039d00fa0a69), (0,
              0x7a00bd30ef7043d0a9e04ce07950cc500780594019f0f0e086602150fda0d1b), (0,
              0x45605f6070b03fd01bf047b026406af0f380ae6025c0d710e4205c90a290ef0), (0,
              0xfe096b04e708d701800e470eb109f201d40b5f050e0e3a0d7504350eba099f), (0,
              0x9e30c7b0d5105810bea0fb206a80882080900db06c90c8108c40dc805240d5a), (0,
              0xf940e090b27102e00730d610fdb0ee40b930a2907dc064a0fc2027a07ee0fd0), (0,
              0xb2605160b8201ef069d08bb06c40f8804aa0fe70012096804ec07820df60f89), (0,
              0x5a20a7b04000adf0b650a70030206e2027d09fb0dcb03b40fbc01dd0f210791), (0,
              0xf69006e0a36091e03110a4106c80f820c5207b8073e0b060915015902e60bfc), (0,
              0x102a055306fe0e8d054a08be0cd0016b0bfc049f0cf30afa07cc0b89013702df), (0,
              0xde000e009d70fa30eb50b250efc06a50259048f087b062b021f090b0eae03a3), (0,
              0x74402da06e101f404a4029e0c0c0cdf0f7e0a830e4d06690d220baa0b1b08dc)], (3712, 3128,
              625, 1816)),
            Sum.inl ([(0, 0x6fd08b607ea066603700da203a507470628103405410b8c07d908450c0d00b9), (0,
              0xf93036f0e18065a09af0afc0c4b0e26017b05b307ac0a3501a70c0d01f50a56), (0,
              0xd4b036c0de106a4060e0dcf017a09360093006304fc05250a76047709450dc9), (0,
              0x9dc03000b6c0a470f030ddf08e7074906700e640ca0068208db0a2700c50cb8), (0,
              0x4cb0a0b006e050a061405540b77005e03770d4e00d0011601480a7200ce0724), (0,
              0x39e02040b230a7008f60435101904380c440478013101890da6009c06310985), (0,
              0xa570f2a00dc077607c6038d03870d7b02ce04280dcf02e806000a42011809dc), (0,
              0x1ba0d09052b08ca0b8209b00d79005605d803f506f9076305550b4f02a907bf), (0,
              0x9fd052f07ae0e040f2204180e08083402440299098608060655013c02690a11), (0,
              0xed50a9002150c040a8409c103ba0b61093e073b0ebd030204380fe70cb403c0), (0,
              0x5350ad20ca2018c0fcc0b46024306aa0f2f08dd023201480760008404ec01c2), (0,
              0x65a0d6303bd097a07eb0b710f8900d9093108410b2d049b0048037e0f45053d), (0,
              0x1b3074b04a4007906df0d1802690b870ae608b308c20fd605df0f0e05290d63), (0,
              0xf1701c6027401720db302cd023d0aab0ebd0aa805d60fd30f5b07c30d320cc9), (2,
              0x69d0bc5081e078b), (3, 0xca10e2a), (4, 2237)], (3543, 1443, 1954, 1092))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 2863 2390 678 2833),
            Sum.inl ([(0, 0xe6e055703a702c9097d066c088d05710d1010180bbf091309b5004901570304), (0,
              0x5ad0551080607860c88020409c905b20c3505970db90e0f0b7e0db206840335), (0,
              0xf610039100803ab02a80a290db7093b0f3d0992013d09eb09ba03bd0cec0f54), (0,
              0x41607ef09a6064f02d00bdb02300831048c0b85073b0bfd042a00e2059f07ff), (0,
              0x1d1028001e804ad10000bf10a9d009505a80b8c098a08d50b9603bd0ee105ec), (0,
              0xa501230b32024b08e900560dd6002303990dac01410cda0dc6092305c00058), (0,
              0x26802b1017c00310d5f01ce033900ac04f40f61087506b20d030fd10a3b07d2), (0,
              0xbbe0cf407f90ea301800caa0c9e0a170a2e02f105030cfb07de0ad303d602f6), (0,
              0x18f0b530d4c0e81008d03c80cd30c6a0d090dce0da9087e08ee06f005df0498), (0,
              0xf90f1405de013d039204650a570548084206400cc104ba0f9b04980c4a0eac), (0,
              0x1290af00cb40ec7002e036d02100fa90e360fa5051b02670747096e0eb30003), (0,
              0x64701730bce0781063e069403f704270ffc0feb075f089b03b601820d5a06ad), (0,
              0x13f0d3807c8060a100706390aa80a5d0d2e06310cd30b6206f300f701f5058c), (0,
              0x2810682069508e701fb0a4408230ec00f980d6c0e0a101608c9061b06e90e67), (0,
              0xf3104a906da0632048e035402880ac606070c3d04a20e7a08e103a008ca0c50), (0,
              0x6a9065c02210f06004c01c7001605430c0b0bce08a3021808860d2b06ee049d)], (1136, 614,
              2160, 1031)),
            Sum.inl ([(0, 0x8ab02600ddd05b606e802960ff10a0f0a1408b40a190db70f240135076a0eb7), (0,
              0x9140d9d04a50868098c017e036504e00d5a061e0dd1012c01e20ac608250d0f), (0,
              0xa3c01580a820f3a0d6709d5010e077d0d050f7002e8086e0ed50bb90a29099d), (0,
              0xe6e04320dd10ed10a9e00e104c30b2b0c0e04190b6b0060025a000c018f092e), (0,
              0x1fe07800cbb0e13098c07f101f60fd6003407370e5a0b3205e3000b028402c3), (0,
              0xe350a5310080a4506e10ced04d10d710e1b0f5d00630fdb056c0bcc00450bbf), (0,
              0xefc06aa05730e2d0eb406130a9307e3069d0e450d8a0dfe0ee50e7c0c6e0569), (0,
              0x4d30a260c020c090d0e050905c5040f09cb00fa0f2703ca0a47100500830161), (0,
              0x8f203f701e0078f0fef04a20af3008f0efa08580ad20f810552071d07e2056a), (0,
              0x15f0647061706b200b603c90eef000e01e600a8089300cc02c70e0b0acc07ef), (0,
              0x683048201560bf70dfb09700799015f004b03e8065b042007de06720af10b92), (0,
              0xd4d054a0d9308e605ed05160da80e030ab306630ff7026905680cdc0c3f0678), (0,
              0x6d90b440434071a0095055e08d60e730b9e0c53082e0cbf0701011c085703ab), (0,
              0x464099e054e095e0c23046e045b05af0df3056705020ad70f5406000fab068f), (2,
              0x3e20ab40149086e), (3, 0x2330b92), (4, 1556)], (3136, 452, 812, 1586))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 4148)
          ([Sum.inr (false, s45Deg2 3136 452 3341 2567),
            Sum.inl ([(0, 0x819050a01f50e660ce507750b670a6700cf0f80070b0df1035f0ac802a50fc2), (0,
              0x1fc0688009a0b3e096b04c4041e0563049708f30797022108e801ab01aa087b), (0,
              0x55e0efe081e07cb055d0fc500120997095106810e4b0aca07b706c605cc0b35), (0,
              0xda807d00a0c060c0a460df20edd00530d0e03b9071006ee0f6e051f05410c7e), (0,
              0xf7d05cb01b60af4035f086309570a910fa809cc01190b210b4d0f3c08db0758), (0,
              0x47600cb096506200ab40a85097f04b60a560f3c0c400da3079b07c904e50234), (0,
              0xa7d07f201bf0914019500a4046d0faf00980ccc0e5900570db801550fce0280), (0,
              0x2a00ee006160da80c0b0f2200370ecc02630b0e078104540f7f09c506440e94), (0,
              0xae0bed0816061203650e090b5104060b2b00250a2e067701eb09ad0a530dac), (0,
              0x80d0bd90a050a2d06f20d4f02b3009101fb003b00f209020db90fe60226092e), (0,
              0x6490f1b0b78039d05040f020b8d0bfd01980c2f037a0e0309410af607c806cd), (0,
              0xe8e0aee0937021005da0cd003c9013c06d50a020dbe0d4e0a74067805ad0004), (0,
              0x8e07ee03f409970f1a0f9004540dd60b050fcd096a059d017e07790d5102f7), (0,
              0xf260873083803920908058809310d9c0383055e0c6807ad0928026a078806ec), (0,
              0xd5c0eff0c950847029d04c101f202a5044c0a8f0bc2010702640db607fd0083), (0,
              0xbe606d50bfa04950adf02850d18021c06830b4a080c006d0a2d051403c80ac2)], (879, 1157,
              3317, 3690)),
            Sum.inl ([(0, 0x6b5090d0fd00cc108a3041103d30b06052d0e5e010c0bb60f8801f3059909c4), (0,
              0xc8e02c30979066507e908770eef022c095c0106091a03ce0a4b095805880184), (0,
              0xdf9035f07290aa401ed0b950f0a0936022f0e3c01120b210300061c0c670753), (0,
              0xebb0c50088101dc099406b308cd08f000f70880095201c205c2100c067f02a5), (0,
              0x94004be02750daf06610cf80d6c073709ca001907080f8f10370827040506cb), (0,
              0xbaa084010060fa504240ac60e5f04470aac0a0408e2076b09c10e04032c0d33), (0,
              0x5ad0a9406b60d390f7100c4005b00ba030a004a095f07e706610dea06a902c1), (0,
              0xf9f01660e640273057c09c206510fa30cf2011b0378000c10110cbe0bd00898), (0,
              0x1ae0763039102ed05b00a070ae1072f090e02b404b401850e3704280dab0fdb), (0,
              0x417001c00f406ca0fa90d4e0b64004605010322094c0d770f54064908f50021), (0,
              0x34b0ef1093b0fa803360a9000bb0d610e4f05830aa80a16069d068e066d0867), (0,
              0xb8c06f70020006e096e0bde0a24091c0aea02de082209050b18081d0d5906f9), (0,
              0x7eb04d5100b04720861097300f80c480b640f8401c60f06044c012e0ba60d24), (0,
              0x2d0031609040c0100280ff50ab90b4a10060e1d0c30002b0cd7063e083e0aa3), (2,
              0xeba0e7302da093b), (3, 0x4ff0bef), (4, 2967)], (2863, 2390, 3475, 1320))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 4038 1501 731 3797),
            Sum.inl ([(0, 0x41e056008b803470c6d02fe0a0f0b39083800d80115051509cc0a3908fd0d50), (0,
              0xb9803ab0cf10656098d032c0c4f0fa50bde0e5408be0d510a39010a0e990237), (0,
              0x34b0ce7063104500bf8046c060505920f4e0fa404d802c107920f5d0af00733), (0,
              0x6340e1e09fb0c0509f60342009e0d8505ab05590a450fad062203cb0416048e), (0,
              0x2d40d5c0add0a2707d209140af90365031203580e56002007310de0040407cc), (0,
              0x1210d010e57012a03030460070700360954042b090c01dd101a068c03e80fed), (0,
              0xdc40d550d9a04c0038e0e7100ee045805350021098704b00f340a49099c01d4), (0,
              0x1f0078d0a4901410a2d03c90f930dfb0def07bb0bd80ec310180c2a099a02ab), (0,
              0x50a026705240b9406f107460e49021b03a20cf4100a033b0a64101907a9055d), (0,
              0x2370a3c0d3407d80366019f01f304ae047d06ea09c30ed50778025d097b0e25), (0,
              0x60f006c01500f6d049e040e0d8d0d850f730e4a0f8f0f4006460f680549084a), (0,
              0x47d0640096f0a3f00aa0bbe0cfe07a50e2a0f1d02f709f703630c02054e0430), (0,
              0x266046a0a1509910abd0ab90bbc017205c3061a00400f3306a904c1102d02ca), (0,
              0x7840b0004ce0ed902890b4304890138061e020707540ca80762006f0eb20e2d), (0,
              0x8e30d5f071c0a6c0d040614042a04000a40036d01c307bb0cf104ee04550db5), (0,
              0x4e009060f9e0b3409a60a0f0ee50adb0f890f210a4d0368020d0dad0ccf0341)], (838, 2382,
              3450, 513)),
            Sum.inl ([(0, 0xd960613012c0d8706ad0b5a04300acb0f91099103d10644015704f50ee90451), (0,
              0xec8102f0e4008ce05b200980e8c0400063b06ff041e04b203450d7208240135), (0,
              0x4a505de0d47069b0e7c08dd0aaf07f30ba9016d031c0c090ae4055504df09b8), (0,
              0x82706d7013e099104bf0ac00e1604160457091b0d45086a0d5c0faf0ddd0efe), (0,
              0x1a507820b0405d30a9c01c100dd016106690122067e042f07fc0ad6076a0887), (0,
              0x62e07030b6e0c7600dd006f0d970f3102db06c608eb029c0e5605000ec7067e), (0,
              0x6c401540a6d095b06410dcc032c0d4d0e46025a0631076b0043008d02d40be2), (0,
              0x8f102d910110e6a08cb088600910b68034b0c6706b40218032108b80c00048f), (0,
              0x8801ca06c104e501e40f300b4d0ecb0f88064c07040d4a0e57068c00e10ed0), (0,
              0xf0805ec0aff0d3701bd02b50a0407a00b680b880c2702440c230dc206260070), (0,
              0x9a402a20cf60bbd0294087007f30cb201b60fe908b404550c1d001e0dfc0bbe), (0,
              0xbda0272075a03980e440af5100b02c70c8900990fbd0e1c0ef100290a1a032d), (0,
              0x9e409050c2006aa01c7018f0144070e04d90db00e7b07c508690fe402ab0c10), (0,
              0xf60c6803400168057307f20e9d091d040c046c0e230fdf008707a706d50c64), (2,
              0x9b107290ac30115), (3, 0xa1407e6), (4, 975)], (1422, 1871, 2240, 1984))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 4148)
          ([Sum.inr (false, s45Deg2 1422 1871 1913 2169),
            Sum.inl ([(0, 0xedf052f0a0306ed064b0a160ed702c8099f059401f00da9086c044904db07eb), (0,
              0xa5205fe0692009200c008a802b00a0e03ae0d3f0a9c03c002d002da0ddb008c), (0,
              0x81f07750d22090902d70c95058a014000a30b0a0d7200d8065303490b820e35), (0,
              0x39005d709d10707003f09170e4a033e032009e001180c7504ba0ecb09ae03b5), (0,
              0x22405530099024b0c5e0e270aa00b76077701e50dbf041b0abb085305860596), (0,
              0xcc80c550edc035905db04df0aae084c0fa800960fd20f880be404b60bdb0cb8), (0,
              0x410feb066e0db704db0d7d0e630fdb00500fd80cab05f9099f03c304a3040f), (0,
              0xa74084801e4014a050d08ca080608a90a3a091303e908250f800b750b8506af), (0,
              0x913016c03aa01580e2a01a105d30fda037e099202e207c304270f300b560caa), (0,
              0x9e0101c00ad034e055904c1099507bf0b950ef107c009ac0054051c082d0ac9), (0,
              0x47306cd0c3d0124088e01f60e090fb501800a25006d055a052f0d8203640623), (0,
              0x9fd0f8a060a100f0dfd0fd00d5a04ff0bb106520a5b0fce00910d4503d30443), (0,
              0xcc702e30ac00b5a0fa9012e0e4208d5008902330f12046403c8071a06600c38), (0,
              0x1e80f3f08b80e3e087c06f7053a090c0002047804e0074704d70e4704a30131), (0,
              0x780bbd0b470b8402490e2a01c20c1703e20a6a0031098001e303050c0308ba), (0,
              0x9b60deb06950ac810251020013a065100fd04c60be10e9c03fc09d20b7d0110)], (1773, 1075,
              3176, 3467)),
            Sum.inl ([(0, 0xae002f606cb0c960b17043608d1022a0101013000690cd509d206bd02a60f70), (0,
              0xc840a5206b901ca0be40aee07560ba6093609130ead0ce00641055209b10105), (0,
              0x64048a01510d4009920f350d4105b802080b830c6908da06ca0e960fd50a3c), (0,
              0xea703d70cae01b004210840087f017601d6095d018301e9095909101016042e), (0,
              0xc1d074b03a0018b09c30dcb0c2e03bc039e067d05c10705011301e6062e0b48), (0,
              0x56600590bda0a5e0cdb086e0a8e09050e1705a90fb00c210bae070208bc0871), (0,
              0x2c0003c08f30ba40a48013a055e075e0db9068e0c5d02080764101109510005), (0,
              0x70f0f9c07db0261056904b70a430337045b047e061107900bed03010acd0c5e), (0,
              0x1120b9100a30e29013d0fbf0ffe0f7d09ca002701280aee0979068f00cb08d3), (0,
              0xd2f091e018f0067056d03ff093f0c0e0fad095e0b7401cc09bd01b70a1c01fc), (0,
              0x16302040cd90b34058309a304030d98075703040c3301c70fc70983073f044e), (0,
              0x7b205df02bd0bdf0f0d098d07550e440b180aea07260db10913073803240ddf), (0,
              0x12b0d1306600c73026c09f6076500750d0604b900cf0cb706660aec0e120a8e), (0,
              0xe6c0bdf0468028f0c2a0c7f0ff305cb002b0d4a087709ec06c0094e045b06bc), (2,
              0xd650ef2005b000e), (3, 0xcc606d9), (4, 1348)], (4038, 1501, 3422, 356))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 4148)
          ([Sum.inr (false, s45Deg2 1364 1251 283 3389),
            Sum.inl ([(0, 0x756057c04d40b5b071a02840f300cc406c403680f840c330134023b041f071a), (0,
              0x2eb0b0d034802ce0f0c04ff0c590dcb03430fc908290ef40fbc0d4b05d002df), (0,
              0x87e00e707eb0ee4102002e401a2101a01de0ee00a8f0bf00553023c0ab5033d), (0,
              0x7ee0a4b000c0b4c103506da00d8028a09f9077a0e3d0ba103af07f00e10025f), (0,
              0x8e808c80e61069a0d20042f054607c30aaa0be50da604fb094c005301f70268), (0,
              0x170a200fa602cf057901ab064b05ca0ed30c07092a0e8206690e3f083d0fbd), (0,
              0x4af007000c80dae018a04760996061406020ae20b9a0f7707040e700d1404d8), (0,
              0x5ea009b08320f120587054b0b0d0ef000f30afb0b010c2a088c0eea0e9b069b), (0,
              0x1fa037305060d9b0cae0d4d0b4c031503ba04a603b60f67001d023a074e07e1), (0,
              0xe170c7f0104027e0b9a01a507ce05b802c701d903370b0a0c6d022b06d00793), (0,
              0x9f00e0802f00221060001ec0e6e0ec4100c09450d1a0e4f0eab04210ab90d73), (0,
              0xbad0c4a0ccb054004050f3e08cf068b0f2405ff004603de00cc0dbb022803e5), (0,
              0xa1b0aba0f9300ef02b40de60b3400ad071506770c4805720340015a0cbe0672), (0,
              0xe9d02ff021c0c2d0d1a0d100dd903a10553088f0b37018d0f7a0e420506096d), (0,
              0x7540e600980052e0b7a0e470cb308ea03ec094c07e402730bcc0c42005f0d55), (0,
              0x4b1063b06cd06bc0b280c790eb9005807b7041a010405e90fa7024c0acf0b5e)], (3453, 471,
              3593, 2568)),
            Sum.inl ([(0, 0x86d087e06f300e007c90e730ebf02e906a107fd0c5d0ec80acc05b003c10819), (0,
              0xdd8095c0a020bea07f201d007150054080e00c002f709a40ca5048e042f0de6), (0,
              0x8f20e6304f10b8a028f0d5f045905510d3a0ab303e50fec058603ad0d100ecb), (0,
              0x1be08b50842085e0be70726065c062b0da60e060c1e0cc20a18068d08b5021f), (0,
              0x5030db804cf00150bcd01dd0d3c02cd0d4808950fb80e2d0e34038804c6034e), (0,
              0xb010ae70b14085d0bd70d2b08bf0bbe0f3f0a6c079501eb0ae40c8109f50ef8), (0,
              0x6100c570e3f040c01ae04ac04020ea30903088f0e5d0d850601064e03670579), (0,
              0xfa70cbe05a20f220a620348098d09b506c708fe08850bb80c900c1a012309df), (0,
              0xab6039b020c0a6c0d05096f0d3c05870e4e00d509c309d7059a0ed806810ab2), (0,
              0x1c20f3f05dc08bf0e850c42057f06350698084a01540f5806d4068e080d018e), (0,
              0xcfe00d303a00cd00705075701b000060166005005f50abc09f604d30ef806c7), (0,
              0x8e6000f0e290bc60340078e0aba0a0b0342067b0beb0f8a0a2a005204f20896), (0,
              0x85600f20c060eab0d6c0ec40cfd06c700d00e200f330b5805db0f9a00710063), (0,
              0xad10728031c0ccb0b990ed903c40d820c690d6e0cf908b9005106f7029e0fe3), (2,
              0x1220daa065a055c), (3, 0x44201bc), (4, 2041)], (1977, 1232, 2529, 1036))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 1977 1232 1624 3117),
            Sum.inl ([(0, 0x1037078a07610f7203bc0c0e0ea70b9f03db0f6c0af60bcb00330bf60807009a), (0,
              0x5b0f8a041a00f70f7d09f8018f05010d69039d0e9f0e0307680a710edc0a43), (0,
              0xde808630c1c0ba0052508f90539056a0e2b062402060d820949012800580659), (0,
              0x100b04720b1204ee00290d380e8d0cd208ea0326034b008e0ab9069d0a8f0b48), (0,
              0xcde06810cd306640b940bbd094b097800850c26029d03cc0a330ae70f4c0042), (0,
              0x101505370d22064106c907d6075006b60f1d0aba0fb504f9018f05560f36099e), (0,
              0xd860ce30eb80ff506580b2502b80b251037015609910fcb0e9304330b6a09a2), (0,
              0xd8e0cab008003f7017e02aa0ad50ebb0beb04ff03ed03cf011d06bf07770536), (0,
              0x4dc089a0745042c01550ed202c00bbd0ac50cea07ba017008980c780fe70a33), (0,
              0x9100edb06c70264063909ed07f90dc70e200d2a0cbe01d50b3604ff06780a9e), (0,
              0xf2b060806de0682053a0557006c0feb031e0b700dc40f7d02be0e650c830427), (0,
              0x8c706e7046104f9073c0ed80378075e044f0f3b0f1d04250d150526038d0eb4), (0,
              0x1be06290bf60c5e0ae5046808fe08b80c7b03fa064a0a1a0b7f016506860a70), (0,
              0x44005202b0070206470f9102460c3d0cb40a7406c50bb9058201d7013e0271), (0,
              0xe78063801bc00d209ff0cdc0ecf094f0a050d2507fa0be602a4061b06a90cea), (0,
              0x55d02d30bd109e00590013c07f3089801e004a50a4a0a8c02710df90f390269)], (2775, 3722,
              3803, 2199)),
            Sum.inl ([(0, 0x12c03a10871090b0fa00abb0d0902f00309061400680ca107f608980b380950), (0,
              0xbee09d00b7705aa06df0d6c06fa0d5f0deb0aa504c705b301a006eb08bf0191), (0,
              0x2c9065605110697068f042403680dc20939052d021c04b70151020f0f620a0c), (0,
              0xbf009d20cfc057a08a0025009000eef0efe085502b000160aa401ba0c380a27), (0,
              0xcb007f40d2c0ead03ed060600ed003c0d3401a10df5052e0d3d0b600f850c9a), (0,
              0x4cc03840c090d6b05d707780e1100cf0e6b088006820d10000e070804ec06d7), (0,
              0x92088b05920f5201c008120e9b07c6034102380bcf06c1001305df081304a6), (0,
              0x4070bdd0d440745049f03460bb703a30080031206ed0d640161037005f4009f), (0,
              0xcaa05f906fa024e00640e68032c03d60c000f7e070707e804d40bb20c3009e3), (0,
              0x19008bd055608ee059505cc0571006c094309e60ff9008900d303d2081f0506), (0,
              0xe3508bb02fd0a340062068d0d0a0c0d0a7605e70a59073e0486011f0dbc0ca7), (0,
              0x71f01b4092c0d2f0819062d075605a505bf037a0dfa099a0cc005fc0b740ccc), (0,
              0xfed0bf90a4007d50cc10f360ae2014b0a5c04d60c980242064c045d09d606da), (0,
              0x6150e3b01550b3807b900fb0be10e8b00d207b008f100b608610d6e00920483), (2,
              0x13b038d068a01a4), (3, 0x45b004d), (4, 3034)], (1364, 1251, 3870, 764))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 3127 8 1431 72),
            Sum.inl ([(0, 0x2b60cac0b3606560880093605fb0e3506a109e50dd10b8e02d7061d0d050aa9), (0,
              0xe6406300a8104050117028904c701240c1e0009093f04800d110f1e0cc20403), (0,
              0x9900c0809b90d140f000aa705570b0806d607a60f9906470c570e2000120cbb), (0,
              0xb2d0727080f0fdb0b380f880f1c08b500240ca0102c008703280a2b09cb0f0c), (0,
              0xaaf1036071a02cc01cc02c506fb031c0e0a0bd509b310040aaf07df0cb50b6d), (0,
              0x7b0000a0cf60f6d02ca07b9088003ec05840df20cef0c3a07a6017105f10efb), (0,
              0xfb404f40a370e180202028603dd0e2c0f5c0cfb01120b80044707c5077104be), (0,
              0x3fe0c5104bd03710c690284090d0aa6028a0dba0be30225099306fb00e80086), (0,
              0x141083f0e300a610c720588034900ec045b0e9d04eb05f30f81019b10140d1f), (0,
              0x97300980ba9088a0e630f760b4a0a040c58074705bf06b305cb080f03b406bd), (0,
              0xe520cc00b3903370a590a8906fc01c608b60f76025603e105dd001d08c201f8), (0,
              0xf6103d90a450eed003f0adb03d9045206fe079208150738042703330abd07a1), (0,
              0x43f04f102370c3e06e404a60a9b0816030c0abf0cbb0f77032b0074052b0546), (0,
              0xe32053404b00dfd083307a401ce00bb011104f90cc105320cfd012209c80cb3), (0,
              0x8301bb07fa067503e605050142076f0d4408470a680e7601b507190fac0476), (0,
              0x2e805880ae600d60d8a101502e101d607a60616094404810a3308ae0703029b)], (3964, 2790,
              4123, 2997)),
            Sum.inl ([(0, 0xf37038408b10ce1079b0c5d03010f5402b900c002040fa80f7e08bd05130128), (0,
              0xe6303b4073006ad030103600ca20ed90e1e0a3802060dbb0d310bae0f070eb1), (0,
              0xad50630088d01fa0cde08f60d3d026d0f4d06d206d7066f0775039f00ff061b), (0,
              0xc7d02fb0d2808d10f3c074d0fba0e7a0242066602b7047c00070fb8083708de), (0,
              0x102a0ecc0dd1004a0b340f9a0b23093f04d10f5007bd0a890fad0997094d0fe3), (0,
              0x6800e3004610ba906e30967025b0389021c024903890b0005e50cb20fb3001d), (0,
              0x2a800ac03fc0ae401d70a4c02c800150b6708700d4c0cff0354067c0a3904ef), (0,
              0xcf0074e03060e320c1107de022f0a390e060d800cae0f340a6d0aca0b6806a7), (0,
              0x4020cc800350d6b08c3059e06b30c5e015d0cec0c6a0d160cf703db02ef0e0e), (0,
              0x5110f2f0c790a3803b5075006c10345058e0a6100dc08bd0560027f095b0f24), (0,
              0xf6e06a102e80493031302d4082b049a01280c46000a0729085c05ca0e5b03af), (0,
              0x67f0b0601b50d0d0118022b0a030a5c08850d3307c50c9701370ec60e9d011c), (0,
              0x99c05870ef80cd4009b08e5102305fc03be089201411032058c0df10c640924), (0,
              0x2a20cf10446078106090a39048e0b5900a9090704eb0e740bba005c08630235), (2,
              0xd260d2709850aa5), (3, 0x424053b), (4, 2270)], (1388, 3773, 4120, 2581))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4153 2492 30630600 3 489 294 1 310 350 ((1246, 3589, 2594,
            1832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 1572 2498 115 2440),
            Sum.inl ([(0, 0xe140f8b0c19009f0e890bad0dd2050e06d7066b0fd30caf0889007e07720d09), (0,
              0xcdc0f5602370820005f014005b80cbe06890fd5054004f30de00c83058907b3), (0,
              0x8a3014f0f2909b50c0c0fce05b0064a0e6810170e22071f0ef908bf03c0088b), (0,
              0xa090c0e8d025a0f9105c9084106360a7b01110ca505cc031b0c3206fb085b), (0,
              0x5cd03a30ac208260868098f07190369074c045d0039030a096d01ac0c6c05ff), (0,
              0x9420f570f650a620ca40bc006dd09ea0dbe064c055806e805220caf0213029e), (0,
              0x169003a07c00a8c035c0a6d0b140d7e0a2108ba07ef0e0102ee00350b430557), (0,
              0xf2810380329021d0fed014f056f0e70056a0e34057c0f4e07f400560f6002cf), (0,
              0xfb087d0191019b0ab60dbd0f69047d0e8f0d6504c70954075b0a4c0fff0ba6), (0,
              0xd190721046c0bfa0fbc05d80bc506dd02da098e0bc80dd1053c0f5e04de06b0), (0,
              0x78d0ade07530642100d03b200ea049f010104f50d6705c601bd07820eb90bc0), (0,
              0xa8404f5026005e100a9053d074d03840c000bb20a650c7e0eea03f50f38052f), (0,
              0xcde08ca033d0cf30c6704d304d009450cae07c705b609fc00a902cb0a690eda), (0,
              0x359019202f20bbd0c8806e00f6707b6025a027702d00bd4053a0e6d0b510c8a), (0,
              0x1a009bf0a93030c00fa0971083d0a0a0dff03220b740db204d4086504cb05f0), (0,
              0x9500f5606e503e004c60ea0007007c20eff01680b5a064304d70d34004b00fe)], (716, 1450,
              3375, 2644)),
            Sum.inl ([(0, 0x7fa00b10f2a0b5c0a1701c3095e074e03ee0b1707000bc10384015104380fd7), (0,
              0x17c0c28097802e50cca06b60d6a065505170e3607f2069907cf0aba085903ac), (0,
              0xb5b01950bf903260cd3057b0e6107e708b107ab00250de60e01036306aa0581), (0,
              0xd410b600be206a102f30a9a0f1903e10bd00bce04f10334057f003100d10ffd), (0,
              0x39d0a5007200bdc0b880a2605bf0fd9032301ad05a10b700e3e0b3307f20930), (0,
              0xc8208460676006300c40b840b9c0b8f09c60172092800c30558089102700361), (0,
              0x76d090b06ca0e9202dd04d70507032f0f490f830cb30e1e09a606140d630526), (0,
              0x38406600d060256012d0a3d0af705b20f390fbf07f40eea0077067c03dd0891), (0,
              0x2740658090807ef076b06d40e010dd50ad005aa07f100e706a009c0009e0cda), (0,
              0x4710eb60b5905110cb7092301f50061061c05b603fe0f7c07c80eec0c810683), (0,
              0x9f02f40baa055106c006c706e6048704c906a503e60fca01fc0af102f90975), (0,
              0x1b9008401c20332015f0af006a7001d0ba6020805f7070804e703eb0971021c), (0,
              0xf160ddc0fa101dd0d040c8c03f108850e4c0427017f02bd02c8068302de03fc), (0,
              0x99b06520b4e03f0051e0ecf001c0e6e00520c470e9905360ee6097f07640f25), (2,
              0xbf8003210120fde), (3, 0x5940d54), (4, 3545)], (811, 3005, 2914, 3455))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 1]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ),
      (0 : ℤ)), [0, 1]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (0 : ℤ),
      (0 : ℤ), (1 : ℤ)), [0, 1]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 2]), (((1 : ℤ),
      (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ),
      (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 2]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0,
      1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (2 : ℤ) * u 2 + (1 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 3 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 3) ≠ 0 := by decide
      have h2 : (2 : ZMod 3) ≠ 0 := by decide
      have : Fact (Nat.Prime 3) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 3) ≠ 0) := ⟨h5⟩
      rcases hArith 3 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 3 hp h2
      rcases hComb.2.2.2.2.2.1 3 30630600 3 1 1 2 1 0 ((2, 0, 0, 1))
        h2 valid toJ hM
          (by
              norm_num)
                (by
                    norm_num)
                      (by
                          norm_num)
                            (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((2 : ℕ) : ℤ) * u 2 +
          ((1 : ℕ) : ℤ) * u 3) % (3 : ℤ)) =
          (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (2 : ℤ) * u 2 + (1 : ℤ) * u 3) % (3 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((30630600 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 2)
          ([Sum.inr (true, s45Deg1 0 1),
            Sum.inr (false, s45Deg2 2 1 0 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2] (s45Deg1 1 1)
          ([Sum.inr (false, s45Deg2 2 1 0 2),
            Sum.inr (true, s45Deg1 0 2)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 2)
          ([Sum.inr (false, s45Deg2 1 0 1 2),
            Sum.inr (false, s45Deg2 0 2 0 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 1)
          ([Sum.inr (false, s45Deg2 0 2 0 2),
            Sum.inr (false, s45Deg2 1 0 2 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 0 2)
          ([Sum.inr (true, s45Deg1 1 1),
            Sum.inr (false, s45Deg2 2 1 0 2)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2] (s45Deg1 0 1)
          ([Sum.inr (false, s45Deg2 2 1 0 1),
            Sum.inr (true, s45Deg1 1 2)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 2)
          ([Sum.inr (true, s45Deg1 0 1),
            Sum.inr (false, s45Deg2 2 1 0 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2] (s45Deg1 1 1)
          ([Sum.inr (false, s45Deg2 2 1 0 2),
            Sum.inr (true, s45Deg1 0 2)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 1)
          ([Sum.inr (false, s45Deg2 0 2 0 2),
            Sum.inr (false, s45Deg2 1 0 2 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 2)
          ([Sum.inr (false, s45Deg2 1 0 1 2),
            Sum.inr (false, s45Deg2 0 2 0 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2] (s45Deg1 0 1)
          ([Sum.inr (false, s45Deg2 2 1 0 1),
            Sum.inr (true, s45Deg1 1 2)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 3 2 30630600 3 3 1 1 2 1 ((2, 0, 0, 1)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 2)
          ([Sum.inr (true, s45Deg1 0 1),
            Sum.inr (false, s45Deg2 2 1 0 1)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; decide +kernel)
  have hsub_2 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (3 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13159 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13159) ≠ 0 := by decide
      have h2 : (2 : ZMod 13159) ≠ 0 := by decide
      have : Fact (Nat.Prime 13159) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13159) ≠ 0) := ⟨h5⟩
      rcases hArith 13159 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13159 hp h2
      rcases hComb.2.2.2.2.2.1 13159 30630600 78 1 41 1 61 0 ((88, 1209, 6004, 640))
        h2 valid toJ hM
          (by
              norm_num)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((41 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((61 : ℕ) : ℤ) * u 3) % (3 : ℤ)) =
          (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (1 : ℤ) * u 3) % (3 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((41 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
            ((61 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (3 : ℤ) * ((0 : ℤ) * u 0 + (13 : ℤ) * u 1 + (0 : ℤ) * u 2 + (20 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((30630600 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 5)
          ([Sum.inr (false, s45Deg2 12390 5375 7895 10534),
            Sum.inl ([(0, 0x11c304b914c318ae04b92ea4207c24db2ae21b7a13c10ff603ef26fc0d8a2091), (0,
              0x1f00295604811dc42b5a18f21920039a1ab82f740b12076414f61e3f169706c5), (0,
              0x1331185e176e013002f3269414f90e0010e1238d2a79183c059c062c14651dc8), (0,
              0x860b500c05303624a8310632391d9603b621b32ca70ad42a4a0d420df02430), (1,
              0x134925040a040f161da117b801f50a79), (2, 0x23412f1b0f7314a2)], (126, 2399, 12846,
              11977))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 13154)
          ([Sum.inr (false, s45Deg2 126 2399 313 1182),
            Sum.inl ([(0, 0x6c1229311e3187a2fdd03331c972efd20d210692ae4239605470edc22822217), (0,
              0x26911f7805e22e21151b26eb2c750a16153c005012c219960ad51c342f713239), (0,
              0x30f127c720442ca5100817f20b0e05921414275801bd24b30511077421972500), (0,
              0x7de11b511b922fe00662a8700431a3f14b418fd1e611ec904a003c31fce07e2), (1,
              0x69c17ac22c3277a0c3620fc1c9505ee), (2, 0x1bdf104a05912ceb)], (12390, 5375, 5264,
              2625))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 5)
          ([Sum.inr (false, s45Deg2 4785 4335 1894 4678),
            Sum.inl ([(0, 0x8a4141f026c2b1a1fe029fc02742f390676291a249204332d6601001f74086f), (0,
              0x23b0183d2ad92275333415a60ed229231f4a1ab712ea187e3012060008cb1010), (0,
              0x1cfd1a5f119328ee318726ed17490f692324168c184c1d610360222e1df81729), (0,
              0x221e170a1bab1f37074629661b2b078f2a212b2633512dff1fb20dca1d57059c), (1,
              0x33382b47320606540078010233631e78), (2, 0x21b81a1e15770db2)], (1247, 3453, 6391,
              3081))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 13154)
          ([Sum.inr (false, s45Deg2 1247 3453 6768 10078),
            Sum.inl ([(0, 0x24e10991277e2e4f1bde20321af42f7205011e312bad32b013cb311f258a1012), (0,
              0xc5e1056301105e33355241f0e381c5a30240e991a8621462aa41ae4152107dd), (0,
              0x2e000de072516920ff42fda235c32f332852c8814092a6529cd0bd712eb250a), (0,
              0x1d8d0ee418bb1a9c034b142f062b00d2303e097f208a132c0dbf2d3f004f2138), (1,
              0x174119bf13e7066b245f15c41ed22b00), (2, 0xe28332311d802be)], (4785, 4335, 11265,
              8481))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 11603 6192 8345 12514),
            Sum.inl ([(0, 0x2c191b0a362e5a270721f526a60d77218c22c009ed0f6317c332a41ffb0f7f), (0,
              0x24a50a56111f291317000ac31c851913194a1c5107c2014505092fd517c31ff2), (0,
              0x27d022b701cc27602def1b88099c0e731c1508591a871d7328c21a210f641289), (0,
              0x2f54045e16d01f6208a417c11cf32f99200c247b26a01ede04e113b91abd28c5), (1,
              0x80c652af7090005112c1c3130084b), (2, 0x1b2e146926f630f4)], (4766, 11361, 10916,
              48))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 13154)
          ([Sum.inr (false, s45Deg2 4766 11361 2243 13111),
            Sum.inl ([(0, 0x105b09c90d491171247d2c2f0abd1ac507a6269520560efd06f70f12044310df), (0,
              0x1543179d2c6907ad00610dd12d2f1b251db51e9e03c3132129bb1f7510942cdf), (0,
              0x14dc113c0a1009cd329b0eb80508033a2b260564181c06d01ed71fb932db2a09), (0,
              0x292813d7039306ae0a7010b21f6d1adc2b8a333f00fc23c7121f1b090f3304c5), (1,
              0x4f615ac1c412aa4204a0d89125a0567), (2, 0x241724d32cdb2045)], (11603, 6192, 4814,
              645))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 4044 10679 8028 12460),
            Sum.inl ([(0, 0x1814244231d41cde242f13c91fcb22ae1c871c522a83117215c00fbc32c00e06), (0,
              0x2c061ce72bf12c1d247e27b926b606511d352ee6051517852c4205dd1b8e26aa), (0,
              0xa6d12142ae231d7242230591fb3282a2ce911ee2cd832c41f5b234311370db1), (0,
              0x2c900e520e1112782b532ad9284909500cf4248315fc19d40b1f062620972912), (1,
              0x2c3104fd1617180d0122281a014d29da), (2, 0x22d12eb52ce406f3)], (8061, 7220, 9893,
              10456))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 13154)
          ([Sum.inr (false, s45Deg2 8061 7220 3266 2703),
            Sum.inl ([(0, 0x1be22fdc0d4d2c3019661b2d15281ad92299178416ae2e6a0de80ccc2bb714e5), (0,
              0x18b418fb1d872d4d323e16f10aa9200401d926b3060a031c0efc114d2e72043a), (0,
              0x2760269807a526fe2953174216e504771f3e010c15f0275e0d791ccd0de9073d), (0,
              0x20162d402275054c063208e421a312a9140115a62d140e471e9818850d791dc2), (1,
              0xed13248025d27ff2bfa20a50f9600ad), (2, 0x311f21c211982b9c)], (4044, 10679, 5131,
              699))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 13154)
          ([Sum.inr (false, s45Deg2 12831 6567 11674 7394),
            Sum.inl ([(0, 0x16c114942f362ef626bf1d9c2e241a6903f9196f190619221ef12bb624e50250), (0,
              0x189926e6327b22131937282a13c710422641072506752ff905f218eb18501a86), (0,
              0x981290009ac101704be258d03f40d470ee02124333504d316f50bd00ff418b8), (0,
              0x2a6b20ab26ee1a370dc22e13286f0efc07a11a361f2018c72580203215611639), (1,
              0x25241df7270723ff023f2f4f1cc623b8), (2, 0x142e21dd1601062a)], (3319, 12550, 10289,
              1088))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 3319 12550 2870 12071),
            Sum.inl ([(0, 0x2e8429420507077d10920b4a082c2d2612b417450cd11f17115529840d990dee), (0,
              0xc2e1aa810220a7b28b822ed05651e32039126b217c30fd0122e2c1d28303235), (0,
              0xf72171c27e104ef23e3286813a80af210be116e0b6e21a731e01d6b131223db), (0,
              0x2a1e12412127195a17191ed201293116017401de16bd00cd17380c2a0ddf28b7), (1,
              0xd7e29b527840e56029b06051e741bfa), (2, 0x2c80c982c781825)], (12831, 6567, 1485,
              5765))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 5014 5286 4270 12287),
            Sum.inl ([(0, 0x227a046007af27d50c5d04b31bc5115e119f06ea183430282a221c8c0b362a84), (0,
              0x1a2d03e71743310903b11b5d1a4916c910c903211c4f2d50079933512d670614), (0,
              0x237415260052109e1bfb023d2ca2303b0d6b1c272125049c250e2eeb06f1004a), (0,
              0x118d234904f50d7a2115239e12692af71f3118a92b3d25aa01a812c81e4f226e), (1,
              0x28be306e200b184d130c1a701725207b), (2, 0x5342cfe0659063b)], (10564, 2952, 4414,
              3880))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 30630600 3 78 1 41 1 61 ((88, 1209, 6004,
            640)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 9310 1525 8759 10328),
            Sum.inl ([(0, 0x13162abb333e0389186a11d51b9e212d23e01e35286904d91be718d40eef212c), (0,
              0xa061cf8266e1b1c0d2706d1268930d51b6a0c7b12fc0307186c007b32032d49), (0,
              0x2cfd3191224e12d533312f55095219cb2ce521c00e7d16cb00d51c4106a5007f), (0,
              0x30500b350f670143053e29e60e3a29d023ad2f331f0415ac0e30056806ed2d34), (1,
              0xae011b72c780efb154e0dc328b3008b), (2, 0xfdd04d505400b0d)], (7861, 6164, 10971,
              6476))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
