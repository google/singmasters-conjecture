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
# Mordell–Weil Sieve Stage 2A S12B6 (Pillar 6)

Proves `sieve45_stage2a_s12_b6` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S12B6`). -/
theorem sieve45_stage2a_s12_b6 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (66723464476468800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (13 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (20 : ℤ) * u 1 + (24 : ℤ) * u 2 +
      (12 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) :=
  by
  have hblk_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (13 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3),
      a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (20 : ℤ) * u 1 +
      (24 : ℤ) * u 2 + (12 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (13 : ℤ) * u 1 + (10 : ℤ) * u 2 +
          (3 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 2069 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 2069) ≠ 0 := by decide
        have h2 : (2 : ZMod 2069) ≠ 0 := by decide
        have : Fact (Nat.Prime 2069) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 2069) ≠ 0) := ⟨h5⟩
        rcases hArith 2069 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 2069 hp h2
        rcases hComb.2.2.2.2.2.1 2069 66723464476468800 31 1 13 10 3 0 ((1315, 1222, 1552, 882))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((13 : ℕ) : ℤ) * u 1 + ((10 : ℕ) : ℤ) * u 2 +
            ((3 : ℕ) : ℤ) * u 3) % (31 : ℤ)) =
            (((1 : ℤ) * u 0 + (13 : ℤ) * u 1 + (10 : ℤ) * u 2 + (3 : ℤ) * u 3) % (31 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((66723464476468800 : ℕ) : ℤ) • u := by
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
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2067 5)
            ([Sum.inr (false, s45Deg2 531 1705 1289 1672),
              Sum.inl ([(0, 0xae054106fe068207f9038e02cd06a205dd05f60125024506aa008f064207ff), (1,
                0x17d0381034f024f057e069b0462056f), (2, 0x71a02b003ba07cb), (4, 126)], (331, 1840,
                1855, 452))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2067 2064)
            ([Sum.inr (false, s45Deg2 331 1840 214 1617),
              Sum.inl ([(0, 0xfa009b04db04d407ed012e073a01c0034c007705f905c2063506d403df0311), (1,
                0x6d4030601b506c301710224019105e3), (2, 0x13e035b02ba005f), (4, 2036)], (531, 1705,
                780, 397))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2068 5)
            ([Sum.inr (false, s45Deg2 1732 1154 1573 1506),
              Sum.inl ([(0, 0x7ea056105f5024f0650059407bb0564006a056101f3069c0512068f015f05c7), (1,
                0x79707ce048002a40237009f01000718), (2, 0x34e0198047e01a7), (4, 263)], (1218, 1264,
                1593, 331))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2068 2064)
            ([Sum.inr (false, s45Deg2 1218 1264 476 1738),
              Sum.inl ([(0, 0x29c07bb03e90778052c02a7054c0796034e045801b5033003d404b6060c01f7), (1,
                0x11403c003a804aa035c026a0734020a), (2, 0x72c01df07f6079d), (4, 1371)], (1732,
                1154, 496, 563))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 1359 295 885 1898),
              Sum.inl ([(0, 0x358062a04de04a2010007a30295009105510340041801a8064b0677049c05c8), (1,
                0x1c00624074f015d023104dd034f03f9), (2, 0x2c9037300ca0763), (4, 893)], (180, 1340,
                100, 734))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 2064)
            ([Sum.inr (false, s45Deg2 180 1340 1969 1335),
              Sum.inl ([(0, 0x3ca02a303de074d0679065606c2049c05a901db035504af0587026702a407a3), (1,
                0x601077102e806b7012d07e204580579), (2, 0x61b005104560564), (4, 1515)], (1359, 295,
                1184, 171))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 328 1255 657 522),
              Sum.inl ([(0, 0x64e046000d3078f05eb03fb011900d2030a073a064b030701e6017006b0000f), (1,
                0x4f707bc00520306040e07df03fd00a4), (2, 0x4960008045e06c1), (4, 1902)], (1720,
                1065, 1523, 1164))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 2064)
            ([Sum.inr (false, s45Deg2 1720 1065 546 905),
              Sum.inl ([(0, 0x15d001b035b02be05b8034b061806b6059d050501ff03e104d604d3011e0184), (1,
                0x7a50288058b07520071050907cf0747), (2, 0x67b03da05900382), (4, 1632)], (328, 1255,
                1412, 1547))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 2064)
            ([Sum.inr (false, s45Deg2 481 32 1480 1147),
              Sum.inl ([(0, 0x6f805e5010203bd012f05e700ce0776064a011e000f072a0573032c03800671), (1,
                0xa104a00632011d06d204480461007d), (2, 0x20c05c205cc06dc), (4, 126)], (1118, 319,
                85, 1898))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 1118 319 1984 171),
              Sum.inl ([(0, 0x27306a100a104c305f8022a05b302d40459012307c7039a0532054301d20436), (1,
                0x485057900ed06c802ea07e206860430), (2, 0x6dd07a407c70726), (4, 518)], (481, 32,
                589, 922))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1178 1897 840 1136),
              Sum.inl ([(0, 0x13f008301cd0593047c0396045201d201cd0212051a00c0022c026f057805a7), (1,
                0x30304a9055804a6056c02af02ee06af), (2, 0x7f301a004c70676), (4, 1344)], (1848,
                1791, 723, 1705))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2069 414 66723464476468800 31 31 1 13 10 3 ((1315, 1222, 1552,
              882)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 1302 1779 992 411),
              Sum.inl ([(0, 0x787063206f20324011400a0050e0458055d06e701d9004604ef05c4013501d0), (1,
                0x55a01df080d06bc080e06da05a504b2), (2, 0x4e105f500fb01d1), (4, 676)], (1173, 1468,
                1978, 144))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (20 : ℤ) * u 1 + (24 : ℤ) * u 2 +
          (12 : ℤ) * u 3) % (31 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 5387 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 5387) ≠ 0 := by decide
        have h2 : (2 : ZMod 5387) ≠ 0 := by decide
        have : Fact (Nat.Prime 5387) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 5387) ≠ 0) := ⟨h5⟩
        rcases hArith 5387 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 5387 hp h2
        rcases hComb.2.2.2.2.2.1 5387 66723464476468800 31 1 20 24 12 0 ((3919, 1774, 2420, 2875))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((20 : ℕ) : ℤ) * u 1 + ((24 : ℕ) : ℤ) * u 2 +
            ((12 : ℕ) : ℤ) * u 3) % (31 : ℤ)) =
            (((1 : ℤ) * u 0 + (20 : ℤ) * u 1 + (24 : ℤ) * u 2 + (12 : ℤ) * u 3) % (31 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((66723464476468800 : ℕ) : ℤ) • u := by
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
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 5385 5)
            ([Sum.inr (false, s45Deg2 646 1509 4111 3816),
              Sum.inl ([(0, 0x63d0f4801f502870ab3068312470c020eaa02e1041313c804f004e10c6706c1), (1,
                0xd77098504a503e711eb02f502460c3f), (2, 0x9130ec80c280ece), (4, 1029)], (4465,
                1507, 3770, 3162))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 5385 5382)
            ([Sum.inr (false, s45Deg2 4465 1507 1617 2225),
              Sum.inl ([(0, 0xc2d0e5309890c6402e41219133a04450ec90c690db10d43124609a602970c74), (1,
                0x11300833148004d414e010330b760de7), (2, 0x80311d411fa137b), (4, 394)], (646, 1509,
                1276, 1571))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 5386 5)
            ([Sum.inr (false, s45Deg2 3514 301 3681 4630),
              Sum.inl ([(0, 0x7c30cad0db90f0209d205ce103000810a090f191322055d0fd103be0dd60349), (1,
                0x572090b0e670723002a07660c9f0b7c), (2, 0x12b205c905d4116d), (4, 188)], (2220,
                2667, 3478, 1206))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 5386 5382)
            ([Sum.inr (false, s45Deg2 2220 2667 1909 4181),
              Sum.inl ([(0, 0xcd30404053f11da016a06f1110007ee0e43088700e50e1500df0eb9110f0ab8), (1,
                0x14d810d006e60c90144a0ec0093a0ee7), (2, 0x119f04fe10dd1124), (4, 4909)], (3514,
                301, 1706, 757))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 1701 3063 2966 4186),
              Sum.inl ([(0, 0xc07097212620fa302480bf2063f0e2a06560eed026c0cf0142c0acb09840d25), (1,
                0x206cd028e0aed0af9099607ea0b6e), (2, 0x51506ad07a40fce), (4, 2504)], (1549, 327,
                2101, 3769))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5382)
            ([Sum.inr (false, s45Deg2 1549 327 3286 1618),
              Sum.inl ([(0, 0x5706e305cc0dbb04340a690fcd028600b20bfa08ef14990af9099d0a551422), (1,
                0x13d50787084413720a4e08f909780691), (2, 0x64a14170c28124a), (4, 4140)], (1701,
                3063, 2421, 1201))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 1572 5046 576 5283),
              Sum.inl ([(0, 0x21f102413a705841099135c139608cf0e3d0a91129913b90a9f07470826110b), (1,
                0xf6b06480e3c13a70e2207df01cf0adc), (2, 0x50a114310e30dc4), (4, 1264)], (4651,
                1736, 3862, 4272))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5382)
            ([Sum.inr (false, s45Deg2 4651 1736 1525 1115),
              Sum.inl ([(0, 0x70d0bd1107111a50f6114b90499084608c5072013200d7501260ed411490a51), (1,
                0x13f60f5c028b07610d7809d613d6051c), (2, 0xa091433124b0366), (4, 4232)], (1572,
                5046, 4811, 104))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5382)
            ([Sum.inr (false, s45Deg2 264 4970 1944 475),
              Sum.inl ([(0, 0x16900b105dd09a00faf14620d58085206eb021412b900f809de133b0a21113b), (1,
                0x24f0b230bfe01ed08070a9507c80930), (2, 0xda1029614aa023c), (4, 4817)], (3886,
                3759, 965, 3224))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 3886 3759 4422 2163),
              Sum.inl ([(0, 0x13d81347122b00be021e0a7b0a66050810e304651242136b0f180f2b124c08d7),
                (1, 0xcc010e3133006930f63005f0e0c121c), (2, 0x8e50f12134a078a), (4, 3633)], (264,
                4970, 3443, 4912))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 2646 1733 4757 56),
              Sum.inl ([(0, 0xa7b12f510ba09fb03610ee5102e06aa0e8312bb066d113805f4092e0c290d0b), (1,
                0x10ea065c051200cf11580c89025e01a8), (2, 0xd5103480e530edb), (4, 1116)], (4907,
                1183, 257, 1230))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 5387 2155 66723464476468800 31 31 1 20 24 12 ((3919, 1774,
              2420, 2875)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 2750 2396 3831 1444),
              Sum.inl ([(0, 0xbb10de8074209cc12b00c7f11cd0b04003c05f310fb0f7204d90941062d07f2), (1,
                0xee6085c0e6913e603bd05470c8405a7), (2, 0x10b603e6142701fa), (4, 2671)], (4297,
                122, 4666, 2237))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_0 := hblk_0.1
  have hsub_1 := hblk_0.2
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
