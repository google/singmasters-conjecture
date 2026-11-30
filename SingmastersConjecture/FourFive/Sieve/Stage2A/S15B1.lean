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
# Mordell–Weil Sieve Stage 2A S15B1 (Pillar 6)

Proves `sieve45_stage2a_s15_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S15B1`). -/
theorem sieve45_stage2a_s15_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (22 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0,
      27]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (18 : ℤ) * u 1 +
      (24 : ℤ) * u 2 + (24 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (18 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (22 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 83 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 83) ≠ 0 := by decide
      have h2 : (2 : ZMod 83) ≠ 0 := by decide
      have : Fact (Nat.Prime 83) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 83) ≠ 0) := ⟨h5⟩
      rcases hArith 83 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 83 hp h2
      rcases hComb.2.2.2.2.2.1 83 2521412999101279483200 29 0 1 1 22 1 ((16, 47, 12, 54))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((0 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((22 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
          (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (22 : ℤ) * u 3) % (29 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 81 5)
          ([Sum.inr (false, s45Deg2 75 15 72 58),
            Sum.inl ([(3, 0x2b000c), (4, 21)], (28, 14, 42, 5)),
            Sum.inr (false, s45Deg2 8 63 48 65),
            Sum.inr (false, s45Deg2 20 44 70 76),
            Sum.inl ([(0, 0x14003200080002002600190032003d001b002f004e000a0008000500320022), (2,
              0x4100200004004c), (3, 0x10001f)], (68, 20, 51, 13))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 81 78)
          ([Sum.inr (false, s45Deg2 68 20 32 70),
            Sum.inl ([(0, 0x3600190009001800290051004900360039005000130011004c002c0025001c), (2,
              0x16004a001f0028), (3, 0x2a003e), (4, 51)], (8, 63, 35, 18)),
            Sum.inr (false, s45Deg2 28 14 41 78),
            Sum.inr (false, s45Deg2 75 11 53 77),
            Sum.inl ([(3, 0x190038)], (75, 15, 11, 25))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 82 5)
          ([Sum.inr (false, s45Deg2 58 36 38 8),
            Sum.inl ([(1, 0x41003e003800500036002f00500031), (2, 0x37002800450031)], (41, 80, 56,
              59)),
            Sum.inr (false, s45Deg2 61 27 41 78),
            Sum.inr (false, s45Deg2 59 44 51 69),
            Sum.inr (false, s45Deg2 79 19 11 36),
            Sum.inr (false, s45Deg2 51 53 61 69),
            Sum.inl ([(1, 0x170032002b004b0029003c00140012), (3, 0x500016), (4, 64)], (52, 72, 13,
              57))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 82 78)
          ([Sum.inr (false, s45Deg2 52 72 70 26),
            Sum.inl ([(1, 0x210015002b002b004d00340037000a), (2, 0xa000e004a0013)], (79, 19, 72,
              47)),
            Sum.inr (false, s45Deg2 59 44 32 14),
            Sum.inr (false, s45Deg2 61 27 42 5),
            Sum.inr (false, s45Deg2 41 80 27 24),
            Sum.inr (false, s45Deg2 80 26 39 5),
            Sum.inl ([(1, 0x38000e004a002d001e0010004b0041), (3, 0x480048), (4, 25)], (58, 36, 45,
              75))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 68 53 68 51),
            Sum.inl ([(0, 0x3900340027003200460041002d00080023001e001b0004000300280012000b), (4,
              59)], (7, 68, 48, 53)),
            Sum.inr (false, s45Deg1 76 11),
            Sum.inr (false, s45Deg2 76 15 21 28),
            Sum.inl ([(1, 0x31001100260005005200190039002b)], (54, 49, 65, 0))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 78)
          ([Sum.inr (false, s45Deg2 54 49 18 0),
            Sum.inl ([(1, 0x27003e0033000800480029000b0045)], (76, 15, 62, 55)),
            Sum.inr (false, s45Deg1 76 72),
            Sum.inr (false, s45Deg2 7 68 35 30),
            Sum.inl ([(0, 0x14001e0010000c001c00300013004f0049004400410005003a0034002b0021), (4,
              11)], (68, 53, 15, 32))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 12 28 80 51),
            Sum.inl ([(0, 0x2e003c0042001600330051002f0002002400370037004b0024000f003b0017), (2,
              0x260030001d0025)], (18, 43, 31, 26)),
            Sum.inr (false, s45Deg2 38 28 50 74),
            Sum.inr (false, s45Deg2 11 65 80 32),
            Sum.inl ([(2, 0x430028004b0050), (4, 14)], (63, 45, 81, 44))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 78)
          ([Sum.inr (false, s45Deg2 63 45 2 39),
            Sum.inl ([(2, 0x3003d003c0032), (3, 0x20022)], (38, 28, 33, 9)),
            Sum.inr (false, s45Deg2 18 43 52 57),
            Sum.inr (false, s45Deg2 51 19 15 10),
            Sum.inl ([(0, 0x4b001f0049004800030042002d000b00170037000d0016002b001c0001004b), (3,
              0x510014), (4, 23)], (12, 28, 3, 32))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 78)
          ([Sum.inr (false, s45Deg2 80 71 44 50),
            Sum.inl ([(2, 0x22000a00150040), (3, 0x140033)], (29, 21, 7, 74)),
            Sum.inr (false, s45Deg2 49 60 56 16),
            Sum.inr (false, s45Deg2 75 52 26 25),
            Sum.inl ([(0, 0x3e0051000e000f0050001f0042000800440009000b00280048004400100025), (3,
              0x3b000e)], (2, 74, 71, 41)),
            Sum.inr (false, s45Deg1 65 79)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg1 65 4),
            Sum.inr (false, s45Deg2 2 74 12 42),
            Sum.inl ([(0, 0x19005000310051002900070042003700070027003500160033003700220041), (3,
              0x41001e), (4, 8)], (49, 60, 27, 67)),
            Sum.inr (false, s45Deg2 29 21 76 9),
            Sum.inr (false, s45Deg2 5 10 47 55),
            Sum.inl ([(2, 0x3d002c003a0046), (4, 16)], (80, 71, 39, 33))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 79 7 42 54),
            Sum.inl ([(3, 0x2c0038), (4, 51)], (75, 12, 32, 24)),
            Sum.inr (false, s45Deg2 12 58 78 80),
            Sum.inr (false, s45Deg2 21 75 76 50),
            Sum.inl ([(2, 0x4d0020003a0005), (3, 0x80015)], (24, 25, 75, 18)),
            Sum.inr (false, s45Deg2 4 71 43 75),
            Sum.inr (false, s45Deg2 25 52 32 17),
            Sum.inl ([(1, 0x4200040047002f004c0030003e0025), (2, 0x5003d0046001c), (3, 0x310026)],
              (80, 73, 70, 62))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 83 50 2521412999101279483200 29 29 0 1 1 22 ((16, 47, 12,
            54)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 26)
          ([Sum.inr (false, s45Deg2 32 51 56 46),
            Sum.inl ([(0, 0x4200450021003f003b00120050000d0051003e003f00200006002600020021), (2,
              0x1600470032004c), (3, 0xa0012)], (51, 40, 6, 22)),
            Sum.inr (false, s45Deg1 60 82),
            Sum.inr (false, s45Deg2 31 0 61 5),
            Sum.inl ([(3, 0x60014), (4, 42)], (21, 15, 75, 16))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 27]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
      (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 +
      (24 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 37 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 37) ≠ 0 := by decide
      have h2 : (2 : ZMod 37) ≠ 0 := by decide
      have : Fact (Nat.Prime 37) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 37) ≠ 0) := ⟨h5⟩
      rcases hArith 37 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 37 hp h2
      rcases hComb.2.2.2.2.2.1 37 2521412999101279483200 29 1 18 24 24 0 ((33, 12, 25, 27))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((18 : ℕ) : ℤ) * u 1 + ((24 : ℕ) : ℤ) * u 2 +
          ((24 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
          (((1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3) % (29 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 27] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 12 15 16 20),
            Sum.inl ([(0, 0x1a0019002100200021001f0012000d000b002200060021000c001800110012), (1,
              0x9000400100018000a001100220021), (4, 17)], (9, 33, 13, 19)),
            Sum.inr (true, s45Deg1 18 25),
            Sum.inr (false, s45Deg2 28 14 20 29)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 30 25 13 18),
            Sum.inl ([(0, 0x14000600050020000b001f001b0009000d0001001700010024000400100018), (1,
              0x11001400110016001b00110017000e), (3, 0xa001e), (4, 18)], (24, 29, 9, 12))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 16)
          ([Sum.inr (false, s45Deg2 17 36 8 16),
            Sum.inl ([(0, 0x1e001900230003000a00140024000a0024000c0003000d001a001500030014), (1,
              0xf0007002000160003002300110023), (3, 0xf0020), (4, 21)], (33, 4, 25, 19))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_2 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (18 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 2467 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 2467) ≠ 0 := by decide
      have h2 : (2 : ZMod 2467) ≠ 0 := by decide
      have : Fact (Nat.Prime 2467) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 2467) ≠ 0) := ⟨h5⟩
      rcases hArith 2467 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 2467 hp h2
      rcases hComb.2.2.2.2.2.1 2467 2521412999101279483200 29 1 2 16 18 0 ((2353, 743, 538, 832))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((2 : ℕ) : ℤ) * u 1 + ((16 : ℕ) : ℤ) * u 2 +
          ((18 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
          (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (16 : ℤ) * u 2 + (18 : ℤ) * u 3) % (29 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2465 5)
          ([Sum.inr (false, s45Deg2 2120 2322 1619 930),
            Sum.inl ([(0, 0x4e003df01eb06fa0849049200db09080925064f06b2068d00bb0953012c0441), (1,
              0xcc024500de054a02d7035f0517080b), (3, 0x8860245), (4, 776)], (1711, 160, 1166,
              188))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2465 2462)
          ([Sum.inr (false, s45Deg2 1711 160 1301 2279),
            Sum.inl ([(0, 0x11200fc06da01ee08e302b0017e01e6049808f508b90838001a024f06400484), (1,
              0x741063106a004a5062305c602fa0157), (3, 0x6980901), (4, 360)], (2120, 2322, 848,
              1537))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2466 5)
          ([Sum.inr (false, s45Deg2 2278 1685 600 1749),
            Sum.inl ([(0, 0x90706020262095e048e004c020b0402046303a608b6013707e60994055101c0), (1,
              0x66e01b7098c01b402f90863051205c3), (3, 0x6350197), (4, 1298)], (2173, 1347, 251,
              1192))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2466 2462)
          ([Sum.inr (false, s45Deg2 2173 1347 2216 1275),
            Sum.inl ([(0, 0x15106b8076104fe01ab0831013c06b404a608bc084505c10104069509730088), (1,
              0x5c8028f0030069b070f0562046f028c), (3, 0x83f0550), (4, 1622)], (2278, 1685, 1867,
              718))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 913 906 248 919),
            Sum.inl ([(0, 0x26a06b700860324032a0261084b08b8083e05d606f2017304b4078b05ec0351), (1,
              0x5d407440878083805bf05420450063f), (3, 0x20f068d), (4, 1159)], (1, 1917, 2424,
              843))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 2462)
          ([Sum.inr (false, s45Deg2 1 1917 43 1624),
            Sum.inl ([(0, 0x6ac078f08f804f70793022304ce06c000d3004607510882075d082605f8096c), (1,
              0x92c0173080d044709290626049b0888), (3, 0x6a9004a), (4, 1593)], (913, 906, 2219,
              1548))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 210 943 1227 2024),
            Sum.inl ([(0, 0x6f703d7068e075b05ac051801ad069f039f04f906d505f5087805ae00170987), (1,
              0x82402f2073b022b031200d3052c04e0), (3, 0x13e035c), (4, 1003)], (1656, 1600, 2404,
              1978))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 2462)
          ([Sum.inr (false, s45Deg2 1656 1600 63 489),
            Sum.inl ([(0, 0x540049b070a02730958088d0481079d088f092b01e70841038707b8054c03d5), (1,
              0x32307b306fa0019044c066902e208ec), (3, 0x28c01fe), (4, 1800)], (210, 943, 1240,
              443))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 2462)
          ([Sum.inr (false, s45Deg2 2296 2191 2353 1208),
            Sum.inl ([(0, 0x6da073d0453056600870844036f00be05110230036f03de009704290389099e), (1,
              0x8cb096f0564096a07d008a105d9016d), (3, 0x9590222), (4, 1201)], (826, 687, 2340,
              1449))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 826 687 127 1018),
            Sum.inl ([(0, 0x74607f703a1050d08fc06f607d5069c05fc064e0599045800f20876018a0232), (1,
              0x25606980710048f054806e205fc094f), (3, 0x3bb0513), (4, 960)], (2296, 2191, 114,
              1259))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 1246 1987 818 1221),
            Sum.inl ([(0, 0x919028d06a9012f082000d3048605ef00b2026204fd01ec02da057005aa0156), (1,
              0x9e07d7097703ff0020057e01360742), (3, 0x8140290), (4, 1129)], (1907, 1509, 305,
              1730))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 2467 987 2521412999101279483200 29 29 1 2 16 18 ((2353, 743, 538,
            832)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 281 785 1588 2292),
            Sum.inl ([(0, 0x921026604dd07120631059706bc031c0470076a04aa047e082000b00327093b), (1,
              0x178075a01f5049f0860077501f50411), (3, 0x5fa01c2), (4, 2111)], (1512, 1473, 2267,
              1675))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
