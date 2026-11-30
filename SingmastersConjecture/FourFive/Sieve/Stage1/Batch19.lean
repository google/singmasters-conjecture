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
# Mordell–Weil Sieve Stage 1 Batch19 (Pillar 6)

Proves `sieve45_stage1_batch_19` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch19`). -/
theorem sieve45_stage1_batch_19 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb ((((m 1 +
      m 2) % (3 : ℤ)) * (72 : ℤ) + (((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
      (54 : ℤ) * m 3) % (72 : ℤ))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 547 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 547) ≠ 0 := by decide
  have h2 : (2 : ZMod 547) ≠ 0 := by decide
  have : Fact (Nat.Prime 547) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 547) ≠ 0) := ⟨h5⟩
  rcases hgp 547 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 547 := x.val_lt
  rcases hArith 547 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 547 h2 0
  set P1 := sieve45BasisModP 547 h2 1
  set P2 := sieve45BasisModP 547 h2 2
  set P3 := sieve45BasisModP 547 h2 3
  have hkr_0 : sieve45LinComb 547 (8256) (0) (8256) (4128) = s45Zero := by decide +kernel
  have hk0 : (8256 : ℤ) • P0 + (0 : ℤ) • P1 + (8256 : ℤ) • P2 + (4128 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 547 h2 valid toJ hM (8256) (0) (8256) (4128)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 547 (0) (1376) (2752) (2752) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (1376 : ℤ) • P1 + (2752 : ℤ) • P2 + (2752 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 547 h2 valid toJ hM (0) (1376) (2752) (2752)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 547 (0) (0) (12384) (4128) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (12384 : ℤ) • P2 + (4128 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 547 h2 valid toJ hM (0) (0) (12384) (4128)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 547 (0) (0) (0) (5504) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (5504 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 547 h2 valid toJ hM (0) (0) (0) (5504)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 547 (5504) (0) (9632) (4128) = s45Deg2 468 58 198 74 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 547 h2 valid toJ hM (5504) (0) (9632) (4128)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 468 58 198 74) := hdg_0.1
  set g0 : J45 (ZMod 547) := toJ (s45Deg2 468 58 198 74)
  have hg0_eq : g0 = (5504 : ℤ) • P0 + (0 : ℤ) • P1 + (9632 : ℤ) • P2 + (4128 : ℤ) • P3 := hdg_0.2
  have hord0 : (3 : ℤ) • g0 = 0 := by
    have hlin : (3 : ℤ) • g0 = (2 : ℤ) • ((8256 : ℤ) • P0 + (0 : ℤ) • P1 + (8256 : ℤ) • P2 +
        (4128 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (1376 : ℤ) • P1 + (2752 : ℤ) • P2 +
        (2752 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (12384 : ℤ) • P2 +
        (4128 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (5504 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 547 (6880) (0) (8256) (4128) = s45Deg2 2 287 368 468 := by
    decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 547 h2 valid toJ hM (6880) (0) (8256) (4128)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 2 287 368 468) := hdg_1.1
  set g1 : J45 (ZMod 547) := toJ (s45Deg2 2 287 368 468)
  have hg1_eq : g1 = (6880 : ℤ) • P0 + (0 : ℤ) • P1 + (8256 : ℤ) • P2 + (4128 : ℤ) • P3 := hdg_1.2
  have hord1 : (72 : ℤ) • g1 = 0 := by
    have hlin : (72 : ℤ) • g1 = (60 : ℤ) • ((8256 : ℤ) • P0 + (0 : ℤ) • P1 + (8256 : ℤ) • P2 +
        (4128 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (1376 : ℤ) • P1 + (2752 : ℤ) • P2 +
        (2752 : ℤ) • P3) + (8 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (12384 : ℤ) • P2 +
        (4128 : ℤ) • P3) + (3 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (5504 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 1 + m 2) % (3 : ℤ)).toNat
  have ha0_lt : a0 < 3 := by
    have hnn : 0 ≤ (m 1 + m 2) % (3 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 1 + m 2) % (3 : ℤ) < (3 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 1 + m 2) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 1 + m 2) % (3 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 1 + m 2) % (3 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 1 + m 2) (3 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (3 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
      (54 : ℤ) * m 3) % (72 : ℤ)).toNat
  have ha1_lt : a1 < 72 := by
    have hnn : 0 ≤ ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
        (54 : ℤ) * m 3) % (72 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 + (54 : ℤ) * m 3) % (72 : ℤ) <
        (72 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 + (54 : ℤ) * m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
        (54 : ℤ) * m 3) % (72 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
        (54 : ℤ) * m 3) % (72 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
        (54 : ℤ) * m 3) (72 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (72 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (1376 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (1376 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 +
        (54 : ℤ) * m 3) • g1) + (((-59 : ℤ) * m 0 + (-34 : ℤ) * m 1 + (-59 : ℤ) * m 2 +
        (-45 : ℤ) * m 3) • ((8256 : ℤ) • P0 + (0 : ℤ) • P1 + (8256 : ℤ) • P2 + (4128 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (1376 : ℤ) • P1 + (2752 : ℤ) • P2 + (2752 : ℤ) • P3) +
        ((-8 : ℤ) * m 0 + (-5 : ℤ) * m 1 + (-8 : ℤ) * m 2 + (-6 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (12384 : ℤ) • P2 + (4128 : ℤ) • P3) + ((-3 : ℤ) * m 0 + (-2 : ℤ) * m 1 +
        (-3 : ℤ) * m 2 + (-2 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (5504 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 547 (sieve45Nsmul 547 36 (s45Deg2 2 287 368 468)) &&
      !(sieve45DivEq (sieve45Nsmul 547 36 (s45Deg2 2 287 368 468)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (36 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 547 (sieve45Nsmul 547 36 (s45Deg2 2 287 368 468)) hnz_q2_chk.1
    rcases hComb.2.2.1 547 h2 valid toJ hM 36
        (by decide) (s45Deg2 2 287 368 468) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 547 36 (s45Deg2 2 287 368 468)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 547 36 (s45Deg2 2 287 368 468)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_0_1_chk : (sieve45DivCanonical 547 (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) &&
      !(sieve45DivEq (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_0_1 : (24 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_1_chk
    have hne := hComb.2.1 547 (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) hnz_q3_0_1_chk.1
    rcases hComb.2.2.1 547 h2 valid toJ hM 24
        (by decide) (s45Deg2 2 287 368 468) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_0_1_chk; cases hnz_q3_0_1_chk.2
  have hnz_q3_0_2_chk : (sieve45DivCanonical 547 (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) &&
      !(sieve45DivEq (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_0_2 : (48 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_2_chk
    have hne := hComb.2.1 547 (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) hnz_q3_0_2_chk.1
    rcases hComb.2.2.1 547 h2 valid toJ hM 48
        (by decide) (s45Deg2 2 287 368 468) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_0_2_chk; cases hnz_q3_0_2_chk.2
  have hnz_q3_1_0_chk : (sieve45DivCanonical 547 (s45Deg2 468 58 198 74) && !(sieve45DivEq (s45Deg2
      468 58 198 74) s45Zero)) = true := by decide +kernel
  have hnz_q3_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 468 58 198 74) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_1_0_chk; cases hnz_q3_1_0_chk.2
  have hv_q3_1_1_p0 : valid (s45Deg2 468 58 198 74) := hvg0
  have hj_q3_1_1_p0 : toJ (s45Deg2 468 58 198 74) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q3_1_1_p1 : sieve45DivCanonical 547 (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) =
      true := by decide +kernel
  have h_q3_1_1_p1 := hComb.2.2.1 547 h2 valid toJ hM 24
      (by decide) (s45Deg2 2 287 368 468) hvg1 (hComb.2.1 547 _ hc_q3_1_1_p1)
  have hv_q3_1_1_p1 : valid (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) := h_q3_1_1_p1.1
  have hj_q3_1_1_p1 : toJ (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) = (24 : ℤ) • g1 := by
    rw [h_q3_1_1_p1.2]; exact (natCast_zsmul g1 24).symm
  have hc_q3_1_1_c1 : sieve45DivCanonical 547 (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul
      547 24 (s45Deg2 2 287 368 468))) = true := by decide +kernel
  have h_q3_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_1_p0 hv_q3_1_1_p1 (hComb.2.1 547 _ hc_q3_1_1_c1)
  have hj_q3_1_1_c1 : toJ (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 24 (s45Deg2 2
      287 368 468))) = (1 : ℤ) • g0 + (24 : ℤ) • g1 := by
        rw [h_q3_1_1_c1.2, hj_q3_1_1_p0, hj_q3_1_1_p1]
  have hnz_q3_1_1_eq : sieve45DivEq (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 24
      (s45Deg2 2 287 368 468))) s45Zero = false := by decide +kernel
  have hnz_q3_1_1 : (1 : ℤ) • g0 + (24 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_1_c1.1 hM.1
      (by rw [hj_q3_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 24 (s45Deg2 2
        287 368 468))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_1_1_eq; cases hnz_q3_1_1_eq
  have hv_q3_1_2_p0 : valid (s45Deg2 468 58 198 74) := hvg0
  have hj_q3_1_2_p0 : toJ (s45Deg2 468 58 198 74) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q3_1_2_p1 : sieve45DivCanonical 547 (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) =
      true := by decide +kernel
  have h_q3_1_2_p1 := hComb.2.2.1 547 h2 valid toJ hM 48
      (by decide) (s45Deg2 2 287 368 468) hvg1 (hComb.2.1 547 _ hc_q3_1_2_p1)
  have hv_q3_1_2_p1 : valid (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) := h_q3_1_2_p1.1
  have hj_q3_1_2_p1 : toJ (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) = (48 : ℤ) • g1 := by
    rw [h_q3_1_2_p1.2]; exact (natCast_zsmul g1 48).symm
  have hc_q3_1_2_c1 : sieve45DivCanonical 547 (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul
      547 48 (s45Deg2 2 287 368 468))) = true := by decide +kernel
  have h_q3_1_2_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_2_p0 hv_q3_1_2_p1 (hComb.2.1 547 _ hc_q3_1_2_c1)
  have hj_q3_1_2_c1 : toJ (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 48 (s45Deg2 2
      287 368 468))) = (1 : ℤ) • g0 + (48 : ℤ) • g1 := by
        rw [h_q3_1_2_c1.2, hj_q3_1_2_p0, hj_q3_1_2_p1]
  have hnz_q3_1_2_eq : sieve45DivEq (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 48
      (s45Deg2 2 287 368 468))) s45Zero = false := by decide +kernel
  have hnz_q3_1_2 : (1 : ℤ) • g0 + (48 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_2_c1.1 hM.1
      (by rw [hj_q3_1_2_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 547 (s45Deg2 468 58 198 74) (sieve45Nsmul 547 48 (s45Deg2 2
        287 368 468))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_1_2_eq; cases hnz_q3_1_2_eq
  have hnz_q3_2_0_chk : (sieve45DivCanonical 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) &&
      !(sieve45DivEq (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3_2_0 : (2 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_2_0_chk
    have hne := hComb.2.1 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) hnz_q3_2_0_chk.1
    rcases hComb.2.2.1 547 h2 valid toJ hM 2
        (by decide) (s45Deg2 468 58 198 74) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_2_0_chk; cases hnz_q3_2_0_chk.2
  have hc_q3_2_1_p0 : sieve45DivCanonical 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) =
      true := by decide +kernel
  have h_q3_2_1_p0 := hComb.2.2.1 547 h2 valid toJ hM 2
      (by decide) (s45Deg2 468 58 198 74) hvg0 (hComb.2.1 547 _ hc_q3_2_1_p0)
  have hv_q3_2_1_p0 : valid (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) := h_q3_2_1_p0.1
  have hj_q3_2_1_p0 : toJ (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) = (2 : ℤ) • g0 := by
    rw [h_q3_2_1_p0.2]; exact (natCast_zsmul g0 2).symm
  have hc_q3_2_1_p1 : sieve45DivCanonical 547 (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) =
      true := by decide +kernel
  have h_q3_2_1_p1 := hComb.2.2.1 547 h2 valid toJ hM 24
      (by decide) (s45Deg2 2 287 368 468) hvg1 (hComb.2.1 547 _ hc_q3_2_1_p1)
  have hv_q3_2_1_p1 : valid (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) := h_q3_2_1_p1.1
  have hj_q3_2_1_p1 : toJ (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468)) = (24 : ℤ) • g1 := by
    rw [h_q3_2_1_p1.2]; exact (natCast_zsmul g1 24).symm
  have hc_q3_2_1_c1 : sieve45DivCanonical 547 (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58
      198 74)) (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468))) = true := by decide +kernel
  have h_q3_2_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_1_p0 hv_q3_2_1_p1 (hComb.2.1 547 _ hc_q3_2_1_c1)
  have hj_q3_2_1_c1 : toJ (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) (sieve45Nsmul
      547 24 (s45Deg2 2 287 368 468))) = (2 : ℤ) • g0 + (24 : ℤ) • g1 := by
        rw [h_q3_2_1_c1.2, hj_q3_2_1_p0, hj_q3_2_1_p1]
  have hnz_q3_2_1_eq : sieve45DivEq (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74))
      (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468))) s45Zero = false := by decide +kernel
  have hnz_q3_2_1 : (2 : ℤ) • g0 + (24 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_1_c1.1 hM.1
      (by rw [hj_q3_2_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74))
        (sieve45Nsmul 547 24 (s45Deg2 2 287 368 468))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_2_1_eq; cases hnz_q3_2_1_eq
  have hc_q3_2_2_p0 : sieve45DivCanonical 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) =
      true := by decide +kernel
  have h_q3_2_2_p0 := hComb.2.2.1 547 h2 valid toJ hM 2
      (by decide) (s45Deg2 468 58 198 74) hvg0 (hComb.2.1 547 _ hc_q3_2_2_p0)
  have hv_q3_2_2_p0 : valid (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) := h_q3_2_2_p0.1
  have hj_q3_2_2_p0 : toJ (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) = (2 : ℤ) • g0 := by
    rw [h_q3_2_2_p0.2]; exact (natCast_zsmul g0 2).symm
  have hc_q3_2_2_p1 : sieve45DivCanonical 547 (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) =
      true := by decide +kernel
  have h_q3_2_2_p1 := hComb.2.2.1 547 h2 valid toJ hM 48
      (by decide) (s45Deg2 2 287 368 468) hvg1 (hComb.2.1 547 _ hc_q3_2_2_p1)
  have hv_q3_2_2_p1 : valid (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) := h_q3_2_2_p1.1
  have hj_q3_2_2_p1 : toJ (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468)) = (48 : ℤ) • g1 := by
    rw [h_q3_2_2_p1.2]; exact (natCast_zsmul g1 48).symm
  have hc_q3_2_2_c1 : sieve45DivCanonical 547 (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58
      198 74)) (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468))) = true := by decide +kernel
  have h_q3_2_2_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_2_p0 hv_q3_2_2_p1 (hComb.2.1 547 _ hc_q3_2_2_c1)
  have hj_q3_2_2_c1 : toJ (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74)) (sieve45Nsmul
      547 48 (s45Deg2 2 287 368 468))) = (2 : ℤ) • g0 + (48 : ℤ) • g1 := by
        rw [h_q3_2_2_c1.2, hj_q3_2_2_p0, hj_q3_2_2_p1]
  have hnz_q3_2_2_eq : sieve45DivEq (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74))
      (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468))) s45Zero = false := by decide +kernel
  have hnz_q3_2_2 : (2 : ℤ) • g0 + (48 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_2_c1.1 hM.1
      (by rw [hj_q3_2_2_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 547 (sieve45Nsmul 547 2 (s45Deg2 468 58 198 74))
        (sieve45Nsmul 547 48 (s45Deg2 2 287 368 468))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q3_2_2_eq; cases hnz_q3_2_2_eq
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 72 → q = 2 ∨ q = 3 := by
    intro q hqp hqd
    have hle : q ≤ 72 := Nat.le_of_dvd (by omega) hqd
    have hprod : 72 = 2 * 2 * 2 * 3 * 3 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 3 → d1 < 72 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 3 / Nat.gcd d0 3
    have ho0_mul : o0 * Nat.gcd d0 3 = 3 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 3)
    have ho0_dvd_s : o0 ∣ 72 := dvd_trans ⟨Nat.gcd d0 3, ho0_mul.symm⟩ (by decide : 3 ∣ 72)
    set o1 := 72 / Nat.gcd d1 72
    have ho1_mul : o1 * Nat.gcd d1 72 = 72 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 72)
    have ho1_dvd_s : o1 ∣ 72 := dvd_trans ⟨Nat.gcd d1 72, ho1_mul.symm⟩ (by decide : 72 ∣ 72)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 72 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
    have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 3 = 3 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 3) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 72 = 72 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 72) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 72 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 3
    have hr0_lt : r0 < 3 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 3 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 3 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 3 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o0 * Nat.gcd d0 3) * (u * k) := by rw [hu]; ring
        _ = 3 * (u * k) := by rw [ho0_mul]⟩
    have hqr0 : 3 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 3
      have h1 : q * (t * d0) = 3 * (q * ((t * d0) / 3)) + q * r0 := by
        calc q * (t * d0) = q * (3 * ((t * d0) / 3) + r0) := by conv_lhs => rw [← hdiv]
          _ = 3 * (q * ((t * d0) / 3)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 3), rfl⟩).mp (h1 ▸ hsdvd0)
    have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
      have hdiv := Nat.div_add_mod (t * d0) 3
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((3 * ((t * d0) / 3) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (3 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 72
    have hr1_lt : r1 < 72 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 72 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 72 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 72 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 72) * (u * k) := by rw [hu]; ring
        _ = 72 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 72 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 72
      have h1 : q * (t * d1) = 72 * (q * ((t * d1) / 72)) + q * r1 := by
        calc q * (t * d1) = q * (72 * ((t * d1) / 72) + r1) := by conv_lhs => rw [← hdiv]
          _ = 72 * (q * ((t * d1) / 72)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 72), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 72
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((72 * ((t * d1) / 72) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (72 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
      rintro ⟨hz0, hz1⟩
      have ho0_t : o0 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d0 3 := Nat.gcd_pos_of_pos_right d0 (by omega)
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 3) o0 := by
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 3) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d0 3 * (t * (d0 / Nat.gcd d0 3)) = t * (Nat.gcd d0 3 *
              (d0 / Nat.gcd d0 3)) := by ring
            _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 3)]
            _ = 3 * k := hk
            _ = (o0 * Nat.gcd d0 3) * k := by rw [ho0_mul]
            _ = Nat.gcd d0 3 * (o0 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho1_t : o1 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d1 72 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 72) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 72) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 72 * (t * (d1 / Nat.gcd d1 72)) = t * (Nat.gcd d1 72 *
              (d1 / Nat.gcd d1 72)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 72)]
            _ = 72 * k := hk
            _ = (o1 * Nat.gcd d1 72) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 72 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 3 2 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 36 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 36 = 72 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 2 * ((k * c1) / 2) + 1 := by linarith [Nat.div_add_mod (k * c1) 2]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 2 : ℕ) : ℤ) • ((72 : ℤ) • g1) +
            (36 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (36 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 36)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (2 : ℤ) * (((k * c1) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (36 : ℤ) = (72 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 2 : ℕ) : ℤ) * (72 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c1) / 2 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c1) / 2 : ℕ) : ℤ) * (72 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 1 = 3 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 3 := by omega
      have hdvd_1 : 24 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 24 = 72 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
      rcases hc0_cases with rfl | rfl | rfl
      · rcases hc1_cases with rfl | rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 24 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_0_1 hr_sum0
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 48 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_0_2 hr_sum0
      · rcases hc1_cases with rfl | rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q3_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 24 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_1_1 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 48 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_1_2 hr_sum0
      · rcases hc1_cases with rfl | rfl | rfl
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_0 hr_sum0
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 24 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_1 hr_sum0
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 48 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q3_2_2 hr_sum0
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 3 → u1 < 72 → v0 < 3 → v1 < 72 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (3 : ℤ)).toNat
    have hd0_lt : d0 < 3 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 3); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (3 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (3 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (3 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (3 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (72 : ℤ)).toNat
    have hd1_lt : d1 < 72 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (72 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 72); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (72 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (72 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (72 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (72 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
          sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
          ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
      rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
    rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
    refine ⟨?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (3 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (3 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (72 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (72 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 547 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 547 a2 b2 w
        match Nat.beq r.1 547 with | true => s45Invalid | false => s45Div2ToDiv r
      | _, _ => s45Invalid
  have hstepAdd : ∀ a b w, valid a → valid b → stepAdd a b w ≠ s45Invalid →
      valid (stepAdd a b w) ∧ toJ (stepAdd a b w) = toJ a + toJ b := by
    intro a b w hva hvb hne
    dsimp only [stepAdd] at hne ⊢
    cases hw0 : Nat.beq w 0 with
    | true => simp only [hw0] at hne ⊢; exact hM.2.2.2.2.2.2.2.2.1 a b hva hvb hne
    | false =>
      simp only [hw0] at hne ⊢
      cases a with | none => cases hne rfl | some a1 =>
      cases a1 with | none => cases hne rfl | some a2 =>
      cases a2 with | inl _ => cases hne rfl | inr a2 =>
      cases b with | none => cases hne rfl | some b1 =>
      cases b1 with | none => cases hne rfl | some b2 =>
      cases b2 with | inl _ => cases hne rfl | inr b2 =>
      dsimp only at hne ⊢
      cases hrp : Nat.beq (sieve45HarleyWit 547 a2 b2 w).1 547 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 547 a2 b2 w).1 ≠ 547 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 547 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 547)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (k : ℕ),
        chkChain step l cur = true → valid cur → toJ cur = (k : ℤ) • g →
        ∀ i : ℕ, i < l.length → valid (l.getD i (s45Zero, 0)).1 ∧ toJ (l.getD i (s45Zero, 0)).1 =
          ((k + i + 1 : ℕ) : ℤ) • g := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur k hchk hvc hjc i hi
      simp only [chkChain, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 547 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 2 287 368 468, 0), (s45Deg2 532 394 370 225,
      0), (s45Deg2 440 33 202 61, 203), (s45Deg2 101 81 366 6, 280), (s45Deg2 41 461 540 19, 363),
      (s45Deg2 429 495 450 200, 476), (s45Deg2 358 340 231 235, 386), (s45Deg2 69 546 303 277, 166)]
  have hbaby_chk : chkChain (s45Deg2 2 287 368 468) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 9 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 2 287 368 468) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 547 (s45Deg2 185 436 390 309) && sieve45DivEq (stepAdd
      (getBaby 8) (s45Deg2 2 287 368 468) 430) (s45Deg2 185 436 390 309)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 185 436 390 309) ∧ toJ (s45Deg2 185 436 390 309) =
      (9 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 8) (s45Deg2 2 287 368 468) 430 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 547 _ hstepB_chk.1
    rcases hgetBaby 8 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 8) (s45Deg2 2 287 368 468) 430 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 185 436 390 309, 0), (s45Deg2 171 4 341 105,
      0), (s45Deg2 372 405 173 236, 182), (s45Deg2 492 193 0 0, 267), (s45Deg2 372 405 374 311,
      73), (s45Deg2 171 4 206 442, 497), (s45Deg2 185 436 157 238, 140)]
  have hgiant_chk : chkChain (s45Deg2 185 436 390 309) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 8 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((9 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((9 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 185 436 390 309) ((9 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 468 58 198 74, 0), (s45Deg2 468 58 349 473,
      0)]
  have hext_chk0 : chkChain (s45Deg2 468 58 198 74) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 3 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 468 58 198 74) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 44263782147 (BinaryTree.node 21353129751 (BinaryTree.node 10044464622
      (BinaryTree.node 2730236368 (BinaryTree.node 854242069 (BinaryTree.node 546088281
      (BinaryTree.node 405273 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 703847922 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 2089244074 (BinaryTree.node 1366668640 (BinaryTree.node 1091858050
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2614353060
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 8096991267 (BinaryTree.node 6335990489
      (BinaryTree.node 6053035538 (BinaryTree.node 3271803415 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 7606781887 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 9212188477 (BinaryTree.node 9134375605 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 9694836705 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 15640502821
      (BinaryTree.node 12849225235 (BinaryTree.node 10873319527 (BinaryTree.node 10749458752
      (BinaryTree.node 10648617117 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 12448065812 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 14768198002
      (BinaryTree.node 12983733129 (BinaryTree.node 12929588687 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 15626511890 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 17919825324 (BinaryTree.node 17278979308 (BinaryTree.node 16970284740
      (BinaryTree.node 15650098412 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 17287400753 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 19907892981
      (BinaryTree.node 19096258890 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 20190075989
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 33758993447 (BinaryTree.node
      30111427125 (BinaryTree.node 25360284909 (BinaryTree.node 23594325985 (BinaryTree.node
      22897214793 (BinaryTree.node 22719472122 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 23636896527 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 28746204808
      (BinaryTree.node 28537459124 (BinaryTree.node 28454257655 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 28870153858 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 31715037111 (BinaryTree.node 31255385627 (BinaryTree.node 30949143964
      (BinaryTree.node 30325400099 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 31311462263 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 32416766565
      (BinaryTree.node 31995653208 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 33493768508
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 38511424264 (BinaryTree.node
      36923850511 (BinaryTree.node 35949774930 (BinaryTree.node 35106078139 (BinaryTree.node
      33760036081 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 36541694498
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 38056968130 (BinaryTree.node 37588532132
      (BinaryTree.node 37278924252 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 38209130185 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 41807461119
      (BinaryTree.node 39772872081 (BinaryTree.node 39000336574 (BinaryTree.node 38531423732
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 40005739078
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 42585153621 (BinaryTree.node 42036806500
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 43375195296 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 65886830069 (BinaryTree.node 53740742070
      (BinaryTree.node 49917852435 (BinaryTree.node 45427106739 (BinaryTree.node 44942352523
      (BinaryTree.node 44748465091 (BinaryTree.node 44494617518 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 45195963414 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 47883199073 (BinaryTree.node 47105603193 (BinaryTree.node 46008434960
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 49685150228
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 52101963886 (BinaryTree.node 51481443007
      (BinaryTree.node 51179334906 (BinaryTree.node 50690432204 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 51633875714 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 52754353259 (BinaryTree.node 52411718636 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 53148990834 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      58379105239 (BinaryTree.node 56161588049 (BinaryTree.node 55931577183 (BinaryTree.node
      55930824563 (BinaryTree.node 54584584039 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 56142324749 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 57694714218
      (BinaryTree.node 57273853449 (BinaryTree.node 56342655545 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 57975414205 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 60820289296 (BinaryTree.node 59365428803 (BinaryTree.node 58741471138
      (BinaryTree.node 58434932769 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 59579324699 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 61236194113
      (BinaryTree.node 61153035378 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 63956048625
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 76761041493 (BinaryTree.node
      71649994779 (BinaryTree.node 69013780133 (BinaryTree.node 66793568765 (BinaryTree.node
      66105473009 (BinaryTree.node 66053961203 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 66971286386 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 69782442773
      (BinaryTree.node 69500317607 (BinaryTree.node 69060931465 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 70675221003 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 74040734762 (BinaryTree.node 72402895389 (BinaryTree.node 72123739883
      (BinaryTree.node 71770862726 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 72720102456 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 74922372198
      (BinaryTree.node 74050288547 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 76706872277
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 86418992425 (BinaryTree.node
      81593493191 (BinaryTree.node 80478386515 (BinaryTree.node 79995786509 (BinaryTree.node
      77242373180 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 80556162323
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 83354780761 (BinaryTree.node 82084090913
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 84115177949 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 88809060821 (BinaryTree.node 88323985056 (BinaryTree.node
      87601381020 (BinaryTree.node 87076266416 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 88598522190 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 88986660208
      (BinaryTree.node 88836050101 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 89144266853
      (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (44263782147, 0, 64, 0,
      232) (BinaryTree.node (21353129751, 2, 7, 426, 0) (BinaryTree.node (10044464622, 0, 3, 0,
      0) (BinaryTree.node (2730236368, 1, 2, 393, 0) (BinaryTree.node (854242069, 0, 60, 0,
      494) (BinaryTree.node (546088281, 0, 24, 0, 133) (BinaryTree.node (405273, 0, 36, 0,
      0) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (703847922, 2, 39,
      166, 185) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2089244074, 1, 66, 534,
      457) (BinaryTree.node (1366668640, 0, 21, 0, 531) (BinaryTree.node (1091858050, 0, 4, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2614353060, 1, 52,
      383, 335) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8096991267, 0, 32, 0,
      12) (BinaryTree.node (6335990489, 2, 40, 187, 495) (BinaryTree.node (6053035538, 2, 55, 517,
      463) (BinaryTree.node (3271803415, 0, 5, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7606781887, 2, 1,
      37, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (9212188477, 2, 53, 381,
      417) (BinaryTree.node (9134375605, 1, 67, 57,
      388) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9694836705, 1, 1, 399,
      0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (15640502821, 1, 42, 151,
      288) (BinaryTree.node (12849225235, 2, 62, 235, 526) (BinaryTree.node (10873319527, 2, 68,
      145, 193) (BinaryTree.node (10749458752, 1, 63, 318, 0) (BinaryTree.node (10648617117, 0, 46,
      0, 530) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12448065812,
      1, 9, 520, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (14768198002, 2, 64, 276,
      232) (BinaryTree.node (12983733129, 0, 71, 0, 473) (BinaryTree.node (12929588687, 0, 17, 0,
      386) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (15626511890, 1,
      14, 473, 372) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (17919825324, 0, 20, 0,
      318) (BinaryTree.node (17278979308, 0, 28, 0, 360) (BinaryTree.node (16970284740, 1, 44, 296,
      479) (BinaryTree.node (15650098412, 0, 42, 0,
      288) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17287400753, 0,
      18, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19907892981, 1, 3, 484,
      0) (BinaryTree.node (19096258890, 0, 22, 0,
      281) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20190075989, 1, 6, 410,
      0) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (33758993447, 0, 34, 0,
      72) (BinaryTree.node (30111427125, 2, 13, 498, 119) (BinaryTree.node (25360284909, 1, 68,
      539, 193) (BinaryTree.node (23594325985, 2, 15, 478, 234) (BinaryTree.node (22897214793, 1,
      27, 191, 0) (BinaryTree.node (22719472122, 2, 11, 95,
      296) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (23636896527, 0,
      29, 0, 189) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (28746204808, 2, 61, 381,
      179) (BinaryTree.node (28537459124, 1, 13, 202, 119) (BinaryTree.node (28454257655, 1, 62,
      258, 526) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (28870153858,
      2, 52, 262, 335) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (31715037111, 1, 70,
      3, 532) (BinaryTree.node (31255385627, 0, 35, 0, 188) (BinaryTree.node (30949143964, 2, 25,
      234, 98) (BinaryTree.node (30325400099, 1, 23, 12,
      227) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (31311462263, 2,
      31, 530, 235) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (32416766565, 1, 15, 122,
      234) (BinaryTree.node (31995653208, 1, 38, 259,
      424) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (33493768508, 1, 60, 489,
      494) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (38511424264, 2, 21, 510,
      531) (BinaryTree.node (36923850511, 2, 44, 402, 479) (BinaryTree.node (35949774930, 1, 29,
      67, 189) (BinaryTree.node (35106078139, 0, 47, 0, 256) (BinaryTree.node (33760036081, 2, 67,
      92, 388) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (36541694498,
      1, 43, 140, 225) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (38056968130, 0, 15, 0,
      234) (BinaryTree.node (37588532132, 1, 40, 514, 495) (BinaryTree.node (37278924252, 2, 23,
      452, 227) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (38209130185,
      2, 14, 525, 372) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (41807461119, 1, 53,
      128, 417) (BinaryTree.node (39772872081, 2, 35, 87, 188) (BinaryTree.node (39000336574, 0,
      63, 0, 0) (BinaryTree.node (38531423732, 0, 7, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (40005739078, 2, 50,
      225, 344) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (42585153621, 0, 23, 0,
      227) (BinaryTree.node (42036806500, 2, 47, 304,
      256) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (43375195296, 0, 41, 0,
      26) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (65886830069, 2, 37, 184,
      294) (BinaryTree.node (53740742070, 2, 43, 480, 225) (BinaryTree.node (49917852435, 1, 37,
      460, 294) (BinaryTree.node (45427106739, 0, 8, 0, 0) (BinaryTree.node (44942352523, 2, 27,
      225, 0) (BinaryTree.node (44748465091, 1, 45, 322, 0) (BinaryTree.node (44494617518, 2, 17,
      463, 386) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (45195963414,
      1, 55, 84, 463) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (47883199073, 2, 19,
      419, 455) (BinaryTree.node (47105603193, 0, 49, 0, 451) (BinaryTree.node (46008434960, 1, 50,
      29, 344) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (49685150228,
      1, 22, 322, 281) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (52101963886, 2, 32,
      33, 12) (BinaryTree.node (51481443007, 1, 58, 22, 173) (BinaryTree.node (51179334906, 1, 51,
      37, 477) (BinaryTree.node (50690432204, 0, 9, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (51633875714, 0, 57,
      0, 519) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (52754353259, 0, 70, 0,
      532) (BinaryTree.node (52411718636, 1, 49, 95,
      451) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (53148990834, 2, 29, 407,
      189) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (58379105239, 1, 41, 17,
      26) (BinaryTree.node (56161588049, 1, 16, 15, 455) (BinaryTree.node (55931577183, 0, 38, 0,
      424) (BinaryTree.node (55930824563, 1, 5, 455, 0) (BinaryTree.node (54584584039, 0, 25, 0,
      98) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (56142324749, 1,
      26, 96, 261) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (57694714218, 2, 34, 288,
      72) (BinaryTree.node (57273853449, 2, 57, 425, 519) (BinaryTree.node (56342655545, 1, 31,
      209, 235) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (57975414205,
      2, 2, 544, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (60820289296, 1, 20, 285,
      318) (BinaryTree.node (59365428803, 2, 49, 535, 451) (BinaryTree.node (58741471138, 1, 47,
      313, 256) (BinaryTree.node (58434932769, 0, 37, 0,
      294) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (59579324699, 1,
      59, 49, 252) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (61236194113, 2, 10, 289,
      72) (BinaryTree.node (61153035378, 2, 59, 345,
      252) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (63956048625, 2, 33, 542,
      272) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (76761041493, 0, 55, 0,
      463) (BinaryTree.node (71649994779, 1, 30, 349, 153) (BinaryTree.node (69013780133, 2, 48,
      130, 450) (BinaryTree.node (66793568765, 2, 45, 356, 0) (BinaryTree.node (66105473009, 0, 11,
      0, 296) (BinaryTree.node (66053961203, 0, 43, 0,
      225) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (66971286386, 1,
      61, 452, 179) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (69782442773, 2, 69, 63,
      386) (BinaryTree.node (69500317607, 2, 66, 137, 457) (BinaryTree.node (69060931465, 0, 53, 0,
      417) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (70675221003, 2,
      26, 57, 261) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (74040734762, 0, 30, 0,
      153) (BinaryTree.node (72402895389, 0, 54, 0, 0) (BinaryTree.node (72123739883, 1, 34, 451,
      72) (BinaryTree.node (71770862726, 0, 52, 0,
      335) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (72720102456, 2,
      28, 251, 360) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (74922372198, 1, 8, 271,
      0) (BinaryTree.node (74050288547, 2, 30, 396,
      153) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (76706872277, 0, 1, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (86418992425, 0, 67, 0,
      388) (BinaryTree.node (81593493191, 0, 40, 0, 495) (BinaryTree.node (80478386515, 1, 19, 166,
      455) (BinaryTree.node (79995786509, 2, 71, 148, 473) (BinaryTree.node (77242373180, 2, 63,
      27, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (80556162323, 2,
      5, 490, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (83354780761, 1, 32, 360,
      12) (BinaryTree.node (82084090913, 1, 71, 510,
      473) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (84115177949, 1, 48, 8,
      450) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (88809060821, 1, 12, 165,
      527) (BinaryTree.node (88323985056, 0, 51, 0, 477) (BinaryTree.node (87601381020, 2, 6, 13,
      0) (BinaryTree.node (87076266416, 2, 20, 164,
      318) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (88598522190, 0,
      68, 0, 193) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (88986660208, 1, 33, 381,
      272) (BinaryTree.node (88836050101, 0, 12, 0,
      527) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (89144266853, 0, 48, 0,
      450) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 9)) (getBaby (c1 % 9)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 3 && Nat.blt c1 72 && Nat.testBit
            0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (c0 * 72 + c1) &&
            sieve45DivCanonical 547 d1 && sieve45DivCanonical 547 dc && Nat.beq (sieve45DivPack 547
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 3 ∧ c1 <
        72 ∧ Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (c0 * 72 + c1) =
        true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 547 dc = pk := by
    intro t; induction t with
    | nil => intro _ _ pk hmem; cases hmem
    | node v l r ihl ihr =>
      intro tw hchk pk hmem; cases tw with
      | nil => cases hchk
      | node wv lw rw =>
        rcases wv with ⟨pk', c0, c1, w0, w1⟩
        simp only [chkBST, Bool.and_eq_true] at hchk
        simp only [sieve45BSTMem] at hmem
        cases hbeq : Nat.beq pk v with
        | true =>
          have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
          have hc0_lt : c0 < 3 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 72 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 9) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 9) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 547 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 547 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((9 * (c1 / 9) : ℕ) : ℤ) + ((c1 % 9 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 9
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 547 1376 219 true bst 0 ([(true,
      0xbc00000000007e00000000010000000110000000cc00000019000500050005), (true,
      0x2f000000d9001f0000000000090000002800ae002400000045010f0000009f), (true,
      0x1b00770097002a000000ec006000830000002f000000cf0000), (true,
      0x10f008b000600000000000000000006002d0000002600000042004d00000000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0xbc00000000007e00000000010000000110000000cc00000019000500050005), (true,
      0x2f000000d9001f0000000000090000002800ae002400000045010f0000009f), (true,
      0x1b00770097002a000000ec006000830000002f000000cf0000), (true,
      0x10f008b000600000000000000000006002d0000002600000042004d00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 547 1376 219 true bst 64 ([(true,
      0xcc00000001010000fa001e00cf00c6000000eb00000000009f0000), (true,
      0x5800f9008e0000000000d401070000010f010700410000000000e600000000), (true,
      0x9000000000000000000c0004b000000000000000000a500b801070000), (true,
      0xa5001c0000000000bb004400000000009700ef000000000000000000f00029)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0xcc00000001010000fa001e00cf00c6000000eb00000000009f0000), (true,
      0x5800f9008e0000000000d401070000010f010700410000000000e600000000), (true,
      0x9000000000000000000c0004b000000000000000000a500b801070000), (true,
      0xa5001c0000000000bb004400000000009700ef000000000000000000f00029)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 547 1376 219 true bst 128 ([(true,
      0x300000000000b1000000630081000000d00019007600000096011100390000), (true,
      0x7b009900de003e0069000000000000000000e000ae010e00d700f00000), (true,
      0x88004b00b00000010800e8003a0088009000b4000000000000001800000000), (true,
      0x6b00000000000000000000006d00cc000000000000003b00000000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x300000000000b1000000630081000000d00019007600000096011100390000), (true,
      0x7b009900de003e0069000000000000000000e000ae010e00d700f00000), (true,
      0x88004b00b00000010800e8003a0088009000b4000000000000001800000000), (true,
      0x6b00000000000000000000006d00cc000000000000003b00000000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 547 1376 219 true bst 192 ([(true,
      0x900b0007b000e00ad0000000000000000007e000000a00044005c000000ee), (true,
      0x4c00000000002600000000006e004d00ec009d00d80000000000980018), (true,
      0x120000000000a80000009d0000006b003e0000000000000000000000e1), (true,
      0xfb000000c50000000000ae00000000000000e500000018000000000000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x900b0007b000e00ad0000000000000000007e000000a00044005c000000ee), (true,
      0x4c00000000002600000000006e004d00ec009d00d80000000000980018), (true,
      0x120000000000a80000009d0000006b003e0000000000000000000000e1), (true,
      0xfb000000c50000000000ae00000000000000e500000018000000000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 547 1376 219 true bst 256 ([(true,
      0x5100dc010e0000000000d800060000000000d7000000000000000000000000), (true,
      0x81000000750000000000000000000000c1000000ad00a60000), (true,
      0xb006c000000c4004900270000001900d4000000690000000000650000), (true,
      0xa300f2000000b200040000000000ef0000005f010c000000880011002f)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x5100dc010e0000000000d800060000000000d7000000000000000000000000), (true,
      0x81000000750000000000000000000000c1000000ad00a60000), (true,
      0xb006c000000c4004900270000001900d4000000690000000000650000), (true,
      0xa300f2000000b200040000000000ef0000005f010c000000880011002f)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 547 1376 219 true bst 320 ([(true,
      0x4000000000000000000f90107002100aa0000002a006a0025000000aa), (true,
      0x170000000000000066000000a60038001c00000034002f008400000000), (true,
      0x530000004a000000000000000000000000000000000000001d00fe0000009e), (true,
      0x37000000c9000a000000d500bf0000007d0000005a000001020000000000ec)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x4000000000000000000f90107002100aa0000002a006a0025000000aa), (true,
      0x170000000000000066000000a60038001c00000034002f008400000000), (true,
      0x530000004a000000000000000000000000000000000000001d00fe0000009e), (true,
      0x37000000c9000a000000d500bf0000007d0000005a000001020000000000ec)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 547 1376 219 true bst 384 ([(true,
      0x490000008d00b200000003000000f200000000001c000000000000002f0000), (true,
      0xc5000000670000000000af00000000000000000000000000000000), (true,
      0xf000000000000000000000009e0000007c00ce007b00000036000000f40046), (true,
      0xa300270000005a000000580000000000000034000d00fd0000009c0000)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x490000008d00b200000003000000f200000000001c000000000000002f0000), (true,
      0xc5000000670000000000af00000000000000000000000000000000), (true,
      0xf000000000000000000000009e0000007c00ce007b00000036000000f40046), (true,
      0xa300270000005a000000580000000000000034000d00fd0000009c0000)]) = 64 := by decide
  have hyt_7 : sieve45CheckM1Tree 547 1376 219 true bst 448 ([(true,
      0x5e000000260000000000260000010e000000000000000000fb002600000000), (true,
      0xa90000001f0000008c00640007002b004a000000150000000001090000), (true,
      0x10700000031007500a80000001000ec0075000000000000000000af00dc), (true,
      0x5d00000000000000000000000000e30072010800e90000000000a800000000)]) = true := by
        decide +kernel
  have hytlen_7 : sieve45YTreeLen ([(true,
      0x5e000000260000000000260000010e000000000000000000fb002600000000), (true,
      0xa90000001f0000008c00640007002b004a000000150000000001090000), (true,
      0x10700000031007500a80000001000ec0075000000000000000000af00dc), (true,
      0x5d00000000000000000000000000e30072010800e90000000000a800000000)]) = 64 := by decide
  have hyt_8 : sieve45CheckM1Tree 547 1376 219 true bst 512 ([(true,
      0x4000d60049000000590034007f000000cf000000d800180000001f00000018), (true,
      0x4a0000005700b000640000008d0000000000ec00480000008f000000a1), (false, 197), (false, 5),
      (false, 5)]) = true := by decide +kernel
  have hytlen_8 : sieve45YTreeLen ([(true,
      0x4000d60049000000590034007f000000cf000000d800180000001f00000018), (true,
      0x4a0000005700b000640000008d0000000000ec00480000008f000000a1), (false, 197), (false, 5),
      (false, 5)]) = 35 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1376 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 547 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0xbc00000000007e00000000010000000110000000cc00000019000500050005), (true,
                    0x2f000000d9001f0000000000090000002800ae002400000045010f0000009f), (true,
                    0x1b00770097002a000000ec006000830000002f000000cf0000), (true,
                    0x10f008b000600000000000000000006002d0000002600000042004d00000000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0xcc00000001010000fa001e00cf00c6000000eb00000000009f0000), (true,
                    0x5800f9008e0000000000d401070000010f010700410000000000e600000000), (true,
                    0x9000000000000000000c0004b000000000000000000a500b801070000), (true,
                    0xa5001c0000000000bb004400000000009700ef000000000000000000f00029)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x300000000000b1000000630081000000d00019007600000096011100390000), (true,
                    0x7b009900de003e0069000000000000000000e000ae010e00d700f00000), (true,
                    0x88004b00b00000010800e8003a0088009000b4000000000000001800000000), (true,
                    0x6b00000000000000000000006d00cc000000000000003b00000000)]) hyt_2 x y W hy hs
                    (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x900b0007b000e00ad0000000000000000007e000000a00044005c000000ee), (true,
                    0x4c00000000002600000000006e004d00ec009d00d80000000000980018), (true,
                    0x120000000000a80000009d0000006b003e0000000000000000000000e1), (true,
                    0xfb000000c50000000000ae00000000000000e500000018000000000000)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x5100dc010e0000000000d800060000000000d7000000000000000000000000), (true,
                    0x81000000750000000000000000000000c1000000ad00a60000), (true,
                    0xb006c000000c4004900270000001900d4000000690000000000650000), (true,
                    0xa300f2000000b200040000000000ef0000005f010c000000880011002f)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x4000000000000000000f90107002100aa0000002a006a0025000000aa), (true,
                    0x170000000000000066000000a60038001c00000034002f008400000000), (true,
                    0x530000004a000000000000000000000000000000000000001d00fe0000009e), (true,
                    0x37000000c9000a000000d500bf0000007d0000005a000001020000000000ec)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    by_cases hxc_6 : x.val < 448
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(true,
                    0x490000008d00b200000003000000f200000000001c000000000000002f0000), (true,
                    0xc5000000670000000000af00000000000000000000000000000000), (true,
                    0xf000000000000000000000009e0000007c00ce007b00000036000000f40046), (true,
                    0xa300270000005a000000580000000000000034000d00fd0000009c0000)]) hyt_6 x y W hy
                    hs (by omega) (by rw [hytlen_6]; omega) hW
    by_cases hxc_7 : x.val < 512
    · exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 448 ([(true,
                    0x5e000000260000000000260000010e000000000000000000fb002600000000), (true,
                    0xa90000001f0000008c00640007002b004a000000150000000001090000), (true,
                    0x10700000031007500a80000001000ec0075000000000000000000af00dc), (true,
                    0x5d00000000000000000000000000e30072010800e90000000000a800000000)]) hyt_7 x y W
                    hy hs (by omega) (by rw [hytlen_7]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 547 1376 219 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 512 ([(true,
                    0x4000d60049000000590034007f000000cf000000d800180000001f00000018), (true,
                    0x4a0000005700b000640000008d0000000000ec00480000008f000000a1), (false, 197),
                    (false, 5), (false, 5)]) hyt_8 x y W hy hs
                      (by omega) (by rw [hytlen_8]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 547 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 547 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 1 + m 2) % (3 : ℤ)) * (72 : ℤ) + (((71 : ℤ) * m 0 + (40 : ℤ) * m 1 +
      (70 : ℤ) * m 2 + (54 : ℤ) * m 3) % (72 : ℤ))).toNat) = c0 * 72 + c1 := by
    have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (3 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 + (54 : ℤ) * m 3)
        (by omega : (72 : ℤ) ≠ 0)
    have h0 : (m 1 + m 2) % (3 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 + (54 : ℤ) * m 3) % (72 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 72 + c1 : ℕ) : ℤ).toNat = c0 * 72 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
