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
# Mordell–Weil Sieve Stage 1 Batch1 (Pillar 6)

Proves `sieve45_stage1_batch_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch1`). -/
theorem sieve45_stage1_batch_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 + (101 : ℤ) * m 1 +
      (17 : ℤ) * m 2 + m 3) % (105 : ℤ))).toNat) = true ∧
    Nat.testBit 0x7ade3f5c64efcf ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) + (((7 : ℤ) * m 1 + m 2 +
      (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true :=
  by
  have hp_151 : Nat.testBit
      0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a ((((m 0 +
      (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 +
      m 3) % (105 : ℤ))).toNat) = true := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 151 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 151) ≠ 0 := by decide
      have h2 : (2 : ZMod 151) ≠ 0 := by decide
      have : Fact (Nat.Prime 151) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 151) ≠ 0) := ⟨h5⟩
      rcases hgp 151 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
      have hlo : 0 ≤ x.val := Nat.zero_le _
      have hhi : x.val < 151 := x.val_lt
      rcases hArith 151 hp h2 with ⟨valid, toJ, hM⟩
      set P0 := sieve45BasisModP 151 h2 0
      set P1 := sieve45BasisModP 151 h2 1
      set P2 := sieve45BasisModP 151 h2 2
      set P3 := sieve45BasisModP 151 h2 3
      have hkr_0 : sieve45LinComb 151 (158) (158) (0) (15484) = s45Zero := by decide +kernel
      have hk0 : (158 : ℤ) • P0 + (158 : ℤ) • P1 + (0 : ℤ) • P2 + (15484 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 151 h2 valid toJ hM (158) (158) (0) (15484)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
        rw [hkr_0, hM.2.1] at h; exact h.2.symm
      have hkr_1 : sieve45LinComb 151 (0) (474) (0) (1896) = s45Zero := by decide +kernel
      have hk1 : (0 : ℤ) • P0 + (474 : ℤ) • P1 + (0 : ℤ) • P2 + (1896 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 151 h2 valid toJ hM (0) (474) (0) (1896)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
        rw [hkr_1, hM.2.1] at h; exact h.2.symm
      have hkr_2 : sieve45LinComb 151 (0) (0) (158) (13904) = s45Zero := by decide +kernel
      have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 + (13904 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 151 h2 valid toJ hM (0) (0) (158) (13904)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
        rw [hkr_2, hM.2.1] at h; exact h.2.symm
      have hkr_3 : sieve45LinComb 151 (0) (0) (0) (16590) = s45Zero := by decide +kernel
      have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (16590 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 151 h2 valid toJ hM (0) (0) (0) (16590)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
        rw [hkr_3, hM.2.1] at h; exact h.2.symm
      have hdge_0 : sieve45LinComb 151 (0) (316) (0) (1264) = s45Deg2 78 19 132 10 := by
        decide +kernel
      have hdg_0 := hComb.2.2.2.2.1 151 h2 valid toJ hM (0) (316) (0) (1264)
          (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
      rw [hdge_0] at hdg_0
      have hvg0 : valid (s45Deg2 78 19 132 10) := hdg_0.1
      set g0 : J45 (ZMod 151) := toJ (s45Deg2 78 19 132 10)
      have hg0_eq : g0 = (0 : ℤ) • P0 + (316 : ℤ) • P1 + (0 : ℤ) • P2 + (1264 : ℤ) • P3 := hdg_0.2
      have hord0 : (3 : ℤ) • g0 = 0 := by
        have hlin : (3 : ℤ) • g0 = (0 : ℤ) • ((158 : ℤ) • P0 + (158 : ℤ) • P1 + (0 : ℤ) • P2 +
            (15484 : ℤ) • P3) + (2 : ℤ) • ((0 : ℤ) • P0 + (474 : ℤ) • P1 + (0 : ℤ) • P2 +
            (1896 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 +
            (13904 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
            (16590 : ℤ) • P3) := by rw [hg0_eq]; module
        rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
      have hdge_1 : sieve45LinComb 151 (0) (0) (0) (158) = s45Deg2 8 12 44 93 := by decide +kernel
      have hdg_1 := hComb.2.2.2.2.1 151 h2 valid toJ hM (0) (0) (0) (158)
          (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
      rw [hdge_1] at hdg_1
      have hvg1 : valid (s45Deg2 8 12 44 93) := hdg_1.1
      set g1 : J45 (ZMod 151) := toJ (s45Deg2 8 12 44 93)
      have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (158 : ℤ) • P3 := hdg_1.2
      have hord1 : (105 : ℤ) • g1 = 0 := by
        have hlin : (105 : ℤ) • g1 = (0 : ℤ) • ((158 : ℤ) • P0 + (158 : ℤ) • P1 + (0 : ℤ) • P2 +
            (15484 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (474 : ℤ) • P1 + (0 : ℤ) • P2 +
            (1896 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 +
            (13904 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
            (16590 : ℤ) • P3) := by rw [hg1_eq]; module
        rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
      set a0 : ℕ := ((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)).toNat
      have ha0_lt : a0 < 3 := by
        have hnn : 0 ≤ (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) := Int.emod_nonneg _ (by omega)
        have hlt : (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) < (3 : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega
      have ha0_smul : (m 0 + (2 : ℤ) * m 1) • g0 = (a0 : ℤ) • g0 := by
        have hnn : 0 ≤ (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) := Int.emod_nonneg _ (by omega)
        have hca : (a0 : ℤ) = (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod (m 0 + (2 : ℤ) * m 1) (3 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (3 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
      set a1 : ℕ := (((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ)).toNat
      have ha1_lt : a1 < 105 := by
        have hnn : 0 ≤ ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ) :=
            Int.emod_nonneg _ (by omega)
        have hlt : ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ) <
            (105 : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega
      have ha1_smul : ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) • g1 =
          (a1 : ℤ) • g1 := by
        have hnn : 0 ≤ ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ) :=
            Int.emod_nonneg _ (by omega)
        have hca : (a1 : ℤ) = ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 +
            m 3) % (105 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 +
            m 3) (105 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (105 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
      have hphi_m : (158 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
        have h1 : (158 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
            ((m 0 + (2 : ℤ) * m 1) • g0 + ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 +
            m 3) • g1) + ((m 0) • ((158 : ℤ) • P0 + (158 : ℤ) • P1 + (0 : ℤ) • P2 +
            (15484 : ℤ) • P3) + (-m 0 + -m 1) • ((0 : ℤ) • P0 + (474 : ℤ) • P1 + (0 : ℤ) • P2 +
            (1896 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (158 : ℤ) • P2 +
            (13904 : ℤ) • P3) + (-m 0 + -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
            (0 : ℤ) • P2 + (16590 : ℤ) • P3)) := by
          rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
        rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
      have hnz_q3_0_1_chk : (sieve45DivCanonical 151 (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) &&
          !(sieve45DivEq (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) s45Zero)) = true := by
            decide +kernel
      have hnz_q3_0_1 : (35 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_1_chk
        have hne := hComb.2.1 151 (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) hnz_q3_0_1_chk.1
        rcases hComb.2.2.1 151 h2 valid toJ hM 35
            (by decide) (s45Deg2 8 12 44 93) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q3_0_1_chk; cases hnz_q3_0_1_chk.2
      have hnz_q3_0_2_chk : (sieve45DivCanonical 151 (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) &&
          !(sieve45DivEq (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) s45Zero)) = true := by
            decide +kernel
      have hnz_q3_0_2 : (70 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_0_2_chk
        have hne := hComb.2.1 151 (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) hnz_q3_0_2_chk.1
        rcases hComb.2.2.1 151 h2 valid toJ hM 70
            (by decide) (s45Deg2 8 12 44 93) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q3_0_2_chk; cases hnz_q3_0_2_chk.2
      have hnz_q3_1_0_chk : (sieve45DivCanonical 151 (s45Deg2 78 19 132 10) && !(sieve45DivEq
          (s45Deg2 78 19 132 10) s45Zero)) = true := by decide +kernel
      have hnz_q3_1_0 : (1 : ℤ) • g0 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_1_0_chk
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
          (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
        have h1 : sieve45DivEq (s45Deg2 78 19 132 10) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q3_1_0_chk; cases hnz_q3_1_0_chk.2
      have hv_q3_1_1_p0 : valid (s45Deg2 78 19 132 10) := hvg0
      have hj_q3_1_1_p0 : toJ (s45Deg2 78 19 132 10) = (1 : ℤ) • g0 := by rw [one_zsmul]
      have hc_q3_1_1_p1 : sieve45DivCanonical 151 (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) =
          true := by decide +kernel
      have h_q3_1_1_p1 := hComb.2.2.1 151 h2 valid toJ hM 35
          (by decide) (s45Deg2 8 12 44 93) hvg1 (hComb.2.1 151 _ hc_q3_1_1_p1)
      have hv_q3_1_1_p1 : valid (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) := h_q3_1_1_p1.1
      have hj_q3_1_1_p1 : toJ (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) = (35 : ℤ) • g1 := by
        rw [h_q3_1_1_p1.2]; exact (natCast_zsmul g1 35).symm
      have hc_q3_1_1_c1 : sieve45DivCanonical 151 (sieve45Add 151 (s45Deg2 78 19 132 10)
          (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93))) = true := by decide +kernel
      have h_q3_1_1_c1 :=
          hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_1_p0 hv_q3_1_1_p1 (hComb.2.1 151 _ hc_q3_1_1_c1)
      have hj_q3_1_1_c1 : toJ (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 35 (s45Deg2 8
          12 44 93))) = (1 : ℤ) • g0 + (35 : ℤ) • g1 := by
            rw [h_q3_1_1_c1.2, hj_q3_1_1_p0, hj_q3_1_1_p1]
      have hnz_q3_1_1_eq : sieve45DivEq (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 35
          (s45Deg2 8 12 44 93))) s45Zero = false := by decide +kernel
      have hnz_q3_1_1 : (1 : ℤ) • g0 + (35 : ℤ) • g1 ≠ 0 := by
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_1_c1.1 hM.1
          (by rw [hj_q3_1_1_c1, hM.2.1]; exact h0)
        have h1 : sieve45DivEq (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 35 (s45Deg2
            8 12 44 93))) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q3_1_1_eq; cases hnz_q3_1_1_eq
      have hv_q3_1_2_p0 : valid (s45Deg2 78 19 132 10) := hvg0
      have hj_q3_1_2_p0 : toJ (s45Deg2 78 19 132 10) = (1 : ℤ) • g0 := by rw [one_zsmul]
      have hc_q3_1_2_p1 : sieve45DivCanonical 151 (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) =
          true := by decide +kernel
      have h_q3_1_2_p1 := hComb.2.2.1 151 h2 valid toJ hM 70
          (by decide) (s45Deg2 8 12 44 93) hvg1 (hComb.2.1 151 _ hc_q3_1_2_p1)
      have hv_q3_1_2_p1 : valid (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) := h_q3_1_2_p1.1
      have hj_q3_1_2_p1 : toJ (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) = (70 : ℤ) • g1 := by
        rw [h_q3_1_2_p1.2]; exact (natCast_zsmul g1 70).symm
      have hc_q3_1_2_c1 : sieve45DivCanonical 151 (sieve45Add 151 (s45Deg2 78 19 132 10)
          (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93))) = true := by decide +kernel
      have h_q3_1_2_c1 :=
          hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_1_2_p0 hv_q3_1_2_p1 (hComb.2.1 151 _ hc_q3_1_2_c1)
      have hj_q3_1_2_c1 : toJ (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 70 (s45Deg2 8
          12 44 93))) = (1 : ℤ) • g0 + (70 : ℤ) • g1 := by
            rw [h_q3_1_2_c1.2, hj_q3_1_2_p0, hj_q3_1_2_p1]
      have hnz_q3_1_2_eq : sieve45DivEq (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 70
          (s45Deg2 8 12 44 93))) s45Zero = false := by decide +kernel
      have hnz_q3_1_2 : (1 : ℤ) • g0 + (70 : ℤ) • g1 ≠ 0 := by
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_1_2_c1.1 hM.1
          (by rw [hj_q3_1_2_c1, hM.2.1]; exact h0)
        have h1 : sieve45DivEq (sieve45Add 151 (s45Deg2 78 19 132 10) (sieve45Nsmul 151 70 (s45Deg2
            8 12 44 93))) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q3_1_2_eq; cases hnz_q3_1_2_eq
      have hnz_q3_2_0_chk : (sieve45DivCanonical 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) &&
          !(sieve45DivEq (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) s45Zero)) = true := by
            decide +kernel
      have hnz_q3_2_0 : (2 : ℤ) • g0 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_2_0_chk
        have hne := hComb.2.1 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) hnz_q3_2_0_chk.1
        rcases hComb.2.2.1 151 h2 valid toJ hM 2
            (by decide) (s45Deg2 78 19 132 10) hvg0 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q3_2_0_chk; cases hnz_q3_2_0_chk.2
      have hc_q3_2_1_p0 : sieve45DivCanonical 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) =
          true := by decide +kernel
      have h_q3_2_1_p0 := hComb.2.2.1 151 h2 valid toJ hM 2
          (by decide) (s45Deg2 78 19 132 10) hvg0 (hComb.2.1 151 _ hc_q3_2_1_p0)
      have hv_q3_2_1_p0 : valid (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) := h_q3_2_1_p0.1
      have hj_q3_2_1_p0 : toJ (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) = (2 : ℤ) • g0 := by
        rw [h_q3_2_1_p0.2]; exact (natCast_zsmul g0 2).symm
      have hc_q3_2_1_p1 : sieve45DivCanonical 151 (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) =
          true := by decide +kernel
      have h_q3_2_1_p1 := hComb.2.2.1 151 h2 valid toJ hM 35
          (by decide) (s45Deg2 8 12 44 93) hvg1 (hComb.2.1 151 _ hc_q3_2_1_p1)
      have hv_q3_2_1_p1 : valid (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) := h_q3_2_1_p1.1
      have hj_q3_2_1_p1 : toJ (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93)) = (35 : ℤ) • g1 := by
        rw [h_q3_2_1_p1.2]; exact (natCast_zsmul g1 35).symm
      have hc_q3_2_1_c1 : sieve45DivCanonical 151 (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19
          132 10)) (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93))) = true := by decide +kernel
      have h_q3_2_1_c1 :=
          hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_1_p0 hv_q3_2_1_p1 (hComb.2.1 151 _ hc_q3_2_1_c1)
      have hj_q3_2_1_c1 : toJ (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
          (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93))) = (2 : ℤ) • g0 + (35 : ℤ) • g1 := by
            rw [h_q3_2_1_c1.2, hj_q3_2_1_p0, hj_q3_2_1_p1]
      have hnz_q3_2_1_eq : sieve45DivEq (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
          (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93))) s45Zero = false := by decide +kernel
      have hnz_q3_2_1 : (2 : ℤ) • g0 + (35 : ℤ) • g1 ≠ 0 := by
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_1_c1.1 hM.1
          (by rw [hj_q3_2_1_c1, hM.2.1]; exact h0)
        have h1 : sieve45DivEq (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
            (sieve45Nsmul 151 35 (s45Deg2 8 12 44 93))) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q3_2_1_eq; cases hnz_q3_2_1_eq
      have hc_q3_2_2_p0 : sieve45DivCanonical 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) =
          true := by decide +kernel
      have h_q3_2_2_p0 := hComb.2.2.1 151 h2 valid toJ hM 2
          (by decide) (s45Deg2 78 19 132 10) hvg0 (hComb.2.1 151 _ hc_q3_2_2_p0)
      have hv_q3_2_2_p0 : valid (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) := h_q3_2_2_p0.1
      have hj_q3_2_2_p0 : toJ (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10)) = (2 : ℤ) • g0 := by
        rw [h_q3_2_2_p0.2]; exact (natCast_zsmul g0 2).symm
      have hc_q3_2_2_p1 : sieve45DivCanonical 151 (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) =
          true := by decide +kernel
      have h_q3_2_2_p1 := hComb.2.2.1 151 h2 valid toJ hM 70
          (by decide) (s45Deg2 8 12 44 93) hvg1 (hComb.2.1 151 _ hc_q3_2_2_p1)
      have hv_q3_2_2_p1 : valid (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) := h_q3_2_2_p1.1
      have hj_q3_2_2_p1 : toJ (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93)) = (70 : ℤ) • g1 := by
        rw [h_q3_2_2_p1.2]; exact (natCast_zsmul g1 70).symm
      have hc_q3_2_2_c1 : sieve45DivCanonical 151 (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19
          132 10)) (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93))) = true := by decide +kernel
      have h_q3_2_2_c1 :=
          hM.2.2.2.2.2.2.2.2.1 _ _ hv_q3_2_2_p0 hv_q3_2_2_p1 (hComb.2.1 151 _ hc_q3_2_2_c1)
      have hj_q3_2_2_c1 : toJ (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
          (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93))) = (2 : ℤ) • g0 + (70 : ℤ) • g1 := by
            rw [h_q3_2_2_c1.2, hj_q3_2_2_p0, hj_q3_2_2_p1]
      have hnz_q3_2_2_eq : sieve45DivEq (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
          (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93))) s45Zero = false := by decide +kernel
      have hnz_q3_2_2 : (2 : ℤ) • g0 + (70 : ℤ) • g1 ≠ 0 := by
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q3_2_2_c1.1 hM.1
          (by rw [hj_q3_2_2_c1, hM.2.1]; exact h0)
        have h1 : sieve45DivEq (sieve45Add 151 (sieve45Nsmul 151 2 (s45Deg2 78 19 132 10))
            (sieve45Nsmul 151 70 (s45Deg2 8 12 44 93))) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q3_2_2_eq; cases hnz_q3_2_2_eq
      have hnz_q5_chk : (sieve45DivCanonical 151 (sieve45Nsmul 151 21 (s45Deg2 8 12 44 93)) &&
          !(sieve45DivEq (sieve45Nsmul 151 21 (s45Deg2 8 12 44 93)) s45Zero)) = true := by
            decide +kernel
      have hnz_q5 : (21 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
        have hne := hComb.2.1 151 (sieve45Nsmul 151 21 (s45Deg2 8 12 44 93)) hnz_q5_chk.1
        rcases hComb.2.2.1 151 h2 valid toJ hM 21
            (by decide) (s45Deg2 8 12 44 93) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 151 21 (s45Deg2 8 12 44 93)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 151 21 (s45Deg2 8 12 44 93)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
      have hnz_q7_chk : (sieve45DivCanonical 151 (sieve45Nsmul 151 15 (s45Deg2 8 12 44 93)) &&
          !(sieve45DivEq (sieve45Nsmul 151 15 (s45Deg2 8 12 44 93)) s45Zero)) = true := by
            decide +kernel
      have hnz_q7 : (15 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
        have hne := hComb.2.1 151 (sieve45Nsmul 151 15 (s45Deg2 8 12 44 93)) hnz_q7_chk.1
        rcases hComb.2.2.1 151 h2 valid toJ hM 15
            (by decide) (s45Deg2 8 12 44 93) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 151 15 (s45Deg2 8 12 44 93)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 151 15 (s45Deg2 8 12 44 93)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
      have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 105 → q = 3 ∨ q = 5 ∨ q = 7 := by
        intro q hqp hqd
        have hle : q ≤ 105 := Nat.le_of_dvd (by omega) hqd
        have hprod : 105 = 3 * 5 * 7 := by decide
        rw [hprod] at hqd
        simp only [hqp.dvd_mul] at hqd
        rcases hqd with ((h0 | h1) | h2)
        · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
          omega
        · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
          omega
        · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
          omega
      have hker : ∀ d0 d1 : ℕ, d0 < 3 → d1 < 105 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
          d0 = 0 ∧ d1 = 0 := by
        intro d0 d1 hd0 hd1 h0; by_contra hne
        set o0 := 3 / Nat.gcd d0 3
        have ho0_mul : o0 * Nat.gcd d0 3 = 3 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 3)
        have ho0_dvd_s : o0 ∣ 105 := dvd_trans ⟨Nat.gcd d0 3, ho0_mul.symm⟩ (by decide : 3 ∣ 105)
        set o1 := 105 / Nat.gcd d1 105
        have ho1_mul : o1 * Nat.gcd d1 105 = 105 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 105)
        have ho1_dvd_s : o1 ∣ 105 := dvd_trans ⟨Nat.gcd d1 105, ho1_mul.symm⟩
            (by decide : 105 ∣ 105)
        set L := Nat.lcm o0 o1
        have hL_dvd : L ∣ 105 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
            have hgeq : Nat.gcd d1 105 = 105 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
            exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 105) hd1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
        have hqs : q ∣ 105 := dvd_trans hqd hL_dvd
        set t := L / q
        have hqt : q * t = L := Nat.mul_div_cancel' hqd
        set r0 := (t * d0) % 3
        have hr0_lt : r0 < 3 := Nat.mod_lt _ (by omega)
        have hsdvd0 : 3 ∣ q * (t * d0) := by
          rcases ho0_dvd_L with ⟨u, hu⟩
          rcases Nat.gcd_dvd_left d0 3 with ⟨k, hk⟩
          exact ⟨u * k, by
              calc q * (t * d0) = L * (Nat.gcd d0 3 * k) := by
                    (conv_lhs => rw [← mul_assoc, hqt, hk])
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
          have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by
            push_cast; rw [mul_zsmul]
          have hcast : ((t * d0 : ℕ) : ℤ) = ((3 * ((t * d0) / 3) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (3 : ℤ), mul_zsmul, hord0, smul_zero,
              zero_add]
        set r1 := (t * d1) % 105
        have hr1_lt : r1 < 105 := Nat.mod_lt _ (by omega)
        have hsdvd1 : 105 ∣ q * (t * d1) := by
          rcases ho1_dvd_L with ⟨u, hu⟩
          rcases Nat.gcd_dvd_left d1 105 with ⟨k, hk⟩
          exact ⟨u * k, by
              calc q * (t * d1) = L * (Nat.gcd d1 105 * k) := by
                    (conv_lhs => rw [← mul_assoc, hqt, hk])
            _ = (o1 * Nat.gcd d1 105) * (u * k) := by rw [hu]; ring
            _ = 105 * (u * k) := by rw [ho1_mul]⟩
        have hqr1 : 105 ∣ q * r1 := by
          have hdiv := Nat.div_add_mod (t * d1) 105
          have h1 : q * (t * d1) = 105 * (q * ((t * d1) / 105)) + q * r1 := by
            calc q * (t * d1) = q * (105 * ((t * d1) / 105) + r1) := by conv_lhs => rw [← hdiv]
              _ = 105 * (q * ((t * d1) / 105)) + q * r1 := by ring
          exact (Nat.dvd_add_right ⟨q * ((t * d1) / 105), rfl⟩).mp (h1 ▸ hsdvd1)
        have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
          have hdiv := Nat.div_add_mod (t * d1) 105
          have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
            push_cast; rw [mul_zsmul]
          have hcast : ((t * d1 : ℕ) : ℤ) = ((105 * ((t * d1) / 105) : ℕ) : ℤ) + (r1 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (105 : ℤ), mul_zsmul, hord1,
              smul_zero, zero_add]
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
            have hpos : 0 < Nat.gcd d1 105 := Nat.gcd_pos_of_pos_right d1 (by omega)
            have hcop : Nat.Coprime (d1 / Nat.gcd d1 105) o1 := by
              simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
            have hm : o1 ∣ t * (d1 / Nat.gcd d1 105) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
              calc Nat.gcd d1 105 * (t * (d1 / Nat.gcd d1 105)) =
                  t * (Nat.gcd d1 105 * (d1 / Nat.gcd d1 105)) := by ring
                _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 105)]
                _ = 105 * k := hk
                _ = (o1 * Nat.gcd d1 105) * k := by rw [ho1_mul]
                _ = Nat.gcd d1 105 * (o1 * k) := by ring)⟩
            exact hcop.symm.dvd_of_dvd_mul_right hm
          have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
          have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
          have := hqp.two_le; nlinarith
        rcases hq_fac q hqp hqs with rfl | rfl | rfl
        · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 3) (by rw [show 3 * 1 = 3 by decide]; exact hqr0)
          rcases hdvd_0 with ⟨c0, hc0⟩
          have hc0_lt : c0 < 3 := by omega
          have hdvd_1 : 35 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
              (by omega : 0 < 3) (by rw [show 3 * 35 = 105 by decide]; exact hqr1)
          rcases hdvd_1 with ⟨c1, hc1⟩
          have hc1_lt : c1 < 3 := by omega
          have hc0_cases : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 := by omega
          have hc1_cases : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 := by omega
          rcases hc0_cases with rfl | rfl | rfl
          · rcases hc1_cases with rfl | rfl | rfl
            · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
            · have hrv_0 : r0 = 0 := by omega
              have hrv_1 : r1 = 35 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add,
                  Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_0_1 hr_sum0
            · have hrv_0 : r0 = 0 := by omega
              have hrv_1 : r1 = 70 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add,
                  Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_0_2 hr_sum0
          · rcases hc1_cases with rfl | rfl | rfl
            · have hrv_0 : r0 = 1 := by omega
              have hrv_1 : r1 = 0 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
              exact hnz_q3_1_0 hr_sum0
            · have hrv_0 : r0 = 1 := by omega
              have hrv_1 : r1 = 35 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_1_1 hr_sum0
            · have hrv_0 : r0 = 1 := by omega
              have hrv_1 : r1 = 70 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_1_2 hr_sum0
          · rcases hc1_cases with rfl | rfl | rfl
            · have hrv_0 : r0 = 2 := by omega
              have hrv_1 : r1 = 0 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero,
                  Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_2_0 hr_sum0
            · have hrv_0 : r0 = 2 := by omega
              have hrv_1 : r1 = 35 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_2_1 hr_sum0
            · have hrv_0 : r0 = 2 := by omega
              have hrv_1 : r1 = 70 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
              exact hnz_q3_2_2 hr_sum0
        · have hr0_z : r0 = 0 := by
            have hcop : Nat.Coprime 3 5 := by decide
            exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
          have hdvd_1 : 21 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
              (by omega : 0 < 5) (by rw [show 5 * 21 = 105 by decide]; exact hqr1)
          rcases hdvd_1 with ⟨c1, hc1⟩
          have hc1_lt : c1 < 5 := by omega
          have hc_pos : 0 < c1 := by
            by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
          have hr_last0 : (r1 : ℤ) • g1 = 0 := by
            simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
          have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
          rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
          have h1 : (21 : ℤ) • g1 = 0 := by
            have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
            have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((105 : ℤ) • g1) +
                (21 : ℤ) • g1 := by
              have hrc : (r1 : ℤ) = (c1 : ℤ) * (21 : ℤ) := by
                exact_mod_cast (by linarith : r1 = c1 * 21)
              have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
                exact_mod_cast hkm
              have hqs_eq : (5 : ℤ) * (21 : ℤ) = (105 : ℤ) := by decide
              have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (105 : ℤ) + (21 : ℤ) := by
                calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (21 : ℤ) := by rw [hrc]; ring
                  _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (21 : ℤ) := by rw [hkmz]
                  _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (21 : ℤ)) + (21 : ℤ) := by ring
                  _ = (((k * c1) / 5 : ℕ) : ℤ) * (105 : ℤ) + (21 : ℤ) := by rw [hqs_eq]
              rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
            rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
          exact hnz_q5 h1
        · have hr0_z : r0 = 0 := by
            have hcop : Nat.Coprime 3 7 := by decide
            exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
          have hdvd_1 : 15 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
              (by omega : 0 < 7) (by rw [show 7 * 15 = 105 by decide]; exact hqr1)
          rcases hdvd_1 with ⟨c1, hc1⟩
          have hc1_lt : c1 < 7 := by omega
          have hc_pos : 0 < c1 := by
            by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
          have hr_last0 : (r1 : ℤ) • g1 = 0 := by
            simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
          have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
          rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
          have h1 : (15 : ℤ) • g1 = 0 := by
            have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
            have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((105 : ℤ) • g1) +
                (15 : ℤ) • g1 := by
              have hrc : (r1 : ℤ) = (c1 : ℤ) * (15 : ℤ) := by
                exact_mod_cast (by linarith : r1 = c1 * 15)
              have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
                exact_mod_cast hkm
              have hqs_eq : (7 : ℤ) * (15 : ℤ) = (105 : ℤ) := by decide
              have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (105 : ℤ) + (15 : ℤ) := by
                calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (15 : ℤ) := by rw [hrc]; ring
                  _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (15 : ℤ) := by rw [hkmz]
                  _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (15 : ℤ)) + (15 : ℤ) := by ring
                  _ = (((k * c1) / 7 : ℕ) : ℤ) * (105 : ℤ) + (15 : ℤ) := by rw [hqs_eq]
              rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
            rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
          exact hnz_q7 h1
      have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 3 → u1 < 105 → v0 < 3 → v1 < 105 →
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
        set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (105 : ℤ)).toNat
        have hd1_lt : d1 < 105 := by
          have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (105 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 105); omega
        have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
          have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (105 : ℤ) ≠ 0)
          have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (105 : ℤ) := Int.toNat_of_nonneg hnn
          have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (105 : ℤ)
          rw [← hdiv, add_zsmul, mul_comm (105 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
        · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (105 : ℤ) ≠ 0)
          have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (105 : ℤ) = 0 := by omega
          rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
      let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
        match Nat.beq w 0 with
        | true => sieve45Add 151 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 151 a2 b2 w
            match Nat.beq r.1 151 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 151 a2 b2 w).1 151 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 151 a2 b2 w).1 ≠ 151 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
      let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
        List.rec (fun _ => true) (fun hd _ ih cur =>
          let nxt := stepAdd cur step hd.2
          sieve45DivCanonical 151 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
      have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 151)), valid step → toJ step = g →
          ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (k : ℕ),
            chkChain step l cur = true → valid cur → toJ cur = (k : ℤ) • g →
            ∀ i : ℕ, i < l.length → valid (l.getD i (s45Zero, 0)).1 ∧ toJ (l.getD i (s45Zero,
              0)).1 = ((k + i + 1 : ℕ) : ℤ) • g := by
        intro step g hvs hjs l; induction l with
        | nil => intro _ _ _ _ _ i hi; simp at hi
        | cons hd tl ih =>
          intro cur k hchk hvc hjc i hi
          simp only [chkChain, Bool.and_eq_true] at hchk
          have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.2
          have hne : stepAdd cur step hd.2 ≠ s45Invalid := by
            rw [heq]; exact hComb.2.1 151 _ hchk.1.1
          rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
          rw [heq] at hvn hjn
          have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
            rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
          cases i with
          | zero => simpa using And.intro hvn hjn'
          | succ i' =>
            have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
      let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 8 12 44 93, 0), (s45Deg2 36 150 119 3,
          0), (s45Deg2 91 98 83 138, 146), (s45Deg2 97 129 42 129, 113), (s45Deg2 101 33 65 43, 1),
          (s45Deg2 104 111 41 20, 71), (s45Deg2 23 81 146 49, 137), (s45Deg2 43 122 67 24, 81),
          (s45Deg2 120 141 84 8, 53), (s45Deg2 145 64 63 56, 116)]
      have hbaby_chk : chkChain (s45Deg2 8 12 44 93) babyTail s45Zero = true := by decide +kernel
      let getBaby (i : Nat) : Sieve45Div := match i with
      | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
      have hgetBaby : ∀ i : ℕ, i < 11 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
        intro i hi; cases i with
        | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
        | succ j =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have := hchkChain (s45Deg2 8 12 44 93) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
              (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
          simpa only [getBaby, Nat.zero_add] using this
      have hstepB_chk : (sieve45DivCanonical 151 (s45Deg2 11 0 46 5) && sieve45DivEq (stepAdd
          (getBaby 10) (s45Deg2 8 12 44 93) 141) (s45Deg2 11 0 46 5)) = true := by decide +kernel
      have hstepB_ok : valid (s45Deg2 11 0 46 5) ∧ toJ (s45Deg2 11 0 46 5) = (11 : ℤ) • g1 := by
        simp only [Bool.and_eq_true] at hstepB_chk
        have heq := hComb.1 _ _ hstepB_chk.2
        have hne : stepAdd (getBaby 10) (s45Deg2 8 12 44 93) 141 ≠ s45Invalid := by
          rw [heq]; exact hComb.2.1 151 _ hstepB_chk.1
        rcases hgetBaby 10 (by omega) with ⟨hvb, hjb⟩
        rcases hstepAdd (getBaby 10) (s45Deg2 8 12 44 93) 141 hvb hvg1 hne with ⟨hv, hj⟩
        rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
      let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 11 0 46 5, 0), (s45Deg2 86 142 104 118,
          0), (s45Deg2 57 38 125 13, 14), (s45Deg2 12 10 84 14, 58), (s45Deg2 134 88 8 69, 72),
          (s45Deg2 34 79 73 0, 123), (s45Deg2 43 127 139 128, 135), (s45Deg2 120 77 94 39, 60),
          (s45Deg2 104 111 110 131, 35)]
      have hgiant_chk : chkChain (s45Deg2 11 0 46 5) giantTail s45Zero = true := by decide +kernel
      let getGiant (j : Nat) : Sieve45Div := match j with
      | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
      have hgetGiant : ∀ j : ℕ, j < 10 → valid (getGiant j) ∧ toJ (getGiant j) =
          ((11 * j : ℕ) : ℤ) • g1 := by
        intro j hj; cases j with
        | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
        | succ k =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((11 : ℤ) • g1) := by
            rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have h1 :=
              hchkChain (s45Deg2 11 0 46 5) ((11 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
              s45Zero 0 hgiant_chk hM.1 h0z k
              (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
          refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
      let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 78 19 132 10, 0), (s45Deg2 78 19 19 141,
          0)]
      have hext_chk0 : chkChain (s45Deg2 78 19 132 10) extTail0 s45Zero = true := by decide +kernel
      let getExt0 (i : Nat) : Sieve45Div := match i with
      | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
      have hgetExt0 : ∀ i : ℕ, i < 3 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
        intro i hi; cases i with
        | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
        | succ k =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have :=
              hchkChain (s45Deg2 78 19 132 10) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
              (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
          simpa only [getExt0, Nat.zero_add] using this
      let bst : Sieve45NatBST :=
          BinaryTree.node 244047097 (BinaryTree.node 117832991 (BinaryTree.node 40294878
          (BinaryTree.node 23960201 (BinaryTree.node 10699968 (BinaryTree.node 1815576
          (BinaryTree.node 1701571 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 17717749 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 35421453
          (BinaryTree.node 34411683 (BinaryTree.node 31839250 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 37019819 (BinaryTree.nil) (BinaryTree.nil))))
          (BinaryTree.node 71983358 (BinaryTree.node 58193302 (BinaryTree.node 54205702
          (BinaryTree.node 46346522 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 64474493 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 93873212
          (BinaryTree.node 85418875 (BinaryTree.node 84457635 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 98769555 (BinaryTree.nil) (BinaryTree.nil)))))
          (BinaryTree.node 205145698 (BinaryTree.node 186526724 (BinaryTree.node 156656073
          (BinaryTree.node 146681406 (BinaryTree.node 136452932 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 185339369 (BinaryTree.nil) (BinaryTree.nil)))
          (BinaryTree.node 202155487 (BinaryTree.node 194578927 (BinaryTree.node 193164862
          (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 203170179
          (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 229702235 (BinaryTree.node 222757822
          (BinaryTree.node 219036670 (BinaryTree.node 211409488 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 227619822 (BinaryTree.nil) (BinaryTree.nil)))
          (BinaryTree.node 242007139 (BinaryTree.node 234323764 (BinaryTree.node 233311916
          (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 242265640
          (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 424641447 (BinaryTree.node
          304358012 (BinaryTree.node 281118544 (BinaryTree.node 277586886 (BinaryTree.node 269921305
          (BinaryTree.node 251882609 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 279343045 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 293681841
          (BinaryTree.node 289091766 (BinaryTree.node 284971363 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 300646038 (BinaryTree.nil) (BinaryTree.nil))))
          (BinaryTree.node 338060467 (BinaryTree.node 328831215 (BinaryTree.node 321222309
          (BinaryTree.node 318845224 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 330244474 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 386944718
          (BinaryTree.node 386155929 (BinaryTree.node 366744487 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 396908051 (BinaryTree.nil) (BinaryTree.nil)))))
          (BinaryTree.node 491553012 (BinaryTree.node 465191152 (BinaryTree.node 451471650
          (BinaryTree.node 439211328 (BinaryTree.node 437967937 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 458931793 (BinaryTree.nil) (BinaryTree.nil)))
          (BinaryTree.node 486381927 (BinaryTree.node 477057412 (BinaryTree.node 475160231
          (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 487975701
          (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 505999550 (BinaryTree.node 505087764
          (BinaryTree.node 500302673 (BinaryTree.node 499452255 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 505659149 (BinaryTree.nil) (BinaryTree.nil)))
          (BinaryTree.node 512527061 (BinaryTree.node 507094526 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.node 512686784 (BinaryTree.nil) (BinaryTree.nil))))))
      let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (244047097, 1, 39, 17,
          23) (BinaryTree.node (117832991, 1, 1, 134, 0) (BinaryTree.node (40294878, 0, 90, 0,
          17) (BinaryTree.node (23960201, 2, 61, 148, 133) (BinaryTree.node (10699968, 2, 83, 24,
          92) (BinaryTree.node (1815576, 2, 15, 66, 146) (BinaryTree.node (1701571, 1, 90, 85,
          17) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17717749, 0,
          92, 0, 111) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (35421453, 2, 90, 54,
          17) (BinaryTree.node (34411683, 0, 81, 0, 81) (BinaryTree.node (31839250, 1, 56, 118,
          107) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (37019819, 2,
          20, 21, 123) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (71983358, 1, 13, 29,
          126) (BinaryTree.node (58193302, 0, 43, 0, 11) (BinaryTree.node (54205702, 0, 47, 0,
          40) (BinaryTree.node (46346522, 0, 102, 0,
          100) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (64474493, 0,
          21, 0, 55) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (93873212, 2, 50, 51,
          71) (BinaryTree.node (85418875, 1, 82, 47, 93) (BinaryTree.node (84457635, 1, 51, 32,
          83) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (98769555, 1,
          4, 49, 0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (205145698, 1, 72, 96,
          66) (BinaryTree.node (186526724, 2, 79, 7, 100) (BinaryTree.node (156656073, 2, 97, 44,
          17) (BinaryTree.node (146681406, 2, 28, 118, 131) (BinaryTree.node (136452932, 0, 88, 0,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (185339369, 0,
          65, 0, 80) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (202155487, 0, 104, 0,
          89) (BinaryTree.node (194578927, 2, 7, 83, 0) (BinaryTree.node (193164862, 2, 80, 76,
          145) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (203170179, 2,
          102, 123, 100) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (229702235, 1, 47,
          119, 40) (BinaryTree.node (222757822, 0, 25, 0, 56) (BinaryTree.node (219036670, 1, 11,
          77, 0) (BinaryTree.node (211409488, 2, 95, 77,
          91) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (227619822, 2,
          38, 105, 16) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (242007139, 1, 83, 5,
          92) (BinaryTree.node (234323764, 0, 52, 0, 134) (BinaryTree.node (233311916, 0, 45, 0,
          137) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (242265640, 2,
          59, 12, 133) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (424641447, 2, 101,
          102, 148) (BinaryTree.node (304358012, 2, 94, 74, 83) (BinaryTree.node (281118544, 1, 46,
          139, 27) (BinaryTree.node (277586886, 2, 1, 62, 0) (BinaryTree.node (269921305, 2, 100,
          96, 7) (BinaryTree.node (251882609, 1, 62, 99,
          111) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (279343045, 2,
          66, 134, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (293681841, 2, 58, 32,
          49) (BinaryTree.node (289091766, 0, 53, 0, 32) (BinaryTree.node (284971363, 0, 68, 0,
          39) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (300646038, 0,
          80, 0, 145) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (338060467, 0, 40, 0,
          60) (BinaryTree.node (328831215, 1, 98, 68, 148) (BinaryTree.node (321222309, 0, 1, 0,
          0) (BinaryTree.node (318845224, 1, 63, 119,
          9) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (330244474, 1,
          25, 75, 56) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (386944718, 0, 17, 0,
          77) (BinaryTree.node (386155929, 1, 34, 137, 121) (BinaryTree.node (366744487, 1, 8, 107,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (396908051, 2,
          17, 70, 77) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (491553012, 2, 49, 33,
          39) (BinaryTree.node (465191152, 0, 62, 0, 111) (BinaryTree.node (451471650, 1, 78, 31,
          39) (BinaryTree.node (439211328, 0, 97, 0, 17) (BinaryTree.node (437967937, 2, 23, 104,
          147) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (458931793, 0,
          84, 0, 17) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (486381927, 1, 85, 130,
          73) (BinaryTree.node (477057412, 0, 3, 0, 0) (BinaryTree.node (475160231, 2, 37, 28,
          71) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (487975701, 1,
          15, 97, 146) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (505999550, 1, 89, 18,
          122) (BinaryTree.node (505087764, 0, 94, 0, 83) (BinaryTree.node (500302673, 1, 86, 148,
          9) (BinaryTree.node (499452255, 1, 44, 3,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (505659149, 0,
          13, 0, 126) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (512527061, 1, 69, 99,
          64) (BinaryTree.node (507094526, 2, 68, 140,
          39) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (512686784, 1, 22, 127,
          0) (BinaryTree.nil) (BinaryTree.nil))))))
      let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
        @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
          (fun tw => match tw with | BinaryTree.nil => true | _ => false)
          (fun pk _ _ ihl ihr tw => match tw with
            | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
              let d1 := stepAdd (getGiant (c1 / 11)) (getBaby (c1 % 11)) w1
              let dc := stepAdd (getExt0 c0) d1 w0
              Nat.beq pk pk' && Nat.blt c0 3 && Nat.blt c1 105 && Nat.testBit
                0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
                (c0 * 105 + c1) &&
                sieve45DivCanonical 151 d1 && sieve45DivCanonical 151 dc && Nat.beq (sieve45DivPack
                  151 dc) pk && ihl lw && ihr rw
            | BinaryTree.nil => false) t
      have hbstW_ok : chkBST bst bstW = true := by decide +kernel
      have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
          ∃ c0 c1 : ℕ, c0 < 3 ∧ c1 <
            105 ∧ Nat.testBit
            0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a (c0 *
            105 + c1) = true ∧
            ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
              (c1 : ℤ) • g1 ∧ sieve45DivPack 151 dc = pk := by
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
              have hc1_lt : c1 < 105 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
              rcases hgetGiant (c1 / 11) (by omega) with ⟨hvg, hjg⟩
              rcases hgetBaby (c1 % 11) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
              rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 151 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
              rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
              rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 151 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
              refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                  (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
              have hcast : ((11 * (c1 / 11) : ℕ) : ℤ) + ((c1 % 11 : ℕ) : ℤ) = (c1 : ℤ) := by
                exact_mod_cast Nat.div_add_mod c1 11
              rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
            | false =>
              rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
              | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
              | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
      have hyt_0 : sieve45CheckM1Tree 151 158 121 true bst 0 ([(true,
          0x2b003e00000029002700000000000f001b002a000000010019000500050005), (true,
          0xd000000210000000000000044001400000000000b0000000d000000190000), (true,
          0x2a000d0000000b00000000000000110026000f0007000000330044003d0012), (true,
          0x4600000032002500000000002d0027)]) = true := by decide +kernel
      have hytlen_0 : sieve45YTreeLen ([(true,
          0x2b003e00000029002700000000000f001b002a000000010019000500050005), (true,
          0xd000000210000000000000044001400000000000b0000000d000000190000), (true,
          0x2a000d0000000b00000000000000110026000f0007000000330044003d0012), (true,
          0x4600000032002500000000002d0027)]) = 64 := by decide
      have hyt_1 : sieve45CheckM1Tree 151 158 121 true bst 64 ([(true,
          0x13000000310000000000000020000000000006001100000021000700000000), (true,
          0xa004100000000000000000012004100310001000d0000000000000000), (true,
          0x460000003d00450036002100140030001500000036004a000000000000), (true,
          0x2a0000000000000000000d002f00210000000000000004003d0001003c0038)]) = true := by
            decide +kernel
      have hytlen_1 : sieve45YTreeLen ([(true,
          0x13000000310000000000000020000000000006001100000021000700000000), (true,
          0xa004100000000000000000012004100310001000d0000000000000000), (true,
          0x460000003d00450036002100140030001500000036004a000000000000), (true,
          0x2a0000000000000000000d002f00210000000000000004003d0001003c0038)]) = 64 := by decide
      have hyt_2 : sieve45CheckM1Tree 151 158 121 true bst 128 ([(true,
          0x3c00000012003000000000000000000029001c000000210000004500000024), (false, 23), (false,
          20), (false, 0), (false, 7), (false, 28), (false, 5), (false, 5)]) = true := by
            decide +kernel
      have hytlen_2 : sieve45YTreeLen ([(true,
          0x3c00000012003000000000000000000029001c000000210000004500000024), (false, 23), (false,
          20), (false, 0), (false, 7), (false, 28), (false, 5), (false, 5)]) = 23 := by decide
      have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
          (158 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 151 d) = true := by
        by_cases hxc_0 : x.val < 64
        · exact hComb.2.2.2.2.2.2.2.2.2 151 158 121 h2 valid toJ hM
            (by
                decide)
                  (by
                      decide) true bst 0 ([(true,
                        0x2b003e00000029002700000000000f001b002a000000010019000500050005), (true,
                        0xd000000210000000000000044001400000000000b0000000d000000190000), (true,
                        0x2a000d0000000b00000000000000110026000f0007000000330044003d0012), (true,
                        0x4600000032002500000000002d0027)]) hyt_0 x y W hy hs (by omega)
                        (by rw [hytlen_0]; omega) hW
        by_cases hxc_1 : x.val < 128
        · exact hComb.2.2.2.2.2.2.2.2.2 151 158 121 h2 valid toJ hM
            (by
                decide)
                  (by
                      decide) true bst 64 ([(true,
                        0x13000000310000000000000020000000000006001100000021000700000000), (true,
                        0xa004100000000000000000012004100310001000d0000000000000000), (true,
                        0x460000003d00450036002100140030001500000036004a000000000000), (true,
                        0x2a0000000000000000000d002f00210000000000000004003d0001003c0038)]) hyt_1 x
                        y W hy hs (by omega) (by rw [hytlen_1]; omega) hW
        exact hComb.2.2.2.2.2.2.2.2.2 151 158 121 h2 valid toJ hM
            (by
                decide)
                  (by
                      decide) true bst 128 ([(true,
                        0x3c00000012003000000000000000000029001c000000210000004500000024), (false,
                        23), (false, 20), (false, 0), (false, 7), (false, 28), (false, 5), (false,
                        5)]) hyt_2 x y W hy hs (by omega) (by rw [hytlen_2]; omega) hW
      rcases hx_res with ⟨d, hvd, hjd, hmem⟩
      rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 151 d) hmem with ⟨c0, c1, hc0, hc1, hbit,
          dc, hvdc, hjdc, hpk⟩
      have hd_eq : dc = d :=
          hComb.2.2.2.2.2.2.2.2.1 151 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
      have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
        rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
      rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
      have hcode : ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 +
          (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ))).toNat) = c0 * 105 + c1 := by
        have hnn0 := Int.emod_nonneg (m 0 + (2 : ℤ) * m 1) (by omega : (3 : ℤ) ≠ 0)
        have hnn1 := Int.emod_nonneg ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3)
            (by omega : (105 : ℤ) ≠ 0)
        have h0 : (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) = (c0 : ℤ) := by
          rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
        have h1 : ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ) =
            (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
        rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 105 + c1 : ℕ) : ℤ).toNat = c0 * 105 + c1)
      rw [hcode]; exact hbit
  have hp_127 : Nat.testBit 0x7ade3f5c64efcf ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) +
      (((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 127 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 127) ≠ 0 := by decide
      have h2 : (2 : ZMod 127) ≠ 0 := by decide
      have : Fact (Nat.Prime 127) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 127) ≠ 0) := ⟨h5⟩
      rcases hgp 127 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
      have hlo : 0 ≤ x.val := Nat.zero_le _
      have hhi : x.val < 127 := x.val_lt
      rcases hArith 127 hp h2 with ⟨valid, toJ, hM⟩
      set P0 := sieve45BasisModP 127 h2 0
      set P1 := sieve45BasisModP 127 h2 1
      set P2 := sieve45BasisModP 127 h2 2
      set P3 := sieve45BasisModP 127 h2 3
      have hkr_0 : sieve45LinComb 127 (307) (0) (614) (307) = s45Zero := by decide +kernel
      have hk0 : (307 : ℤ) • P0 + (0 : ℤ) • P1 + (614 : ℤ) • P2 + (307 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 127 h2 valid toJ hM (307) (0) (614) (307)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
        rw [hkr_0, hM.2.1] at h; exact h.2.symm
      have hkr_1 : sieve45LinComb 127 (0) (307) (307) (1228) = s45Zero := by decide +kernel
      have hk1 : (0 : ℤ) • P0 + (307 : ℤ) • P1 + (307 : ℤ) • P2 + (1228 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 127 h2 valid toJ hM (0) (307) (307) (1228)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
        rw [hkr_1, hM.2.1] at h; exact h.2.symm
      have hkr_2 : sieve45LinComb 127 (0) (0) (1228) (614) = s45Zero := by decide +kernel
      have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (1228 : ℤ) • P2 + (614 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 127 h2 valid toJ hM (0) (0) (1228) (614)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
        rw [hkr_2, hM.2.1] at h; exact h.2.symm
      have hkr_3 : sieve45LinComb 127 (0) (0) (0) (4298) = s45Zero := by decide +kernel
      have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4298 : ℤ) • P3 = 0 := by
        have h := hComb.2.2.2.2.1 127 h2 valid toJ hM (0) (0) (0) (4298)
            (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
        rw [hkr_3, hM.2.1] at h; exact h.2.symm
      have hdge_0 : sieve45LinComb 127 (0) (0) (614) (307) = s45Deg1 54 0 := by decide +kernel
      have hdg_0 := hComb.2.2.2.2.1 127 h2 valid toJ hM (0) (0) (614) (307)
          (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
      rw [hdge_0] at hdg_0
      have hvg0 : valid (s45Deg1 54 0) := hdg_0.1
      set g0 : J45 (ZMod 127) := toJ (s45Deg1 54 0)
      have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (614 : ℤ) • P2 + (307 : ℤ) • P3 := hdg_0.2
      have hord0 : (2 : ℤ) • g0 = 0 := by
        have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((307 : ℤ) • P0 + (0 : ℤ) • P1 + (614 : ℤ) • P2 +
            (307 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (307 : ℤ) • P1 + (307 : ℤ) • P2 +
            (1228 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1228 : ℤ) • P2 +
            (614 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
            (4298 : ℤ) • P3) := by rw [hg0_eq]; module
        rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
      have hdge_1 : sieve45LinComb 127 (0) (0) (307) (0) = s45Deg2 95 30 75 65 := by decide +kernel
      have hdg_1 := hComb.2.2.2.2.1 127 h2 valid toJ hM (0) (0) (307) (0)
          (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
      rw [hdge_1] at hdg_1
      have hvg1 : valid (s45Deg2 95 30 75 65) := hdg_1.1
      set g1 : J45 (ZMod 127) := toJ (s45Deg2 95 30 75 65)
      have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (307 : ℤ) • P2 + (0 : ℤ) • P3 := hdg_1.2
      have hord1 : (28 : ℤ) • g1 = 0 := by
        have hlin : (28 : ℤ) • g1 = (0 : ℤ) • ((307 : ℤ) • P0 + (0 : ℤ) • P1 + (614 : ℤ) • P2 +
            (307 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (307 : ℤ) • P1 + (307 : ℤ) • P2 +
            (1228 : ℤ) • P3) + (7 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1228 : ℤ) • P2 +
            (614 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
            (4298 : ℤ) • P3) := by rw [hg1_eq]; module
        rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
      set a0 : ℕ := ((m 0 + m 3) % (2 : ℤ)).toNat
      have ha0_lt : a0 < 2 := by
        have hnn : 0 ≤ (m 0 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
        have hlt : (m 0 + m 3) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
        omega
      have ha0_smul : (m 0 + m 3) • g0 = (a0 : ℤ) • g0 := by
        have hnn : 0 ≤ (m 0 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
        have hca : (a0 : ℤ) = (m 0 + m 3) % (2 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod (m 0 + m 3) (2 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
      set a1 : ℕ := (((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ)).toNat
      have ha1_lt : a1 < 28 := by
        have hnn : 0 ≤ ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) := Int.emod_nonneg _
            (by omega)
        have hlt : ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) < (28 : ℤ) :=
            Int.emod_lt_of_pos _ (by omega)
        omega
      have ha1_smul : ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) • g1 = (a1 : ℤ) • g1 := by
        have hnn : 0 ≤ ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) := Int.emod_nonneg _
            (by omega)
        have hca : (a1 : ℤ) = ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) :=
            Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) (28 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
      have hphi_m : (307 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
        have h1 : (307 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
            ((m 0 + m 3) • g0 + ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) • g1) +
            ((m 0) • ((307 : ℤ) • P0 + (0 : ℤ) • P1 + (614 : ℤ) • P2 + (307 : ℤ) • P3) +
            (m 1) • ((0 : ℤ) • P0 + (307 : ℤ) • P1 + (307 : ℤ) • P2 + (1228 : ℤ) • P3) + (-m 0 +
            (-2 : ℤ) * m 1 + (-7 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1228 : ℤ) • P2 +
            (614 : ℤ) • P3) + (m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
            (4298 : ℤ) • P3)) := by
          rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
        rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
      have hnz_q2_0_1_chk : (sieve45DivCanonical 127 (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) &&
          !(sieve45DivEq (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) s45Zero)) = true := by
            decide +kernel
      have hnz_q2_0_1 : (14 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
        have hne := hComb.2.1 127 (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) hnz_q2_0_1_chk.1
        rcases hComb.2.2.1 127 h2 valid toJ hM 14
            (by decide) (s45Deg2 95 30 75 65) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
      have hnz_q2_1_0_chk : (sieve45DivCanonical 127 (s45Deg1 54 0) && !(sieve45DivEq (s45Deg1 54 0)
          s45Zero)) = true := by decide +kernel
      have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
          (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
        have h1 : sieve45DivEq (s45Deg1 54 0) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
      have hv_q2_1_1_p0 : valid (s45Deg1 54 0) := hvg0
      have hj_q2_1_1_p0 : toJ (s45Deg1 54 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
      have hc_q2_1_1_p1 : sieve45DivCanonical 127 (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) =
          true := by decide +kernel
      have h_q2_1_1_p1 := hComb.2.2.1 127 h2 valid toJ hM 14
          (by decide) (s45Deg2 95 30 75 65) hvg1 (hComb.2.1 127 _ hc_q2_1_1_p1)
      have hv_q2_1_1_p1 : valid (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) := h_q2_1_1_p1.1
      have hj_q2_1_1_p1 : toJ (sieve45Nsmul 127 14 (s45Deg2 95 30 75 65)) = (14 : ℤ) • g1 := by
        rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 14).symm
      have hc_q2_1_1_c1 : sieve45DivCanonical 127 (sieve45Add 127 (s45Deg1 54 0) (sieve45Nsmul 127
          14 (s45Deg2 95 30 75 65))) = true := by decide +kernel
      have h_q2_1_1_c1 :=
          hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 127 _ hc_q2_1_1_c1)
      have hj_q2_1_1_c1 : toJ (sieve45Add 127 (s45Deg1 54 0) (sieve45Nsmul 127 14 (s45Deg2 95 30 75
          65))) = (1 : ℤ) • g0 + (14 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
      have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 127 (s45Deg1 54 0) (sieve45Nsmul 127 14 (s45Deg2
          95 30 75 65))) s45Zero = false := by decide +kernel
      have hnz_q2_1_1 : (1 : ℤ) • g0 + (14 : ℤ) • g1 ≠ 0 := by
        intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
          (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
        have h1 : sieve45DivEq (sieve45Add 127 (s45Deg1 54 0) (sieve45Nsmul 127 14 (s45Deg2 95 30 75
            65))) s45Zero = true := by rw [heq]; rfl
        rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
      have hnz_q7_chk : (sieve45DivCanonical 127 (sieve45Nsmul 127 4 (s45Deg2 95 30 75 65)) &&
          !(sieve45DivEq (sieve45Nsmul 127 4 (s45Deg2 95 30 75 65)) s45Zero)) = true := by
            decide +kernel
      have hnz_q7 : (4 : ℤ) • g1 ≠ 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
        have hne := hComb.2.1 127 (sieve45Nsmul 127 4 (s45Deg2 95 30 75 65)) hnz_q7_chk.1
        rcases hComb.2.2.1 127 h2 valid toJ hM 4
            (by decide) (s45Deg2 95 30 75 65) hvg1 hne with ⟨hv, hj⟩
        intro h0; have hj0 : toJ (sieve45Nsmul 127 4 (s45Deg2 95 30 75 65)) = toJ s45Zero := by
          rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
        have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
        have h1 : sieve45DivEq (sieve45Nsmul 127 4 (s45Deg2 95 30 75 65)) s45Zero = true := by
          rw [heq]; rfl
        rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
      have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 28 → q = 2 ∨ q = 7 := by
        intro q hqp hqd
        have hle : q ≤ 28 := Nat.le_of_dvd (by omega) hqd
        have hprod : 28 = 2 * 2 * 7 := by decide
        rw [hprod] at hqd
        simp only [hqp.dvd_mul] at hqd
        rcases hqd with ((h0 | h1) | h2)
        · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
          omega
        · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
          omega
        · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
          omega
      have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 28 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
          d0 = 0 ∧ d1 = 0 := by
        intro d0 d1 hd0 hd1 h0; by_contra hne
        set o0 := 2 / Nat.gcd d0 2
        have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
        have ho0_dvd_s : o0 ∣ 28 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 28)
        set o1 := 28 / Nat.gcd d1 28
        have ho1_mul : o1 * Nat.gcd d1 28 = 28 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 28)
        have ho1_dvd_s : o1 ∣ 28 := dvd_trans ⟨Nat.gcd d1 28, ho1_mul.symm⟩ (by decide : 28 ∣ 28)
        set L := Nat.lcm o0 o1
        have hL_dvd : L ∣ 28 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
        have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
        have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
        have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
        have hL_ne1 : L ≠ 1 := by
          intro hL1; apply hne
          refine ⟨?_, ?_⟩
          · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
            have hgeq : Nat.gcd d0 2 = 2 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
            exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 2) hd0
          · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
            have hgeq : Nat.gcd d1 28 = 28 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
            exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 28) hd1
        obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
        have hqs : q ∣ 28 := dvd_trans hqd hL_dvd
        set t := L / q
        have hqt : q * t = L := Nat.mul_div_cancel' hqd
        set r0 := (t * d0) % 2
        have hr0_lt : r0 < 2 := Nat.mod_lt _ (by omega)
        have hsdvd0 : 2 ∣ q * (t * d0) := by
          rcases ho0_dvd_L with ⟨u, hu⟩
          rcases Nat.gcd_dvd_left d0 2 with ⟨k, hk⟩
          exact ⟨u * k, by
              calc q * (t * d0) = L * (Nat.gcd d0 2 * k) := by
                    (conv_lhs => rw [← mul_assoc, hqt, hk])
            _ = (o0 * Nat.gcd d0 2) * (u * k) := by rw [hu]; ring
            _ = 2 * (u * k) := by rw [ho0_mul]⟩
        have hqr0 : 2 ∣ q * r0 := by
          have hdiv := Nat.div_add_mod (t * d0) 2
          have h1 : q * (t * d0) = 2 * (q * ((t * d0) / 2)) + q * r0 := by
            calc q * (t * d0) = q * (2 * ((t * d0) / 2) + r0) := by conv_lhs => rw [← hdiv]
              _ = 2 * (q * ((t * d0) / 2)) + q * r0 := by ring
          exact (Nat.dvd_add_right ⟨q * ((t * d0) / 2), rfl⟩).mp (h1 ▸ hsdvd0)
        have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
          have hdiv := Nat.div_add_mod (t * d0) 2
          have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by
            push_cast; rw [mul_zsmul]
          have hcast : ((t * d0 : ℕ) : ℤ) = ((2 * ((t * d0) / 2) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero,
              zero_add]
        set r1 := (t * d1) % 28
        have hr1_lt : r1 < 28 := Nat.mod_lt _ (by omega)
        have hsdvd1 : 28 ∣ q * (t * d1) := by
          rcases ho1_dvd_L with ⟨u, hu⟩
          rcases Nat.gcd_dvd_left d1 28 with ⟨k, hk⟩
          exact ⟨u * k, by
              calc q * (t * d1) = L * (Nat.gcd d1 28 * k) := by
                    (conv_lhs => rw [← mul_assoc, hqt, hk])
            _ = (o1 * Nat.gcd d1 28) * (u * k) := by rw [hu]; ring
            _ = 28 * (u * k) := by rw [ho1_mul]⟩
        have hqr1 : 28 ∣ q * r1 := by
          have hdiv := Nat.div_add_mod (t * d1) 28
          have h1 : q * (t * d1) = 28 * (q * ((t * d1) / 28)) + q * r1 := by
            calc q * (t * d1) = q * (28 * ((t * d1) / 28) + r1) := by conv_lhs => rw [← hdiv]
              _ = 28 * (q * ((t * d1) / 28)) + q * r1 := by ring
          exact (Nat.dvd_add_right ⟨q * ((t * d1) / 28), rfl⟩).mp (h1 ▸ hsdvd1)
        have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
          have hdiv := Nat.div_add_mod (t * d1) 28
          have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
            push_cast; rw [mul_zsmul]
          have hcast : ((t * d1 : ℕ) : ℤ) = ((28 * ((t * d1) / 28) : ℕ) : ℤ) + (r1 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero,
              zero_add]
        have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
          have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
          simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
        have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
          rintro ⟨hz0, hz1⟩
          have ho0_t : o0 ∣ t := by
            rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
            have hpos : 0 < Nat.gcd d0 2 := Nat.gcd_pos_of_pos_right d0 (by omega)
            have hcop : Nat.Coprime (d0 / Nat.gcd d0 2) o0 := by
              simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
            have hm : o0 ∣ t * (d0 / Nat.gcd d0 2) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
              calc Nat.gcd d0 2 * (t * (d0 / Nat.gcd d0 2)) = t * (Nat.gcd d0 2 *
                  (d0 / Nat.gcd d0 2)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 2)]
                _ = 2 * k := hk
                _ = (o0 * Nat.gcd d0 2) * k := by rw [ho0_mul]
                _ = Nat.gcd d0 2 * (o0 * k) := by ring)⟩
            exact hcop.symm.dvd_of_dvd_mul_right hm
          have ho1_t : o1 ∣ t := by
            rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
            have hpos : 0 < Nat.gcd d1 28 := Nat.gcd_pos_of_pos_right d1 (by omega)
            have hcop : Nat.Coprime (d1 / Nat.gcd d1 28) o1 := by
              simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
            have hm : o1 ∣ t * (d1 / Nat.gcd d1 28) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
              calc Nat.gcd d1 28 * (t * (d1 / Nat.gcd d1 28)) = t * (Nat.gcd d1 28 *
                  (d1 / Nat.gcd d1 28)) := by ring
                _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 28)]
                _ = 28 * k := hk
                _ = (o1 * Nat.gcd d1 28) * k := by rw [ho1_mul]
                _ = Nat.gcd d1 28 * (o1 * k) := by ring)⟩
            exact hcop.symm.dvd_of_dvd_mul_right hm
          have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
          have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
          have := hqp.two_le; nlinarith
        rcases hq_fac q hqp hqs with rfl | rfl
        · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
          rcases hdvd_0 with ⟨c0, hc0⟩
          have hc0_lt : c0 < 2 := by omega
          have hdvd_1 : 14 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
              (by omega : 0 < 2) (by rw [show 2 * 14 = 28 by decide]; exact hqr1)
          rcases hdvd_1 with ⟨c1, hc1⟩
          have hc1_lt : c1 < 2 := by omega
          have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
          have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
          rcases hc0_cases with rfl | rfl
          · rcases hc1_cases with rfl | rfl
            · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
            · have hrv_0 : r0 = 0 := by omega
              have hrv_1 : r1 = 14 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add,
                  Nat.cast_ofNat] at hr_sum0
              exact hnz_q2_0_1 hr_sum0
          · rcases hc1_cases with rfl | rfl
            · have hrv_0 : r0 = 1 := by omega
              have hrv_1 : r1 = 0 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
              exact hnz_q2_1_0 hr_sum0
            · have hrv_0 : r0 = 1 := by omega
              have hrv_1 : r1 = 14 := by omega
              simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
              exact hnz_q2_1_1 hr_sum0
        · have hr0_z : r0 = 0 := by
            have hcop : Nat.Coprime 2 7 := by decide
            exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
          have hdvd_1 : 4 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
              (by omega : 0 < 7) (by rw [show 7 * 4 = 28 by decide]; exact hqr1)
          rcases hdvd_1 with ⟨c1, hc1⟩
          have hc1_lt : c1 < 7 := by omega
          have hc_pos : 0 < c1 := by
            by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
          have hr_last0 : (r1 : ℤ) • g1 = 0 := by
            simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
          have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
          rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
          have h1 : (4 : ℤ) • g1 = 0 := by
            have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
            have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((28 : ℤ) • g1) +
                (4 : ℤ) • g1 := by
              have hrc : (r1 : ℤ) = (c1 : ℤ) * (4 : ℤ) := by
                exact_mod_cast (by linarith : r1 = c1 * 4)
              have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
                exact_mod_cast hkm
              have hqs_eq : (7 : ℤ) * (4 : ℤ) = (28 : ℤ) := by decide
              have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (28 : ℤ) + (4 : ℤ) := by
                calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (4 : ℤ) := by rw [hrc]; ring
                  _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (4 : ℤ) := by rw [hkmz]
                  _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (4 : ℤ)) + (4 : ℤ) := by ring
                  _ = (((k * c1) / 7 : ℕ) : ℤ) * (28 : ℤ) + (4 : ℤ) := by rw [hqs_eq]
              rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
            rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
          exact hnz_q7 h1
      have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 28 → v0 < 2 → v1 < 28 →
          (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
        intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
        set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ)).toNat
        have hd0_lt : d0 < 2 := by
          have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 2); omega
        have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
          have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
          have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) := Int.toNat_of_nonneg hnn
          have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (2 : ℤ)
          rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
        set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ)).toNat
        have hd1_lt : d1 < 28 := by
          have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 28); omega
        have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
          have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
          have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ) := Int.toNat_of_nonneg hnn
          have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (28 : ℤ)
          rw [← hdiv, add_zsmul, mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
        have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
          have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
              sub_eq_zero.mpr heq
          have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
              ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
          rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
        rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
        refine ⟨?_, ?_⟩
        · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
          have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) = 0 := by omega
          rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
        · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
          have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ) = 0 := by omega
          rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
      let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
        match Nat.beq w 0 with
        | true => sieve45Add 127 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 127 a2 b2 w
            match Nat.beq r.1 127 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 127 a2 b2 w).1 127 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 127 a2 b2 w).1 ≠ 127 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
      let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
        List.rec (fun _ => true) (fun hd _ ih cur =>
          let nxt := stepAdd cur step hd.2
          sieve45DivCanonical 127 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
      have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 127)), valid step → toJ step = g →
          ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (k : ℕ),
            chkChain step l cur = true → valid cur → toJ cur = (k : ℤ) • g →
            ∀ i : ℕ, i < l.length → valid (l.getD i (s45Zero, 0)).1 ∧ toJ (l.getD i (s45Zero,
              0)).1 = ((k + i + 1 : ℕ) : ℤ) • g := by
        intro step g hvs hjs l; induction l with
        | nil => intro _ _ _ _ _ i hi; simp at hi
        | cons hd tl ih =>
          intro cur k hchk hvc hjc i hi
          simp only [chkChain, Bool.and_eq_true] at hchk
          have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.2
          have hne : stepAdd cur step hd.2 ≠ s45Invalid := by
            rw [heq]; exact hComb.2.1 127 _ hchk.1.1
          rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
          rw [heq] at hvn hjn
          have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
            rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
          cases i with
          | zero => simpa using And.intro hvn hjn'
          | succ i' =>
            have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
            simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
      let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 95 30 75 65, 0), (s45Deg2 106 4 81 59,
          0), (s45Deg2 19 1 35 92, 75), (s45Deg2 10 77 59 79, 114), (s45Deg2 60 6 126 25, 113)]
      have hbaby_chk : chkChain (s45Deg2 95 30 75 65) babyTail s45Zero = true := by decide +kernel
      let getBaby (i : Nat) : Sieve45Div := match i with
      | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
      have hgetBaby : ∀ i : ℕ, i < 6 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
        intro i hi; cases i with
        | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
        | succ j =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have :=
              hchkChain (s45Deg2 95 30 75 65) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
              (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
          simpa only [getBaby, Nat.zero_add] using this
      have hstepB_chk : (sieve45DivCanonical 127 (s45Deg2 116 63 28 82) && sieve45DivEq (stepAdd
          (getBaby 5) (s45Deg2 95 30 75 65) 76) (s45Deg2 116 63 28 82)) = true := by decide +kernel
      have hstepB_ok : valid (s45Deg2 116 63 28 82) ∧ toJ (s45Deg2 116 63 28 82) = (6 : ℤ) • g1 :=
          by
        simp only [Bool.and_eq_true] at hstepB_chk
        have heq := hComb.1 _ _ hstepB_chk.2
        have hne : stepAdd (getBaby 5) (s45Deg2 95 30 75 65) 76 ≠ s45Invalid := by
          rw [heq]; exact hComb.2.1 127 _ hstepB_chk.1
        rcases hgetBaby 5 (by omega) with ⟨hvb, hjb⟩
        rcases hstepAdd (getBaby 5) (s45Deg2 95 30 75 65) 76 hvb hvg1 hne with ⟨hv, hj⟩
        rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
      let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 116 63 28 82, 0), (s45Deg2 62 94 9 10,
          0), (s45Deg2 93 71 48 103, 85), (s45Deg2 10 77 68 48, 8)]
      have hgiant_chk : chkChain (s45Deg2 116 63 28 82) giantTail s45Zero = true := by
        decide +kernel
      let getGiant (j : Nat) : Sieve45Div := match j with
      | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
      have hgetGiant : ∀ j : ℕ, j < 5 → valid (getGiant j) ∧ toJ (getGiant j) =
          ((6 * j : ℕ) : ℤ) • g1 := by
        intro j hj; cases j with
        | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
        | succ k =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((6 : ℤ) • g1) := by
            rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have h1 :=
              hchkChain (s45Deg2 116 63 28 82) ((6 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
              s45Zero 0 hgiant_chk hM.1 h0z k
              (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
          refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
      let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 54 0, 0)]
      have hext_chk0 : chkChain (s45Deg1 54 0) extTail0 s45Zero = true := by decide +kernel
      let getExt0 (i : Nat) : Sieve45Div := match i with
      | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
      have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
        intro i hi; cases i with
        | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
        | succ k =>
          have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
          have := hchkChain (s45Deg1 54 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
              (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
          simpa only [getExt0, Nat.zero_add] using this
      let bst : Sieve45NatBST :=
          BinaryTree.node 117900528 (BinaryTree.node 48067811 (BinaryTree.node 3557024
          (BinaryTree.node 82 (BinaryTree.node 55 (BinaryTree.node 0 (BinaryTree.nil)
          (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 23361 (BinaryTree.nil)
          (BinaryTree.nil))) (BinaryTree.node 36033696 (BinaryTree.node 12225908 (BinaryTree.node
          11039258 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 36540376
          (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 93798253 (BinaryTree.node 69929916
          (BinaryTree.node 57023893 (BinaryTree.node 50460623 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 79873214 (BinaryTree.nil) (BinaryTree.nil)))
          (BinaryTree.node 105289561 (BinaryTree.node 100003890 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.node 109384414 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
          182356880 (BinaryTree.node 140048722 (BinaryTree.node 134374605 (BinaryTree.node 127858489
          (BinaryTree.node 122177790 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 135426581 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 162229572
          (BinaryTree.node 152868198 (BinaryTree.node 144352088 (BinaryTree.nil) (BinaryTree.nil))
          (BinaryTree.nil)) (BinaryTree.node 168443265 (BinaryTree.nil) (BinaryTree.nil))))
          (BinaryTree.node 211782881 (BinaryTree.node 197500102 (BinaryTree.node 189032027
          (BinaryTree.node 182456590 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
          (BinaryTree.node 205217145 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 226194606
          (BinaryTree.node 214164253 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 249999626
          (BinaryTree.nil) (BinaryTree.nil)))))
      let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (117900528, 1, 7, 0,
          104) (BinaryTree.node (48067811, 1, 13, 0, 10) (BinaryTree.node (3557024, 0, 8, 0,
          125) (BinaryTree.node (82, 0, 14, 0, 0) (BinaryTree.node (55, 1, 0, 0,
          0) (BinaryTree.node (0, 0, 0, 0,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (23361, 1, 14,
          0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (36033696, 1, 24, 0,
          0) (BinaryTree.node (12225908, 0, 21, 0, 18) (BinaryTree.node (11039258, 1, 16, 0,
          56) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (36540376, 1,
          8, 0, 125) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (93798253, 0, 22, 0,
          17) (BinaryTree.node (69929916, 1, 6, 0, 0) (BinaryTree.node (57023893, 0, 15, 0,
          2) (BinaryTree.node (50460623, 0, 10, 0,
          84) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (79873214, 1,
          26, 0, 102) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (105289561, 0, 11, 0,
          27) (BinaryTree.node (100003890, 1, 5, 0,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (109384414, 1, 19, 0,
          83) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (182356880, 1, 2, 0,
          0) (BinaryTree.node (140048722, 0, 26, 0, 102) (BinaryTree.node (134374605, 0, 1, 0,
          0) (BinaryTree.node (127858489, 0, 27, 0, 53) (BinaryTree.node (122177790, 0, 2, 0,
          0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (135426581, 1,
          18, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (162229572, 1, 23, 0,
          111) (BinaryTree.node (152868198, 1, 9, 0, 115) (BinaryTree.node (144352088, 1, 21, 0,
          18) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (168443265, 0,
          6, 0, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (211782881, 0, 18, 0,
          0) (BinaryTree.node (197500102, 0, 9, 0, 115) (BinaryTree.node (189032027, 0, 3, 0,
          0) (BinaryTree.node (182456590, 1, 25, 0,
          118) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (205217145, 0,
          13, 0, 10) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (226194606, 1, 4, 0,
          0) (BinaryTree.node (214164253, 1, 15, 0,
          2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (249999626, 0, 7, 0,
          104) (BinaryTree.nil) (BinaryTree.nil)))))
      let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
        @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
          (fun tw => match tw with | BinaryTree.nil => true | _ => false)
          (fun pk _ _ ihl ihr tw => match tw with
            | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
              let d1 := stepAdd (getGiant (c1 / 6)) (getBaby (c1 % 6)) w1
              let dc := stepAdd (getExt0 c0) d1 w0
              Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 28 && Nat.testBit 0x7ade3f5c64efcf (c0 *
                28 + c1) &&
                sieve45DivCanonical 127 d1 && sieve45DivCanonical 127 dc && Nat.beq (sieve45DivPack
                  127 dc) pk && ihl lw && ihr rw
            | BinaryTree.nil => false) t
      have hbstW_ok : chkBST bst bstW = true := by decide +kernel
      have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
          ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 < 28 ∧ Nat.testBit 0x7ade3f5c64efcf (c0 * 28 + c1) = true ∧
            ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
              (c1 : ℤ) • g1 ∧ sieve45DivPack 127 dc = pk := by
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
              have hc0_lt : c0 < 2 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
              have hc1_lt : c1 < 28 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
              rcases hgetGiant (c1 / 6) (by omega) with ⟨hvg, hjg⟩
              rcases hgetBaby (c1 % 6) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
              rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 127 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
              rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
              rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 127 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
              refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                  (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
              have hcast : ((6 * (c1 / 6) : ℕ) : ℤ) + ((c1 % 6 : ℕ) : ℤ) = (c1 : ℤ) := by
                exact_mod_cast Nat.div_add_mod c1 6
              rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
            | false =>
              rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
              | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
              | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
      have hyt_0 : sieve45CheckM1Tree 127 307 51 true bst 0 ([(true,
          0x13000000280000000000000000000000150000003b000e0019000500050005), (true,
          0x90000000d002a00000000000f000000030000000000000024000000000000), (true,
          0x2f0022003c003600000006000c0000003b000100000022000000320015), (true,
          0x1a003c00000018001a0004000000000036)]) = true := by decide +kernel
      have hytlen_0 : sieve45YTreeLen ([(true,
          0x13000000280000000000000000000000150000003b000e0019000500050005), (true,
          0x90000000d002a00000000000f000000030000000000000024000000000000), (true,
          0x2f0022003c003600000006000c0000003b000100000022000000320015), (true,
          0x1a003c00000018001a0004000000000036)]) = 64 := by decide
      have hyt_1 : sieve45CheckM1Tree 127 307 51 true bst 64 (([(true,
          0x10003e00030000002f000000030000003d000000240010002e0006), (true,
          0x19000000000034000000070000002400000000001b0000000000340000003b), (true,
          0xb00000028000e0000001a000e001d0029000b0008002000000000), (false, 18), (false, 39),
          (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 0), (false, 35), (false, 25),
          (false, 0), (false, 0), (false, 0), (false, 21), (false, 5), (false, 5)])) = true := by
            decide +kernel
      have hytlen_1 : sieve45YTreeLen (([(true,
          0x10003e00030000002f000000030000003d000000240010002e0006), (true,
          0x19000000000034000000070000002400000000001b0000000000340000003b), (true,
          0xb00000028000e0000001a000e001d0029000b0008002000000000), (false, 18), (false, 39),
          (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 0), (false, 35), (false, 25),
          (false, 0), (false, 0), (false, 0), (false, 21), (false, 5), (false, 5)])) = 63 := by
            decide
      have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
          (307 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 127 d) = true := by
        by_cases hxc_0 : x.val < 64
        · exact hComb.2.2.2.2.2.2.2.2.2 127 307 51 h2 valid toJ hM
            (by
                decide)
                  (by
                      decide) true bst 0 ([(true,
                        0x13000000280000000000000000000000150000003b000e0019000500050005), (true,
                        0x90000000d002a00000000000f000000030000000000000024000000000000), (true,
                        0x2f0022003c003600000006000c0000003b000100000022000000320015), (true,
                        0x1a003c00000018001a0004000000000036)]) hyt_0 x y W hy hs (by omega)
                        (by rw [hytlen_0]; omega) hW
        exact hComb.2.2.2.2.2.2.2.2.2 127 307 51 h2 valid toJ hM
            (by
                decide)
                  (by
                      decide) true bst 64 (([(true,
                        0x10003e00030000002f000000030000003d000000240010002e0006), (true,
                        0x19000000000034000000070000002400000000001b0000000000340000003b), (true,
                        0xb00000028000e0000001a000e001d0029000b0008002000000000), (false, 18),
                        (false, 39), (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false,
                        0), (false, 35), (false, 25), (false, 0), (false, 0), (false, 0), (false,
                        21), (false, 5), (false, 5)])) hyt_1 x y W hy hs
                          (by omega) (by rw [hytlen_1]; omega) hW
      rcases hx_res with ⟨d, hvd, hjd, hmem⟩
      rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 127 d) hmem with ⟨c0, c1, hc0, hc1, hbit,
          dc, hvdc, hjdc, hpk⟩
      have hd_eq : dc = d :=
          hComb.2.2.2.2.2.2.2.2.1 127 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
      have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
        rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
      rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
      have hcode : ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) + (((7 : ℤ) * m 1 + m 2 +
          (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = c0 * 28 + c1 := by
        have hnn0 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
        have hnn1 := Int.emod_nonneg ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3)
            (by omega : (28 : ℤ) ≠ 0)
        have h0 : (m 0 + m 3) % (2 : ℤ) = (c0 : ℤ) := by
          rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
        have h1 : ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) = (c1 : ℤ) := by
          rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
        rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 28 + c1 : ℕ) : ℤ).toNat = c0 * 28 + c1)
      rw [hcode]; exact hbit
  exact ⟨hp_151, hp_127⟩

end SingmastersConjecture
