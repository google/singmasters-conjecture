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
# Mordell–Weil Sieve Stage 1 Batch5 (Pillar 6)

Proves `sieve45_stage1_batch_5` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch5`). -/
theorem sieve45_stage1_batch_5 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 23 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 23) ≠ 0 := by decide
  have h2 : (2 : ZMod 23) ≠ 0 := by decide
  have : Fact (Nat.Prime 23) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 23) ≠ 0) := ⟨h5⟩
  rcases hgp 23 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 23 := x.val_lt
  rcases hArith 23 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 23 h2 0
  set P1 := sieve45BasisModP 23 h2 1
  set P2 := sieve45BasisModP 23 h2 2
  set P3 := sieve45BasisModP 23 h2 3
  have hkr_0 : sieve45LinComb 23 (1) (3) (1) (37) = s45Zero := by decide +kernel
  have hk0 : (1 : ℤ) • P0 + (3 : ℤ) • P1 + (1 : ℤ) • P2 + (37 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 23 h2 valid toJ hM (1) (3) (1) (37)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 23 (0) (4) (0) (16) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (4 : ℤ) • P1 + (0 : ℤ) • P2 + (16 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (4) (0) (16)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 23 (0) (0) (2) (30) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (2 : ℤ) • P2 + (30 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (0) (2) (30)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 23 (0) (0) (0) (90) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (90 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (0) (0) (90)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 23 (0) (0) (1) (15) = s45Deg1 11 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (0) (1) (15)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg1 11 0) := hdg_0.1
  set g0 : J45 (ZMod 23) := toJ (s45Deg1 11 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (1 : ℤ) • P2 + (15 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((1 : ℤ) • P0 + (3 : ℤ) • P1 + (1 : ℤ) • P2 +
        (37 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (4 : ℤ) • P1 + (0 : ℤ) • P2 + (16 : ℤ) • P3) +
        (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2 : ℤ) • P2 + (30 : ℤ) • P3) +
        (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (90 : ℤ) • P3) := by
          rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 23 (0) (0) (0) (45) = s45Deg2 16 13 0 0 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (0) (0) (45)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 16 13 0 0) := hdg_1.1
  set g1 : J45 (ZMod 23) := toJ (s45Deg2 16 13 0 0)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (45 : ℤ) • P3 := hdg_1.2
  have hord1 : (2 : ℤ) • g1 = 0 := by
    have hlin : (2 : ℤ) • g1 = (0 : ℤ) • ((1 : ℤ) • P0 + (3 : ℤ) • P1 + (1 : ℤ) • P2 +
        (37 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (4 : ℤ) • P1 + (0 : ℤ) • P2 + (16 : ℤ) • P3) +
        (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2 : ℤ) • P2 + (30 : ℤ) • P3) +
        (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (90 : ℤ) • P3) := by
          rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_2 : sieve45LinComb 23 (0) (1) (1) (20) = s45Deg2 14 12 5 11 := by decide +kernel
  have hdg_2 := hComb.2.2.2.2.1 23 h2 valid toJ hM (0) (1) (1) (20)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_2]; decide)
  rw [hdge_2] at hdg_2
  have hvg2 : valid (s45Deg2 14 12 5 11) := hdg_2.1
  set g2 : J45 (ZMod 23) := toJ (s45Deg2 14 12 5 11)
  have hg2_eq : g2 = (0 : ℤ) • P0 + (1 : ℤ) • P1 + (1 : ℤ) • P2 + (20 : ℤ) • P3 := hdg_2.2
  have hord2 : (180 : ℤ) • g2 = 0 := by
    have hlin : (180 : ℤ) • g2 = (0 : ℤ) • ((1 : ℤ) • P0 + (3 : ℤ) • P1 + (1 : ℤ) • P2 +
        (37 : ℤ) • P3) + (45 : ℤ) • ((0 : ℤ) • P0 + (4 : ℤ) • P1 + (0 : ℤ) • P2 + (16 : ℤ) • P3) +
        (90 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2 : ℤ) • P2 + (30 : ℤ) • P3) +
        (2 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (90 : ℤ) • P3) := by
          rw [hg2_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 1 + m 2) % (2 : ℤ)).toNat
  have ha0_lt : a0 < 2 := by
    have hnn : 0 ≤ (m 1 + m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 1 + m 2) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 1 + m 2) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 1 + m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 1 + m 2) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 1 + m 2) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ)).toNat
  have ha1_lt : a1 < 2 := by
    have hnn : 0 ≤ (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : (m 0 + m 1 + m 2 + m 3) • g1 = (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 0 + m 1 + m 2 + m 3) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  set a2 : ℕ := (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
      (136 : ℤ) * m 3) % (180 : ℤ)).toNat
  have ha2_lt : a2 < 180 := by
    have hnn : 0 ≤ ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) % (180 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ) <
        (180 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha2_smul : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) • g2 =
      (a2 : ℤ) • g2 := by
    have hnn : 0 ≤ ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) % (180 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a2 : ℤ) = ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) % (180 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) (180 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (180 : ℤ), mul_zsmul, hord2, smul_zero, zero_add, hca]
  have hphi_m : (1 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 + (a2 : ℤ) • g2 := by
    have h1 : (1 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + (m 0 + m 1 + m 2 + m 3) • g1 + ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 +
        (120 : ℤ) * m 2 + (136 : ℤ) * m 3) • g2) + ((m 0) • ((1 : ℤ) • P0 + (3 : ℤ) • P1 +
        (1 : ℤ) • P2 + (37 : ℤ) • P3) + ((-32 : ℤ) * m 0 + (-10 : ℤ) * m 1 + (-30 : ℤ) * m 2 +
        (-34 : ℤ) * m 3) • ((0 : ℤ) • P0 + (4 : ℤ) • P1 + (0 : ℤ) • P2 + (16 : ℤ) • P3) +
        ((-63 : ℤ) * m 0 + (-21 : ℤ) * m 1 + (-60 : ℤ) * m 2 + (-68 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (2 : ℤ) • P2 + (30 : ℤ) • P3) + ((-2 : ℤ) * m 0 + -m 1 + (-2 : ℤ) * m 2 +
        (-2 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (90 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, hg2_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul, ha2_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_0_1_chk : (sieve45DivCanonical 23 (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) &&
      !(sieve45DivEq (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) s45Zero)) = true := by decide +kernel
  have hnz_q2_0_0_1 : (90 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_0_1_chk
    have hne := hComb.2.1 23 (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) hnz_q2_0_0_1_chk.1
    rcases hComb.2.2.1 23 h2 valid toJ hM 90 (by decide) (s45Deg2 14 12 5 11) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_0_1_chk; cases hnz_q2_0_0_1_chk.2
  have hnz_q2_0_1_0_chk : (sieve45DivCanonical 23 (s45Deg2 16 13 0 0) && !(sieve45DivEq (s45Deg2 16
      13 0 0) s45Zero)) = true := by decide +kernel
  have hnz_q2_0_1_0 : (1 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg1 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g1).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 16 13 0 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_0_chk; cases hnz_q2_0_1_0_chk.2
  have hv_q2_0_1_1_p0 : valid (s45Deg2 16 13 0 0) := hvg1
  have hj_q2_0_1_1_p0 : toJ (s45Deg2 16 13 0 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_0_1_1_p1 : sieve45DivCanonical 23 (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = true :=
      by decide +kernel
  have h_q2_0_1_1_p1 := hComb.2.2.1 23 h2 valid toJ hM 90
      (by decide) (s45Deg2 14 12 5 11) hvg2 (hComb.2.1 23 _ hc_q2_0_1_1_p1)
  have hv_q2_0_1_1_p1 : valid (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) := h_q2_0_1_1_p1.1
  have hj_q2_0_1_1_p1 : toJ (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = (90 : ℤ) • g2 := by
    rw [h_q2_0_1_1_p1.2]; exact (natCast_zsmul g2 90).symm
  have hc_q2_0_1_1_c1 : sieve45DivCanonical 23 (sieve45Add 23 (s45Deg2 16 13 0 0) (sieve45Nsmul 23
      90 (s45Deg2 14 12 5 11))) = true := by decide +kernel
  have h_q2_0_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_0_1_1_p0 hv_q2_0_1_1_p1 (hComb.2.1 23 _ hc_q2_0_1_1_c1)
  have hj_q2_0_1_1_c1 : toJ (sieve45Add 23 (s45Deg2 16 13 0 0) (sieve45Nsmul 23 90 (s45Deg2 14 12 5
      11))) = (1 : ℤ) • g1 + (90 : ℤ) • g2 := by
        rw [h_q2_0_1_1_c1.2, hj_q2_0_1_1_p0, hj_q2_0_1_1_p1]
  have hnz_q2_0_1_1_eq : sieve45DivEq (sieve45Add 23 (s45Deg2 16 13 0 0) (sieve45Nsmul 23 90
      (s45Deg2 14 12 5 11))) s45Zero = false := by decide +kernel
  have hnz_q2_0_1_1 : (1 : ℤ) • g1 + (90 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_0_1_1_c1.1 hM.1
      (by rw [hj_q2_0_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 23 (s45Deg2 16 13 0 0) (sieve45Nsmul 23 90 (s45Deg2 14 12 5
        11))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_1_eq; cases hnz_q2_0_1_1_eq
  have hnz_q2_1_0_0_chk : (sieve45DivCanonical 23 (s45Deg1 11 0) && !(sieve45DivEq (s45Deg1 11 0)
      s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg1 11 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_0_chk; cases hnz_q2_1_0_0_chk.2
  have hv_q2_1_0_1_p0 : valid (s45Deg1 11 0) := hvg0
  have hj_q2_1_0_1_p0 : toJ (s45Deg1 11 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_0_1_p1 : sieve45DivCanonical 23 (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = true :=
      by decide +kernel
  have h_q2_1_0_1_p1 := hComb.2.2.1 23 h2 valid toJ hM 90
      (by decide) (s45Deg2 14 12 5 11) hvg2 (hComb.2.1 23 _ hc_q2_1_0_1_p1)
  have hv_q2_1_0_1_p1 : valid (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) := h_q2_1_0_1_p1.1
  have hj_q2_1_0_1_p1 : toJ (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = (90 : ℤ) • g2 := by
    rw [h_q2_1_0_1_p1.2]; exact (natCast_zsmul g2 90).symm
  have hc_q2_1_0_1_c1 : sieve45DivCanonical 23 (sieve45Add 23 (s45Deg1 11 0) (sieve45Nsmul 23 90
      (s45Deg2 14 12 5 11))) = true := by decide +kernel
  have h_q2_1_0_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_0_1_p0 hv_q2_1_0_1_p1 (hComb.2.1 23 _ hc_q2_1_0_1_c1)
  have hj_q2_1_0_1_c1 : toJ (sieve45Add 23 (s45Deg1 11 0) (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)))
      = (1 : ℤ) • g0 + (90 : ℤ) • g2 := by rw [h_q2_1_0_1_c1.2, hj_q2_1_0_1_p0, hj_q2_1_0_1_p1]
  have hnz_q2_1_0_1_eq : sieve45DivEq (sieve45Add 23 (s45Deg1 11 0) (sieve45Nsmul 23 90 (s45Deg2 14
      12 5 11))) s45Zero = false := by decide +kernel
  have hnz_q2_1_0_1 : (1 : ℤ) • g0 + (90 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_0_1_c1.1 hM.1
      (by rw [hj_q2_1_0_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 23 (s45Deg1 11 0) (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)))
        s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_1_eq; cases hnz_q2_1_0_1_eq
  have hv_q2_1_1_0_p0 : valid (s45Deg1 11 0) := hvg0
  have hj_q2_1_1_0_p0 : toJ (s45Deg1 11 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hv_q2_1_1_0_p1 : valid (s45Deg2 16 13 0 0) := hvg1
  have hj_q2_1_1_0_p1 : toJ (s45Deg2 16 13 0 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_1_1_0_c1 : sieve45DivCanonical 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) =
      true := by decide +kernel
  have h_q2_1_1_0_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_0_p0 hv_q2_1_1_0_p1 (hComb.2.1 23 _ hc_q2_1_1_0_c1)
  have hj_q2_1_1_0_c1 : toJ (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) =
      (1 : ℤ) • g0 + (1 : ℤ) • g1 := by rw [h_q2_1_1_0_c1.2, hj_q2_1_1_0_p0, hj_q2_1_1_0_p1]
  have hnz_q2_1_1_0_eq : sieve45DivEq (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) s45Zero =
      false := by decide +kernel
  have hnz_q2_1_1_0 : (1 : ℤ) • g0 + (1 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_0_c1.1 hM.1
      (by rw [hj_q2_1_1_0_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_0_eq; cases hnz_q2_1_1_0_eq
  have hv_q2_1_1_1_p0 : valid (s45Deg1 11 0) := hvg0
  have hj_q2_1_1_1_p0 : toJ (s45Deg1 11 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hv_q2_1_1_1_p1 : valid (s45Deg2 16 13 0 0) := hvg1
  have hj_q2_1_1_1_p1 : toJ (s45Deg2 16 13 0 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_1_1_1_p2 : sieve45DivCanonical 23 (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = true :=
      by decide +kernel
  have h_q2_1_1_1_p2 := hComb.2.2.1 23 h2 valid toJ hM 90
      (by decide) (s45Deg2 14 12 5 11) hvg2 (hComb.2.1 23 _ hc_q2_1_1_1_p2)
  have hv_q2_1_1_1_p2 : valid (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) := h_q2_1_1_1_p2.1
  have hj_q2_1_1_1_p2 : toJ (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11)) = (90 : ℤ) • g2 := by
    rw [h_q2_1_1_1_p2.2]; exact (natCast_zsmul g2 90).symm
  have hc_q2_1_1_1_c1 : sieve45DivCanonical 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) =
      true := by decide +kernel
  have h_q2_1_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_1_p0 hv_q2_1_1_1_p1 (hComb.2.1 23 _ hc_q2_1_1_1_c1)
  have hj_q2_1_1_1_c1 : toJ (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0)) =
      (1 : ℤ) • g0 + (1 : ℤ) • g1 := by rw [h_q2_1_1_1_c1.2, hj_q2_1_1_1_p0, hj_q2_1_1_1_p1]
  have hc_q2_1_1_1_c2 : sieve45DivCanonical 23 (sieve45Add 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2
      16 13 0 0)) (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11))) = true := by decide +kernel
  have h_q2_1_1_1_c2 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ h_q2_1_1_1_c1.1 hv_q2_1_1_1_p2 (hComb.2.1 23 _ hc_q2_1_1_1_c2)
  have hj_q2_1_1_1_c2 : toJ (sieve45Add 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0))
      (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11))) = (1 : ℤ) • g0 + (1 : ℤ) • g1 + (90 : ℤ) • g2 := by
        rw [h_q2_1_1_1_c2.2, hj_q2_1_1_1_c1, hj_q2_1_1_1_p2]
  have hnz_q2_1_1_1_eq : sieve45DivEq (sieve45Add 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0
      0)) (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1_1 : (1 : ℤ) • g0 + (1 : ℤ) • g1 + (90 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_1_c2.1 hM.1
      (by rw [hj_q2_1_1_1_c2, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 23 (sieve45Add 23 (s45Deg1 11 0) (s45Deg2 16 13 0 0))
        (sieve45Nsmul 23 90 (s45Deg2 14 12 5 11))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_1_eq; cases hnz_q2_1_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 23 (sieve45Nsmul 23 60 (s45Deg2 14 12 5 11)) &&
      !(sieve45DivEq (sieve45Nsmul 23 60 (s45Deg2 14 12 5 11)) s45Zero)) = true := by decide +kernel
  have hnz_q3 : (60 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 23 (sieve45Nsmul 23 60 (s45Deg2 14 12 5 11)) hnz_q3_chk.1
    rcases hComb.2.2.1 23 h2 valid toJ hM 60 (by decide) (s45Deg2 14 12 5 11) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 23 60 (s45Deg2 14 12 5 11)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 23 60 (s45Deg2 14 12 5 11)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 23 (sieve45Nsmul 23 36 (s45Deg2 14 12 5 11)) &&
      !(sieve45DivEq (sieve45Nsmul 23 36 (s45Deg2 14 12 5 11)) s45Zero)) = true := by decide +kernel
  have hnz_q5 : (36 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 23 (sieve45Nsmul 23 36 (s45Deg2 14 12 5 11)) hnz_q5_chk.1
    rcases hComb.2.2.1 23 h2 valid toJ hM 36 (by decide) (s45Deg2 14 12 5 11) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 23 36 (s45Deg2 14 12 5 11)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 23 36 (s45Deg2 14 12 5 11)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 180 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 180 := Nat.le_of_dvd (by omega) hqd
    have hprod : 180 = 2 * 2 * 3 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 d1 d2 : ℕ, d0 < 2 → d1 < 2 → d2 < 180 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 +
      (d2 : ℤ) • g2 = 0 → d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
    intro d0 d1 d2 hd0 hd1 hd2 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 180 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 180)
    set o1 := 2 / Nat.gcd d1 2
    have ho1_mul : o1 * Nat.gcd d1 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 2)
    have ho1_dvd_s : o1 ∣ 180 := dvd_trans ⟨Nat.gcd d1 2, ho1_mul.symm⟩ (by decide : 2 ∣ 180)
    set o2 := 180 / Nat.gcd d2 180
    have ho2_mul : o2 * Nat.gcd d2 180 = 180 := Nat.div_mul_cancel (Nat.gcd_dvd_right d2 180)
    have ho2_dvd_s : o2 ∣ 180 := dvd_trans ⟨Nat.gcd d2 180, ho2_mul.symm⟩ (by decide : 180 ∣ 180)
    set L := Nat.lcm o0 (Nat.lcm o1 o2)
    have hL_dvd : L ∣ 180 := Nat.lcm_dvd ho0_dvd_s (Nat.lcm_dvd ho1_dvd_s ho2_dvd_s)
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 _
    have ho1_dvd_L : o1 ∣ L := dvd_trans (Nat.dvd_lcm_left o1 o2) (Nat.dvd_lcm_right o0 _)
    have ho2_dvd_L : o2 ∣ L := dvd_trans (Nat.dvd_lcm_right o1 o2) (Nat.dvd_lcm_right o0 _)
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 2 = 2 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 2) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 2 = 2 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 2) hd1
      · have ho1 : o2 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho2_dvd_L)
        have hgeq : Nat.gcd d2 180 = 180 := by rw [ho1, one_mul] at ho2_mul; exact ho2_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d2 180) hd2
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 180 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 2
    have hr0_lt : r0 < 2 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 2 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 2 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 2 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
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
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((2 * ((t * d0) / 2) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 2
    have hr1_lt : r1 < 2 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 2 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 2 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 2 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 2) * (u * k) := by rw [hu]; ring
        _ = 2 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 2 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 2
      have h1 : q * (t * d1) = 2 * (q * ((t * d1) / 2)) + q * r1 := by
        calc q * (t * d1) = q * (2 * ((t * d1) / 2) + r1) := by conv_lhs => rw [← hdiv]
          _ = 2 * (q * ((t * d1) / 2)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 2), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 2
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((2 * ((t * d1) / 2) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    set r2 := (t * d2) % 180
    have hr2_lt : r2 < 180 := Nat.mod_lt _ (by omega)
    have hsdvd2 : 180 ∣ q * (t * d2) := by
      rcases ho2_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d2 180 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d2) = L * (Nat.gcd d2 180 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o2 * Nat.gcd d2 180) * (u * k) := by rw [hu]; ring
        _ = 180 * (u * k) := by rw [ho2_mul]⟩
    have hqr2 : 180 ∣ q * r2 := by
      have hdiv := Nat.div_add_mod (t * d2) 180
      have h1 : q * (t * d2) = 180 * (q * ((t * d2) / 180)) + q * r2 := by
        calc q * (t * d2) = q * (180 * ((t * d2) / 180) + r2) := by conv_lhs => rw [← hdiv]
          _ = 180 * (q * ((t * d2) / 180)) + q * r2 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d2) / 180), rfl⟩).mp (h1 ▸ hsdvd2)
    have hr2_smul : (t : ℤ) • ((d2 : ℤ) • g2) = (r2 : ℤ) • g2 := by
      have hdiv := Nat.div_add_mod (t * d2) 180
      have h1 : (t : ℤ) • ((d2 : ℤ) • g2) = ((t * d2 : ℕ) : ℤ) • g2 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d2 : ℕ) : ℤ) = ((180 * ((t * d2) / 180) : ℕ) : ℤ) + (r2 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (180 : ℤ), mul_zsmul, hord2, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 + (r2 : ℤ) • g2 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1 + (d2 : ℤ) • g2) = 0 := by
        rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul, hr2_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0 ∧ r2 = 0) := by
      rintro ⟨hz0, hz1, hz2⟩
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
        have hpos : 0 < Nat.gcd d1 2 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 2) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 2) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 2 * (t * (d1 / Nat.gcd d1 2)) = t * (Nat.gcd d1 2 *
              (d1 / Nat.gcd d1 2)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 2)]
            _ = 2 * k := hk
            _ = (o1 * Nat.gcd d1 2) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 2 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho2_t : o2 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz2 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d2 180 := Nat.gcd_pos_of_pos_right d2 (by omega)
        have hcop : Nat.Coprime (d2 / Nat.gcd d2 180) o2 := by
          simpa [o2] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o2 ∣ t * (d2 / Nat.gcd d2 180) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d2 180 * (t * (d2 / Nat.gcd d2 180)) = t * (Nat.gcd d2 180 *
              (d2 / Nat.gcd d2 180)) := by ring
            _ = t * d2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 180)]
            _ = 180 * k := hk
            _ = (o2 * Nat.gcd d2 180) * k := by rw [ho2_mul]
            _ = Nat.gcd d2 180 * (o2 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t (Nat.lcm_dvd ho1_t ho2_t)
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 1 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hdvd_2 : 90 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 90 = 180 by decide]; exact hqr2)
      rcases hdvd_2 with ⟨c2, hc2⟩
      have hc2_lt : c2 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      have hc2_cases : c2 = 0 ∨ c2 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · rcases hc2_cases with rfl | rfl
          · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0), (by omega : r2 = 0)⟩
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 0 := by omega
            have hrv_2 : r2 = 90 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, zero_add,
                Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_0_1 hr_sum0
        · rcases hc2_cases with rfl | rfl
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 1 := by omega
            have hrv_2 : r2 = 0 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, zero_add, add_zero,
                Nat.cast_one] at hr_sum0
            exact hnz_q2_0_1_0 hr_sum0
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 1 := by omega
            have hrv_2 : r2 = 90 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_one,
                Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_1_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · rcases hc2_cases with rfl | rfl
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 0 := by omega
            have hrv_2 : r2 = 0 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, add_zero,
                Nat.cast_one] at hr_sum0
            exact hnz_q2_1_0_0 hr_sum0
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 0 := by omega
            have hrv_2 : r2 = 90 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one,
                Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_0_1 hr_sum0
        · rcases hc2_cases with rfl | rfl
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 1 := by omega
            have hrv_2 : r2 = 0 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_zero, zero_zsmul, add_zero,
                Nat.cast_one] at hr_sum0
            exact hnz_q2_1_1_0 hr_sum0
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 1 := by omega
            have hrv_2 : r2 = 90 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hr1_z : r1 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr1) hr1_lt
      have hdvd_2 : 60 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 60 = 180 by decide]; exact hqr2)
      rcases hdvd_2 with ⟨c2, hc2⟩
      have hc2_lt : c2 < 3 := by omega
      have hc_pos : 0 < c2 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, hr1_z, by omega⟩
      have hr_last0 : (r2 : ℤ) • g2 = 0 := by
        simp only [hr0_z, hr1_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c2 hc2_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (60 : ℤ) • g2 = 0 := by
        have hkm : k * c2 = 3 * ((k * c2) / 3) + 1 := by linarith [Nat.div_add_mod (k * c2) 3]
        have h2 : (k : ℤ) • ((r2 : ℤ) • g2) = (((k * c2) / 3 : ℕ) : ℤ) • ((180 : ℤ) • g2) +
            (60 : ℤ) • g2 := by
          have hrc : (r2 : ℤ) = (c2 : ℤ) * (60 : ℤ) := by
            exact_mod_cast (by linarith : r2 = c2 * 60)
          have hkmz : (k : ℤ) * (c2 : ℤ) = (3 : ℤ) * (((k * c2) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (60 : ℤ) = (180 : ℤ) := by decide
          have hsc : (k : ℤ) * (r2 : ℤ) = (((k * c2) / 3 : ℕ) : ℤ) * (180 : ℤ) + (60 : ℤ) := by
            calc (k : ℤ) * (r2 : ℤ) = ((k : ℤ) * (c2 : ℤ)) * (60 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c2) / 3 : ℕ) : ℤ) + 1) * (60 : ℤ) := by rw [hkmz]
              _ = (((k * c2) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (60 : ℤ)) + (60 : ℤ) := by ring
              _ = (((k * c2) / 3 : ℕ) : ℤ) * (180 : ℤ) + (60 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord2, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hr1_z : r1 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr1) hr1_lt
      have hdvd_2 : 36 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 36 = 180 by decide]; exact hqr2)
      rcases hdvd_2 with ⟨c2, hc2⟩
      have hc2_lt : c2 < 5 := by omega
      have hc_pos : 0 < c2 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, hr1_z, by omega⟩
      have hr_last0 : (r2 : ℤ) • g2 = 0 := by
        simp only [hr0_z, hr1_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c2 hc2_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g2 = 0 := by
        have hkm : k * c2 = 5 * ((k * c2) / 5) + 1 := by linarith [Nat.div_add_mod (k * c2) 5]
        have h2 : (k : ℤ) • ((r2 : ℤ) • g2) = (((k * c2) / 5 : ℕ) : ℤ) • ((180 : ℤ) • g2) +
            (36 : ℤ) • g2 := by
          have hrc : (r2 : ℤ) = (c2 : ℤ) * (36 : ℤ) := by
            exact_mod_cast (by linarith : r2 = c2 * 36)
          have hkmz : (k : ℤ) * (c2 : ℤ) = (5 : ℤ) * (((k * c2) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (36 : ℤ) = (180 : ℤ) := by decide
          have hsc : (k : ℤ) * (r2 : ℤ) = (((k * c2) / 5 : ℕ) : ℤ) * (180 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r2 : ℤ) = ((k : ℤ) * (c2 : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c2) / 5 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c2) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c2) / 5 : ℕ) : ℤ) * (180 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord2, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 u2 v0 v1 v2 : ℕ, u0 < 2 → u1 < 2 → u2 < 180 → v0 < 2 → v1 < 2 → v2 < 180 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 + (u2 : ℤ) • g2 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 +
      (v2 : ℤ) • g2 → u0 = v0 ∧ u1 = v1 ∧ u2 = v2 := by
    intro u0 u1 u2 v0 v1 v2 hu0 hu1 hu2 hv0 hv1 hv2 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ)).toNat
    have hd0_lt : d0 < 2 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 2); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (2 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (2 : ℤ)).toNat
    have hd1_lt : d1 < 2 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 2); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (2 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (2 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    set d2 := (((u2 : ℤ) - (v2 : ℤ)) % (180 : ℤ)).toNat
    have hd2_lt : d2 < 180 := by
      have := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u2 : ℤ) - (v2 : ℤ)) (by omega : (0 : ℤ) < 180); omega
    have hd2_smul : ((u2 : ℤ) - (v2 : ℤ)) • g2 = (d2 : ℤ) • g2 := by
      have hnn := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have hca : (d2 : ℤ) = ((u2 : ℤ) - (v2 : ℤ)) % (180 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u2 : ℤ) - (v2 : ℤ)) (180 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (180 : ℤ), mul_zsmul, hord2, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 + (d2 : ℤ) • g2 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1 + (u2 : ℤ) • g2) - ((v0 : ℤ) • g0 +
          (v1 : ℤ) • g1 + (v2 : ℤ) • g2) = 0 := sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1 + (u2 : ℤ) • g2) - ((v0 : ℤ) • g0 +
          (v1 : ℤ) • g1 + (v2 : ℤ) • g2) = ((u0 : ℤ) - (v0 : ℤ)) • g0 +
          ((u1 : ℤ) - (v1 : ℤ)) • g1 + ((u2 : ℤ) - (v2 : ℤ)) • g2 := by module
      rw [hlin, hd0_smul, hd1_smul, hd2_smul] at hsub; exact hsub
    rcases hker d0 d1 d2 hd0_lt hd1_lt hd2_lt hd_sum0 with ⟨hdz0, hdz1, hdz2⟩
    refine ⟨?_, ?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (2 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (2 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (2 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have hmod0 : ((u2 : ℤ) - (v2 : ℤ)) % (180 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 23 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 23 a2 b2 w
        match Nat.beq r.1 23 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 23 a2 b2 w).1 23 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 23 a2 b2 w).1 ≠ 23 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 23 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 23)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 23 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 14 12 5 11, 0), (s45Deg2 11 4 13 9, 0),
      (s45Deg2 20 9 20 15, 15), (s45Deg1 18 12, 0), (s45Deg2 17 19 1 3, 0), (s45Deg2 8 0 9 5, 6),
      (s45Deg2 0 14 8 1, 4), (s45Deg2 10 2 16 0, 12), (s45Deg2 9 20 18 9, 16), (s45Deg2 5 12 6 4,
      20), (s45Deg2 1 21 11 17, 7), (s45Deg2 11 4 17 20, 21), (s45Deg1 19 6, 0)]
  have hbaby_chk : chkChain (s45Deg2 14 12 5 11) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 14 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g2 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g2 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 14 12 5 11) g2 hvg2 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 23 (s45Deg2 17 9 9 21) && sieve45DivEq (stepAdd (getBaby
      13) (s45Deg2 14 12 5 11) 0) (s45Deg2 17 9 9 21)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 17 9 9 21) ∧ toJ (s45Deg2 17 9 9 21) = (14 : ℤ) • g2 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 13) (s45Deg2 14 12 5 11) 0 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 23 _ hstepB_chk.1
    rcases hgetBaby 13 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 13) (s45Deg2 14 12 5 11) 0 hvb hvg2 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 17 9 9 21, 0), (s45Deg2 22 17 17 16, 0),
      (s45Deg2 22 17 4 13, 0), (s45Deg2 19 4 12 4, 0), (s45Deg2 4 4 12 6, 6), (s45Deg2 21 11 20 20,
      2), (s45Deg2 2 1 3 21, 7), (s45Deg2 19 15 6 3, 19), (s45Deg2 8 0 2 18, 10),
      (s45Deg2 16 5 14 0, 21), (s45Deg2 8 16 2 2, 3), (s45Deg2 11 4 6 3, 12)]
  have hgiant_chk : chkChain (s45Deg2 17 9 9 21) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 13 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((14 * j : ℕ) : ℤ) • g2 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((14 : ℤ) • g2) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 17 9 9 21) ((14 : ℤ) • g2) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero 0
          hgiant_chk hM.1 h0z k (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 11 0, 0)]
  have hext_chk0 : chkChain (s45Deg1 11 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg1 11 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let extTail1 : List (Sieve45Div × Nat) := [(s45Deg2 16 13 0 0, 0)]
  have hext_chk1 : chkChain (s45Deg2 16 13 0 0) extTail1 s45Zero = true := by decide +kernel
  let getExt1 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail1.getD k (s45Zero, 0)).1
  have hgetExt1 : ∀ i : ℕ, i < 2 → valid (getExt1 i) ∧ toJ (getExt1 i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt1, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 16 13 0 0) g1 hvg1 rfl extTail1 s45Zero 0 hext_chk1 hM.1 h0z k
          (by simp only [extTail1, List.length_cons, List.length_nil]; omega)
      simpa only [getExt1, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 272 (BinaryTree.node 118 (BinaryTree.node 62 (BinaryTree.node 59
      (BinaryTree.node 50 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 117
      (BinaryTree.node 116 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      178 (BinaryTree.node 138 (BinaryTree.node 137 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 263 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      437 (BinaryTree.node 416 (BinaryTree.node 415 (BinaryTree.node 385 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 436 (BinaryTree.node 417 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 499 (BinaryTree.node 496
      (BinaryTree.node 487 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 514
      (BinaryTree.nil) (BinaryTree.nil))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
      BinaryTree.node (272, 0, 0, 176, 0, 0, 0) (BinaryTree.node (118, 0, 0, 118, 0, 0,
      0) (BinaryTree.node (62, 1, 1, 66, 0, 17, 9) (BinaryTree.node (59, 1, 0, 133, 0, 0,
      15) (BinaryTree.node (50, 0, 1, 97, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (117, 0, 1, 136, 0,
      0, 10) (BinaryTree.node (116, 1, 1, 120, 0, 9,
      11) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (178, 1, 0, 112,
      0, 0, 0) (BinaryTree.node (138, 1, 1, 41, 0, 4, 0) (BinaryTree.node (137, 0, 1, 125, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (263, 0, 1, 85, 0,
      0, 17) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (437, 1, 1, 139, 0, 19,
      0) (BinaryTree.node (416, 0, 1, 44, 0, 0, 0) (BinaryTree.node (415, 1, 1, 60, 0, 14,
      0) (BinaryTree.node (385, 1, 0, 68, 0, 0,
      10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (436, 0, 1, 55, 0,
      0, 0) (BinaryTree.node (417, 0, 0, 62, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (499, 1, 1, 114, 0,
      6, 17) (BinaryTree.node (496, 1, 0, 47, 0, 0, 6) (BinaryTree.node (487, 0, 1, 83, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (514, 0, 0, 80, 0,
      0, 0) (BinaryTree.nil) (BinaryTree.nil))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Bool :=
      fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, c2, w0, w1, w2) lw rw =>
          let d2 := stepAdd (getGiant (c2 / 14)) (getBaby (c2 % 14)) w2
          let d12 := stepAdd (getExt1 c1) d2 w1
          let dc := stepAdd (getExt0 c0) d12 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 2 && Nat.blt c2 180 &&
            Nat.testBit
              0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((c0 * 2 + c1) * 180 + c2) &&
            sieve45DivCanonical 23 d2 && sieve45DivCanonical 23 d12 && sieve45DivCanonical 23 dc &&
            Nat.beq (sieve45DivPack 23 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 c2 : ℕ, c0 < 2 ∧ c1 < 2 ∧ c2 <
        180 ∧ Nat.testBit
        0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((c0 * 2 + c1) * 180 + c2) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 +
          (c2 : ℤ) • g2 ∧ sieve45DivPack 23 dc = pk := by
    intro t; induction t with
    | nil => intro _ _ pk hmem; cases hmem
    | node v l r ihl ihr =>
      intro tw hchk pk hmem; cases tw with
      | nil => cases hchk
      | node wv lw rw =>
        rcases wv with ⟨pk', c0, c1, c2, w0, w1, w2⟩
        simp only [chkBST, Bool.and_eq_true] at hchk
        simp only [sieve45BSTMem] at hmem
        cases hbeq : Nat.beq pk v with
        | true =>
          have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
          have hc0_lt : c0 < 2 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 2 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.1.2
          have hc2_lt : c2 < 180 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          rcases hgetGiant (c2 / 14) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c2 % 14) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w2 hvg hvb (hComb.2.1 23 _ hchk.1.1.1.1.1.2) with ⟨hvd2, hjd2⟩
          rcases hgetExt1 c1 hc1_lt with ⟨hve1, hje1⟩
          rcases hstepAdd _ _ w1 hve1 hvd2 (hComb.2.1 23 _ hchk.1.1.1.1.2) with ⟨hvd12, hjd12⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd12 (hComb.2.1 23 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, c2, hc0_lt, hc1_lt, hc2_lt, hchk.1.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((14 * (c2 / 14) : ℕ) : ℤ) + ((c2 % 14 : ℕ) : ℤ) = (c2 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c2 14
          rw [hjd, hje0, hjd12, hje1, hjd2, hjg, hjb, ← add_zsmul, hcast, add_assoc]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 23 1 14 true bst 0 ([(true,
      0x200000000000200000000000b000000010000000000000002000500050005), (false, 7), (false, 0),
      (false, 11), (false, 6), (false, 0), (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x200000000000200000000000b000000010000000000000002000500050005), (false, 7), (false, 0),
      (false, 11), (false, 6), (false, 0), (false, 5), (false, 5)]) = 23 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 23 d) = true := by
    exact hComb.2.2.2.2.2.2.2.2.2 23 1 14 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x200000000000200000000000b000000010000000000000002000500050005), (false, 7),
                    (false, 0), (false, 11), (false, 6), (false, 0), (false, 5), (false,
                    5)]) hyt_0 x y W hy hs (by omega) (by rw [hytlen_0]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 23 d) hmem with ⟨c0, c1, c2, hc0, hc1, hc2,
      hbit, dc, hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 23 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 + (a2 : ℤ) • g2 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 +
      (c2 : ℤ) • g2 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 a2 c0 c1 c2 ha0_lt ha1_lt ha2_lt hc0 hc1 hc2 hj_eq with ⟨heq0, heq1, heq2⟩
  have hcode : ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 +
      m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
      (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = (c0 * 2 + c1) * 180 + c2 := by
    have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg (m 0 + m 1 + m 2 + m 3) (by omega : (2 : ℤ) ≠ 0)
    have hnn2 := Int.emod_nonneg ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
        (136 : ℤ) * m 3) (by omega : (180 : ℤ) ≠ 0)
    have h0 : (m 1 + m 2) % (2 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) = (c1 : ℤ) := by
      rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    have h2 : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ) =
        (c2 : ℤ) := by rw [← heq2]; exact (Int.toNat_of_nonneg hnn2).symm
    rw [h0, h1, h2]; exact_mod_cast (rfl : (((c0 * 2 + c1) * 180 + c2 : ℕ) : ℤ).toNat =
        (c0 * 2 + c1) * 180 + c2)
  rw [hcode]; exact hbit

end SingmastersConjecture
