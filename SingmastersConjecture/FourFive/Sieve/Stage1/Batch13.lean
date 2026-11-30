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
# Mordell–Weil Sieve Stage 1 Batch13 (Pillar 6)

Proves `sieve45_stage1_batch_13` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch13`). -/
theorem sieve45_stage1_batch_13 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)) * (200 : ℤ) + (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 337 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 337) ≠ 0 := by decide
  have h2 : (2 : ZMod 337) ≠ 0 := by decide
  have : Fact (Nat.Prime 337) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 337) ≠ 0) := ⟨h5⟩
  rcases hgp 337 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 337 := x.val_lt
  rcases hArith 337 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 337 h2 0
  set P1 := sieve45BasisModP 337 h2 1
  set P2 := sieve45BasisModP 337 h2 2
  set P3 := sieve45BasisModP 337 h2 3
  have hkr_0 : sieve45LinComb 337 (71) (213) (284) (355) = s45Zero := by decide +kernel
  have hk0 : (71 : ℤ) • P0 + (213 : ℤ) • P1 + (284 : ℤ) • P2 + (355 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 337 h2 valid toJ hM (71) (213) (284) (355)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 337 (0) (284) (497) (2698) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (284 : ℤ) • P1 + (497 : ℤ) • P2 + (2698 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 337 h2 valid toJ hM (0) (284) (497) (2698)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 337 (0) (0) (710) (284) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (710 : ℤ) • P2 + (284 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 337 h2 valid toJ hM (0) (0) (710) (284)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 337 (0) (0) (0) (2840) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2840 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 337 h2 valid toJ hM (0) (0) (0) (2840)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 337 (0) (71) (213) (710) = s45Deg2 54 182 130 133 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 337 h2 valid toJ hM (0) (71) (213) (710)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 54 182 130 133) := hdg_0.1
  set g0 : J45 (ZMod 337) := toJ (s45Deg2 54 182 130 133)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (71 : ℤ) • P1 + (213 : ℤ) • P2 + (710 : ℤ) • P3 := hdg_0.2
  have hord0 : (8 : ℤ) • g0 = 0 := by
    have hlin : (8 : ℤ) • g0 = (0 : ℤ) • ((71 : ℤ) • P0 + (213 : ℤ) • P1 + (284 : ℤ) • P2 +
        (355 : ℤ) • P3) + (2 : ℤ) • ((0 : ℤ) • P0 + (284 : ℤ) • P1 + (497 : ℤ) • P2 +
        (2698 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (710 : ℤ) • P2 +
        (284 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (2840 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 337 (0) (142) (213) (1349) = s45Deg2 29 33 264 80 := by
    decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 337 h2 valid toJ hM (0) (142) (213) (1349)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 29 33 264 80) := hdg_1.1
  set g1 : J45 (ZMod 337) := toJ (s45Deg2 29 33 264 80)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (142 : ℤ) • P1 + (213 : ℤ) • P2 + (1349 : ℤ) • P3 := hdg_1.2
  have hord1 : (200 : ℤ) • g1 = 0 := by
    have hlin : (200 : ℤ) • g1 = (0 : ℤ) • ((71 : ℤ) • P0 + (213 : ℤ) • P1 + (284 : ℤ) • P2 +
        (355 : ℤ) • P3) + (100 : ℤ) • ((0 : ℤ) • P0 + (284 : ℤ) • P1 + (497 : ℤ) • P2 +
        (2698 : ℤ) • P3) + (-10 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (710 : ℤ) • P2 +
        (284 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (2840 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)).toNat
  have ha0_lt : a0 < 8 := by
    have hnn : 0 ≤ ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ) := Int.emod_nonneg _
        (by omega)
    have hlt : ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ) < (8 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ) := Int.emod_nonneg _
        (by omega)
    have hca : (a0 : ℤ) = ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) (8 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (8 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
      (5 : ℤ) * m 3) % (200 : ℤ)).toNat
  have ha1_lt : a1 < 200 := by
    have hnn : 0 ≤ ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) % (200 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ) <
        (200 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) % (200 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) % (200 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) (200 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (200 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (71 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (71 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) • g0 + ((115 : ℤ) * m 0 +
        (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) • g1) + ((m 0) • ((71 : ℤ) • P0 +
        (213 : ℤ) • P1 + (284 : ℤ) • P2 + (355 : ℤ) • P3) + ((-60 : ℤ) * m 0 + (-79 : ℤ) * m 1 +
        (-99 : ℤ) * m 2 + (-3 : ℤ) * m 3) • ((0 : ℤ) • P0 + (284 : ℤ) • P1 + (497 : ℤ) • P2 +
        (2698 : ℤ) • P3) + ((5 : ℤ) * m 0 + (7 : ℤ) * m 1 + (10 : ℤ) * m 2) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (710 : ℤ) • P2 + (284 : ℤ) • P3) + (-m 1 + -m 2) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2840 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 337 (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) &&
      !(sieve45DivEq (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (100 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 337 (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 337 h2 valid toJ hM 100
        (by decide) (s45Deg2 29 33 264 80) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) &&
      !(sieve45DivEq (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_1_0 : (4 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    have hne := hComb.2.1 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) hnz_q2_1_0_chk.1
    rcases hComb.2.2.1 337 h2 valid toJ hM 4
        (by decide) (s45Deg2 54 182 130 133) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hc_q2_1_1_p0 : sieve45DivCanonical 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) =
      true := by decide +kernel
  have h_q2_1_1_p0 := hComb.2.2.1 337 h2 valid toJ hM 4
      (by decide) (s45Deg2 54 182 130 133) hvg0 (hComb.2.1 337 _ hc_q2_1_1_p0)
  have hv_q2_1_1_p0 : valid (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) := h_q2_1_1_p0.1
  have hj_q2_1_1_p0 : toJ (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133)) = (4 : ℤ) • g0 := by
    rw [h_q2_1_1_p0.2]; exact (natCast_zsmul g0 4).symm
  have hc_q2_1_1_p1 : sieve45DivCanonical 337 (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 337 h2 valid toJ hM 100
      (by decide) (s45Deg2 29 33 264 80) hvg1 (hComb.2.1 337 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80)) = (100 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 100).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 337 (sieve45Add 337 (sieve45Nsmul 337 4 (s45Deg2 54 182
      130 133)) (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 337 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133))
      (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80))) = (4 : ℤ) • g0 + (100 : ℤ) • g1 := by
        rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133))
      (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (4 : ℤ) • g0 + (100 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 337 (sieve45Nsmul 337 4 (s45Deg2 54 182 130 133))
        (sieve45Nsmul 337 100 (s45Deg2 29 33 264 80))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q5_chk : (sieve45DivCanonical 337 (sieve45Nsmul 337 40 (s45Deg2 29 33 264 80)) &&
      !(sieve45DivEq (sieve45Nsmul 337 40 (s45Deg2 29 33 264 80)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (40 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 337 (sieve45Nsmul 337 40 (s45Deg2 29 33 264 80)) hnz_q5_chk.1
    rcases hComb.2.2.1 337 h2 valid toJ hM 40
        (by decide) (s45Deg2 29 33 264 80) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 337 40 (s45Deg2 29 33 264 80)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 337 40 (s45Deg2 29 33 264 80)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 200 → q = 2 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 200 := Nat.le_of_dvd (by omega) hqd
    have hprod : 200 = 2 * 2 * 2 * 5 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 8 → d1 < 200 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 8 / Nat.gcd d0 8
    have ho0_mul : o0 * Nat.gcd d0 8 = 8 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 8)
    have ho0_dvd_s : o0 ∣ 200 := dvd_trans ⟨Nat.gcd d0 8, ho0_mul.symm⟩ (by decide : 8 ∣ 200)
    set o1 := 200 / Nat.gcd d1 200
    have ho1_mul : o1 * Nat.gcd d1 200 = 200 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 200)
    have ho1_dvd_s : o1 ∣ 200 := dvd_trans ⟨Nat.gcd d1 200, ho1_mul.symm⟩ (by decide : 200 ∣ 200)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 200 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
    have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 8 = 8 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 8) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 200 = 200 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 200) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 200 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 8
    have hr0_lt : r0 < 8 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 8 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 8 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 8 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o0 * Nat.gcd d0 8) * (u * k) := by rw [hu]; ring
        _ = 8 * (u * k) := by rw [ho0_mul]⟩
    have hqr0 : 8 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 8
      have h1 : q * (t * d0) = 8 * (q * ((t * d0) / 8)) + q * r0 := by
        calc q * (t * d0) = q * (8 * ((t * d0) / 8) + r0) := by conv_lhs => rw [← hdiv]
          _ = 8 * (q * ((t * d0) / 8)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 8), rfl⟩).mp (h1 ▸ hsdvd0)
    have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
      have hdiv := Nat.div_add_mod (t * d0) 8
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((8 * ((t * d0) / 8) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (8 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 200
    have hr1_lt : r1 < 200 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 200 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 200 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 200 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 200) * (u * k) := by rw [hu]; ring
        _ = 200 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 200 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 200
      have h1 : q * (t * d1) = 200 * (q * ((t * d1) / 200)) + q * r1 := by
        calc q * (t * d1) = q * (200 * ((t * d1) / 200) + r1) := by conv_lhs => rw [← hdiv]
          _ = 200 * (q * ((t * d1) / 200)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 200), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 200
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((200 * ((t * d1) / 200) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (200 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
      rintro ⟨hz0, hz1⟩
      have ho0_t : o0 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d0 8 := Nat.gcd_pos_of_pos_right d0 (by omega)
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 8) o0 := by
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 8) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d0 8 * (t * (d0 / Nat.gcd d0 8)) = t * (Nat.gcd d0 8 *
              (d0 / Nat.gcd d0 8)) := by ring
            _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 8)]
            _ = 8 * k := hk
            _ = (o0 * Nat.gcd d0 8) * k := by rw [ho0_mul]
            _ = Nat.gcd d0 8 * (o0 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho1_t : o1 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d1 200 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 200) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 200) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 200 * (t * (d1 / Nat.gcd d1 200)) = t * (Nat.gcd d1 200 *
              (d1 / Nat.gcd d1 200)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 200)]
            _ = 200 * k := hk
            _ = (o1 * Nat.gcd d1 200) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 200 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl
    · have hdvd_0 : 4 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 4 = 8 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 100 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 100 = 200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 100 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 4 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 4 := by omega
          have hrv_1 : r1 = 100 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 8 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 40 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 40 = 200 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (40 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((200 : ℤ) • g1) +
            (40 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (40 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 40)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (40 : ℤ) = (200 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (200 : ℤ) + (40 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (40 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (40 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (40 : ℤ)) + (40 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (200 : ℤ) + (40 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 8 → u1 < 200 → v0 < 8 → v1 < 200 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (8 : ℤ)).toNat
    have hd0_lt : d0 < 8 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (8 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 8); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (8 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (8 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (8 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (8 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (200 : ℤ)).toNat
    have hd1_lt : d1 < 200 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (200 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 200); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (200 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (200 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (200 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (200 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
          sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
          ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
      rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
    rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
    refine ⟨?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (8 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (8 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (200 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (200 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 337 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 337 a2 b2 w
        match Nat.beq r.1 337 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 337 a2 b2 w).1 337 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 337 a2 b2 w).1 ≠ 337 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 337 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 337)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 337 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 29 33 264 80, 0), (s45Deg2 155 141 167 230,
      0), (s45Deg2 48 21 48 20, 184), (s45Deg2 28 157 117 221, 118), (s45Deg2 23 100 268 181, 140),
      (s45Deg2 127 299 108 192, 331), (s45Deg2 24 268 104 14, 93), (s45Deg2 166 220 162 87, 239),
      (s45Deg2 148 159 309 172, 227), (s45Deg2 314 172 48 159, 125), (s45Deg2 156 100 274 315, 69),
      (s45Deg2 125 216 204 234, 224), (s45Deg2 331 176 286 63, 273), (s45Deg2 95 219 212 262, 79)]
  have hbaby_chk : chkChain (s45Deg2 29 33 264 80) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 15 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 29 33 264 80) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 337 (s45Deg2 151 276 283 116) && sieve45DivEq (stepAdd
      (getBaby 14) (s45Deg2 29 33 264 80) 1) (s45Deg2 151 276 283 116)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 151 276 283 116) ∧ toJ (s45Deg2 151 276 283 116) =
      (15 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 14) (s45Deg2 29 33 264 80) 1 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 337 _ hstepB_chk.1
    rcases hgetBaby 14 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 14) (s45Deg2 29 33 264 80) 1 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 151 276 283 116, 0),
      (s45Deg2 218 315 257 247, 0), (s45Deg2 180 155 103 36, 328), (s45Deg2 117 7 4 140, 300),
      (s45Deg2 313 71 188 13, 183), (s45Deg2 266 246 220 227, 33), (s45Deg2 99 186 312 246, 91),
      (s45Deg2 32 298 328 327, 255), (s45Deg2 231 317 313 257, 321), (s45Deg2 116 187 239 102,
      174), (s45Deg2 326 4 95 262, 113), (s45Deg2 49 192 326 215, 243), (s45Deg2 23 100 69 156,
      256)]
  have hgiant_chk : chkChain (s45Deg2 151 276 283 116) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 14 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((15 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((15 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 151 276 283 116) ((15 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 54 182 130 133, 0), (s45Deg2 146 267 138 327,
      0), (s45Deg2 220 88 298 249, 186), (s45Deg1 212 0, 0), (s45Deg2 220 88 39 88, 0),
      (s45Deg2 146 267 199 10, 203), (s45Deg2 54 182 207 204, 85)]
  have hext_chk0 : chkChain (s45Deg2 54 182 130 133) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 8 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 54 182 130 133) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 6325882052 (BinaryTree.node 2668737042 (BinaryTree.node 1053268256
      (BinaryTree.node 351138816 (BinaryTree.node 106452486 (BinaryTree.node 45194851
      (BinaryTree.node 11042697 (BinaryTree.node 213 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 102196189 (BinaryTree.node 48491815 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 194290954 (BinaryTree.node 192695498
      (BinaryTree.node 157068540 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 194783894 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 710060050
      (BinaryTree.node 550489420 (BinaryTree.node 519342298 (BinaryTree.node 502925390
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 633530051
      (BinaryTree.node 621225279 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 900701237 (BinaryTree.node 774097639 (BinaryTree.node 714978140
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 986254788
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2055652868 (BinaryTree.node 1544310411
      (BinaryTree.node 1266593313 (BinaryTree.node 1091088690 (BinaryTree.node 1078992617
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1531809602
      (BinaryTree.node 1447235740 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1929387283 (BinaryTree.node 1629439077 (BinaryTree.node 1571464403
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2037389734
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2320919073 (BinaryTree.node 2260084668
      (BinaryTree.node 2177186584 (BinaryTree.node 2061647923 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2312293399 (BinaryTree.node 2262914332 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2445004006 (BinaryTree.node 2437602145
      (BinaryTree.node 2426669736 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2499415779 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 4496096089
      (BinaryTree.node 3439822455 (BinaryTree.node 3087752708 (BinaryTree.node 2891994143
      (BinaryTree.node 2891210732 (BinaryTree.node 2755103271 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2942954194 (BinaryTree.node 2898055417 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3285403027 (BinaryTree.node 3263922022
      (BinaryTree.node 3230257299 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3375458739 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4114652543
      (BinaryTree.node 3679375809 (BinaryTree.node 3573386243 (BinaryTree.node 3561948348
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3772063047
      (BinaryTree.node 3748653881 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4233902635 (BinaryTree.node 4224549674 (BinaryTree.node 4145944898
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4395174584
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 5308309480 (BinaryTree.node 5002001402
      (BinaryTree.node 4907187445 (BinaryTree.node 4728219443 (BinaryTree.node 4639793228
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4977521296
      (BinaryTree.node 4937587614 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 5091593957 (BinaryTree.node 5053662158 (BinaryTree.node 5019925300
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5299914389
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 5952584435 (BinaryTree.node 5860931509
      (BinaryTree.node 5680161544 (BinaryTree.node 5312046171 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 5943897008 (BinaryTree.node 5928354381 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 6176608487 (BinaryTree.node 6176598527
      (BinaryTree.node 6135731826 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6277380502 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      9706188817 (BinaryTree.node 8084982548 (BinaryTree.node 7075665533 (BinaryTree.node 6759898871
      (BinaryTree.node 6533272354 (BinaryTree.node 6454927561 (BinaryTree.node 6399135896
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6659199480
      (BinaryTree.node 6610713104 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 6992593154 (BinaryTree.node 6843421068 (BinaryTree.node 6800791890
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7069367625
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 7934580120 (BinaryTree.node 7624538149
      (BinaryTree.node 7458694747 (BinaryTree.node 7100961060 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 7916616214 (BinaryTree.node 7844960793 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 8029426393 (BinaryTree.node 8028645762
      (BinaryTree.node 7998953578 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8042192273 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 8821860455
      (BinaryTree.node 8526502123 (BinaryTree.node 8421821019 (BinaryTree.node 8388977144
      (BinaryTree.node 8296715028 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8480195982 (BinaryTree.node 8440347459 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 8711888002 (BinaryTree.node 8702615647 (BinaryTree.node
      8663657769 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8790689860
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 9363133863 (BinaryTree.node 9187927567
      (BinaryTree.node 9164546305 (BinaryTree.node 8848814793 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 9258133006 (BinaryTree.node 9257203675 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 9496684363 (BinaryTree.node 9382591725
      (BinaryTree.node 9374636906 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 9672620692 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      11323087038 (BinaryTree.node 10509829742 (BinaryTree.node 10181380181 (BinaryTree.node
      9884123096 (BinaryTree.node 9848742416 (BinaryTree.node 9732051129 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 10045376318 (BinaryTree.node 10038365585
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 10472324782
      (BinaryTree.node 10452870282 (BinaryTree.node 10267865970 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 10491594794 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 10880872720 (BinaryTree.node 10759368776 (BinaryTree.node 10624181371
      (BinaryTree.node 10615544557 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 10874829461 (BinaryTree.node 10847682088 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 11306157156 (BinaryTree.node 11007184591 (BinaryTree.node
      10899178804 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11307107843
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 12315198071 (BinaryTree.node
      11950206048 (BinaryTree.node 11489233858 (BinaryTree.node 11475469149 (BinaryTree.node
      11450148004 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11857599269
      (BinaryTree.node 11845391576 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 12221562082 (BinaryTree.node 12162342683 (BinaryTree.node 12035914549
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 12302971939
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 12585472910 (BinaryTree.node 12417285014
      (BinaryTree.node 12385969186 (BinaryTree.node 12323271844 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 12433575978 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 12830041832 (BinaryTree.node 12743887102 (BinaryTree.node 12742302626
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 12891438717
      (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (6325882052, 2, 22, 39,
      134) (BinaryTree.node (2668737042, 3, 37, 309, 56) (BinaryTree.node (1053268256, 3, 68, 185,
      261) (BinaryTree.node (351138816, 2, 24, 268, 73) (BinaryTree.node (106452486, 3, 1, 208,
      0) (BinaryTree.node (45194851, 6, 182, 24, 334) (BinaryTree.node (11042697, 2, 80, 201,
      194) (BinaryTree.node (213, 4, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (102196189, 0, 19,
      0, 222) (BinaryTree.node (48491815, 5, 81, 131,
      49) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (194290954, 0, 51,
      0, 306) (BinaryTree.node (192695498, 7, 10, 179, 0) (BinaryTree.node (157068540, 1, 55, 29,
      213) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (194783894, 5, 52,
      87, 10) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (710060050, 4, 82, 0,
      203) (BinaryTree.node (550489420, 5, 185, 158, 164) (BinaryTree.node (519342298, 4, 114, 0,
      0) (BinaryTree.node (502925390, 7, 180, 189,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (633530051, 5, 192,
      326, 184) (BinaryTree.node (621225279, 1, 56, 297,
      182) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (900701237, 0,
      157, 0, 240) (BinaryTree.node (774097639, 2, 77, 136, 295) (BinaryTree.node (714978140, 4,
      183, 0, 18) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (986254788,
      5, 108, 164, 99) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (2055652868, 7, 6,
      124, 0) (BinaryTree.node (1544310411, 3, 150, 324, 0) (BinaryTree.node (1266593313, 2, 196,
      138, 153) (BinaryTree.node (1091088690, 1, 136, 39, 103) (BinaryTree.node (1078992617, 0,
      126, 0,
      192) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1531809602, 5,
      155, 154, 226) (BinaryTree.node (1447235740, 4, 18, 0,
      318) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1929387283, 7,
      135, 254, 0) (BinaryTree.node (1629439077, 4, 83, 0, 191) (BinaryTree.node (1571464403, 6,
      86, 155,
      241) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2037389734, 5,
      23, 201, 30) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2320919073, 0, 86, 0,
      241) (BinaryTree.node (2260084668, 1, 116, 48, 119) (BinaryTree.node (2177186584, 3, 44, 186,
      113) (BinaryTree.node (2061647923, 6, 191, 279,
      284) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2312293399, 4,
      188, 0, 327) (BinaryTree.node (2262914332, 1, 147, 206,
      336) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2445004006, 1,
      94, 27, 95) (BinaryTree.node (2437602145, 6, 192, 264, 184) (BinaryTree.node (2426669736, 4,
      9, 0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2499415779,
      1, 28, 220, 276) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (4496096089, 6, 49,
      268, 53) (BinaryTree.node (3439822455, 5, 144, 33, 145) (BinaryTree.node (3087752708, 3, 86,
      74, 241) (BinaryTree.node (2891994143, 5, 89, 305, 206) (BinaryTree.node (2891210732, 6, 196,
      133, 153) (BinaryTree.node (2755103271, 4, 56, 0,
      182) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2942954194, 5,
      166, 266, 89) (BinaryTree.node (2898055417, 0, 35, 0,
      12) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3285403027, 4,
      57, 0, 129) (BinaryTree.node (3263922022, 0, 61, 0, 79) (BinaryTree.node (3230257299, 5, 172,
      279, 103) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3375458739,
      7, 66, 37, 26) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (4114652543, 0, 198, 0,
      244) (BinaryTree.node (3679375809, 2, 134, 137, 158) (BinaryTree.node (3573386243, 0, 106, 0,
      163) (BinaryTree.node (3561948348, 2, 5, 172,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3772063047, 2, 159,
      174, 71) (BinaryTree.node (3748653881, 6, 74, 270,
      333) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4233902635, 1,
      85, 304, 244) (BinaryTree.node (4224549674, 5, 1, 50, 0) (BinaryTree.node (4145944898, 5, 37,
      113, 56) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4395174584,
      1, 117, 207, 303) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (5308309480, 7, 141,
      304, 217) (BinaryTree.node (5002001402, 6, 183, 322, 18) (BinaryTree.node (4907187445, 1, 5,
      94, 0) (BinaryTree.node (4728219443, 5, 138, 138, 248) (BinaryTree.node (4639793228, 4, 68,
      0, 261) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4977521296, 6,
      24, 36, 73) (BinaryTree.node (4937587614, 6, 174, 136,
      88) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5091593957, 6,
      193, 72, 11) (BinaryTree.node (5053662158, 6, 148, 48, 211) (BinaryTree.node (5019925300, 3,
      82, 54,
      203) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5299914389, 7,
      105, 298, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5952584435, 0, 179, 0,
      130) (BinaryTree.node (5860931509, 3, 195, 317, 0) (BinaryTree.node (5680161544, 4, 64, 0,
      22) (BinaryTree.node (5312046171, 5, 142, 250,
      179) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5943897008, 6,
      85, 81, 244) (BinaryTree.node (5928354381, 7, 166, 7,
      89) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6176608487, 3,
      11, 118, 0) (BinaryTree.node (6176598527, 1, 189, 187, 302) (BinaryTree.node (6135731826, 4,
      145, 0,
      253) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6277380502, 1,
      29, 44, 257) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (9706188817, 3, 28, 58,
      276) (BinaryTree.node (8084982548, 6, 118, 273, 293) (BinaryTree.node (7075665533, 5, 5, 20,
      0) (BinaryTree.node (6759898871, 5, 189, 219, 302) (BinaryTree.node (6533272354, 3, 129, 178,
      202) (BinaryTree.node (6454927561, 7, 60, 52, 0) (BinaryTree.node (6399135896, 3, 155, 120,
      226) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6659199480, 7,
      171, 293, 167) (BinaryTree.node (6610713104, 6, 178, 298,
      63) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6992593154, 2,
      115, 256, 283) (BinaryTree.node (6843421068, 4, 73, 0, 257) (BinaryTree.node (6800791890, 4,
      55, 0,
      213) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7069367625, 0,
      27, 0, 102) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7934580120, 2, 17, 15,
      173) (BinaryTree.node (7624538149, 3, 58, 87, 31) (BinaryTree.node (7458694747, 3, 160, 272,
      247) (BinaryTree.node (7100961060, 3, 149, 49,
      18) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7916616214, 5,
      118, 283, 293) (BinaryTree.node (7844960793, 2, 7, 265,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (8029426393, 7,
      195, 243, 0) (BinaryTree.node (8028645762, 3, 91, 328, 177) (BinaryTree.node (7998953578, 2,
      26, 201,
      289) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8042192273, 0,
      46, 0, 60) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (8821860455, 0, 2, 0,
      0) (BinaryTree.node (8526502123, 3, 121, 3, 208) (BinaryTree.node (8421821019, 5, 30, 172,
      0) (BinaryTree.node (8388977144, 7, 122, 215, 116) (BinaryTree.node (8296715028, 4, 132, 0,
      230) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8480195982, 0,
      163, 0, 193) (BinaryTree.node (8440347459, 2, 151, 69,
      141) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (8711888002, 3,
      199, 287, 106) (BinaryTree.node (8702615647, 7, 115, 33, 283) (BinaryTree.node (8663657769,
      4, 135, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8790689860, 3, 163,
      224, 193) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (9363133863, 0, 94, 0,
      95) (BinaryTree.node (9187927567, 2, 126, 67, 192) (BinaryTree.node (9164546305, 6, 41, 163,
      49) (BinaryTree.node (8848814793, 1, 30, 265,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9258133006, 5, 137,
      15, 30) (BinaryTree.node (9257203675, 6, 66, 200,
      26) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (9496684363, 3,
      56, 304, 182) (BinaryTree.node (9382591725, 4, 128, 0, 177) (BinaryTree.node (9374636906, 6,
      195, 165,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9672620692, 0, 139,
      0, 242) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (11323087038, 3, 50, 80,
      78) (BinaryTree.node (10509829742, 4, 191, 0, 284) (BinaryTree.node (10181380181, 4, 144, 0,
      145) (BinaryTree.node (9884123096, 2, 197, 4, 219) (BinaryTree.node (9848742416, 5, 114, 263,
      0) (BinaryTree.node (9732051129, 0, 182, 0,
      334) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10045376318, 2,
      4, 204, 0) (BinaryTree.node (10038365585, 0, 165, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (10472324782, 4,
      34, 0, 186) (BinaryTree.node (10452870282, 0, 62, 0, 129) (BinaryTree.node (10267865970, 5,
      163, 28,
      193) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10491594794, 7,
      106, 310, 163) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (10880872720, 1, 194,
      213, 175) (BinaryTree.node (10759368776, 5, 156, 151, 1) (BinaryTree.node (10624181371, 4,
      12, 0, 0) (BinaryTree.node (10615544557, 0, 114, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10874829461, 2, 9,
      58, 0) (BinaryTree.node (10847682088, 5, 22, 128,
      134) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (11306157156, 7,
      159, 30, 71) (BinaryTree.node (11007184591, 1, 65, 83, 10) (BinaryTree.node (10899178804, 3,
      177, 136,
      180) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11307107843, 4,
      117, 0, 303) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (12315198071, 7, 144, 40,
      145) (BinaryTree.node (11950206048, 3, 92, 173, 250) (BinaryTree.node (11489233858, 4, 182,
      0, 334) (BinaryTree.node (11475469149, 2, 65, 46, 10) (BinaryTree.node (11450148004, 6, 71,
      180, 181) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11857599269,
      0, 74, 0, 333) (BinaryTree.node (11845391576, 7, 64, 298,
      22) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (12221562082, 4,
      17, 0, 173) (BinaryTree.node (12162342683, 6, 123, 201, 128) (BinaryTree.node (12035914549,
      0, 43, 0,
      292) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12302971939, 3,
      8, 11, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (12585472910, 6, 176, 69,
      101) (BinaryTree.node (12417285014, 4, 86, 0, 241) (BinaryTree.node (12385969186, 3, 15, 179,
      0) (BinaryTree.node (12323271844, 6, 137, 302,
      30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12433575978, 1,
      20, 148, 82) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12830041832, 5, 199, 129,
      106) (BinaryTree.node (12743887102, 1, 190, 158, 202) (BinaryTree.node (12742302626, 0, 149,
      0, 18) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12891438717, 2,
      18, 313, 318) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 15)) (getBaby (c1 % 15)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 8 && Nat.blt c1 200 && Nat.testBit
            0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (c0 * 200 + c1) &&
            sieve45DivCanonical 337 d1 && sieve45DivCanonical 337 dc && Nat.beq (sieve45DivPack 337
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 8 ∧ c1 <
        200 ∧ Nat.testBit
        0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (c0 * 200 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 337 dc = pk := by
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
          have hc0_lt : c0 < 8 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 200 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 15) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 15) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 337 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 337 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((15 * (c1 / 15) : ℕ) : ℤ) + ((c1 % 15 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 15
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 337 71 135 true bst 0 ([(true,
      0x260074000000000051001b007c0000003e003f009900a70019000500050005), (true,
      0xa800020009000000150000000200000000001f0000000000280023002c0064), (true,
      0x410000000000000000003e00000030001e004400000000000000000000), (true,
      0x93000000780088000800000047000000000000003000000000006f002c0013)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x260074000000000051001b007c0000003e003f009900a70019000500050005), (true,
      0xa800020009000000150000000200000000001f0000000000280023002c0064), (true,
      0x410000000000000000003e00000030001e004400000000000000000000), (true,
      0x93000000780088000800000047000000000000003000000000006f002c0013)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 337 71 135 true bst 64 ([(true,
      0x590046005700a6008600600025001d006e0047005200000000004d0000), (true,
      0x5f004c00590000000e00640000007d000c00000000009e000000440015), (true,
      0x180056000000000000003400000000000000000000002f0088009100000070), (true,
      0xa00082002f00a000740050006e001900640000000000000000000000a7)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x590046005700a6008600600025001d006e0047005200000000004d0000), (true,
      0x5f004c00590000000e00640000007d000c00000000009e000000440015), (true,
      0x180056000000000000003400000000000000000000002f0088009100000070), (true,
      0xa00082002f00a000740050006e001900640000000000000000000000a7)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 337 71 135 true bst 128 ([(true,
      0x4300000078000000000000000000000000000000830000003e0000006e003c), (true,
      0x5d00000000006400a60000006b00a800000000000000000000001800750001), (true,
      0x72000000000000006b00000000007600a40000), (true,
      0x550000005c0088007c000000000000007f00810000008300a7000000380000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x4300000078000000000000000000000000000000830000003e0000006e003c), (true,
      0x5d00000000006400a60000006b00a800000000000000000000001800750001), (true,
      0x72000000000000006b00000000007600a40000), (true,
      0x550000005c0088007c000000000000007f00810000008300a7000000380000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 337 71 135 true bst 192 ([(true,
      0x530000000000000000002400000004000000320000000000070000), (true,
      0xa50000001c00630000000000730000005e0000004d00000000009a00000073), (true,
      0x100000004d004b0057005800000000003100890000005c0000005500000094), (true,
      0x13000000000044000000000000000000710000002d00000000004200a2)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x530000000000000000002400000004000000320000000000070000), (true,
      0xa50000001c00630000000000730000005e0000004d00000000009a00000073), (true,
      0x100000004d004b0057005800000000003100890000005c0000005500000094), (true,
      0x13000000000044000000000000000000710000002d00000000004200a2)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 337 71 135 true bst 256 ([(true,
      0x5c00000008007300360000000000000081000000000000000000a3000c), (true,
      0x750000000000000000000000080030004700000032000000030072002f), (true,
      0x3b0000000c000000000039000000640062000d0000006c0000009e0000), (true,
      0x270000000000a2000a000000600000002400a3000000000000000000000092)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x5c00000008007300360000000000000081000000000000000000a3000c), (true,
      0x750000000000000000000000080030004700000032000000030072002f), (true,
      0x3b0000000c000000000039000000640062000d0000006c0000009e0000), (true,
      0x270000000000a2000a000000600000002400a3000000000000000000000092)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 337 71 135 true bst 320 ([(true,
      0x500000000000000000000000000000000008f003c002b005e000000000000), (false, 5)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x500000000000000000000000000000000008f003c002b005e000000000000), (false, 5)]) = 17 := by
        decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (71 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 337 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x260074000000000051001b007c0000003e003f009900a70019000500050005), (true,
                    0xa800020009000000150000000200000000001f0000000000280023002c0064), (true,
                    0x410000000000000000003e00000030001e004400000000000000000000), (true,
                    0x93000000780088000800000047000000000000003000000000006f002c0013)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x590046005700a6008600600025001d006e0047005200000000004d0000), (true,
                    0x5f004c00590000000e00640000007d000c00000000009e000000440015), (true,
                    0x180056000000000000003400000000000000000000002f0088009100000070), (true,
                    0xa00082002f00a000740050006e001900640000000000000000000000a7)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x4300000078000000000000000000000000000000830000003e0000006e003c), (true,
                    0x5d00000000006400a60000006b00a800000000000000000000001800750001), (true,
                    0x72000000000000006b00000000007600a40000), (true,
                    0x550000005c0088007c000000000000007f00810000008300a7000000380000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x530000000000000000002400000004000000320000000000070000), (true,
                    0xa50000001c00630000000000730000005e0000004d00000000009a00000073), (true,
                    0x100000004d004b0057005800000000003100890000005c0000005500000094), (true,
                    0x13000000000044000000000000000000710000002d00000000004200a2)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x5c00000008007300360000000000000081000000000000000000a3000c), (true,
                    0x750000000000000000000000080030004700000032000000030072002f), (true,
                    0x3b0000000c000000000039000000640062000d0000006c0000009e0000), (true,
                    0x270000000000a2000a000000600000002400a3000000000000000000000092)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 337 71 135 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x500000000000000000000000000000000008f003c002b005e000000000000), (false,
                    5)]) hyt_5 x y W hy hs (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 337 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 337 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : (((((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)) * (200 : ℤ) +
      (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ))).toNat) =
      c0 * 200 + c1 := by
    have hnn0 := Int.emod_nonneg ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3)
        (by omega : (8 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 +
        (5 : ℤ) * m 3) (by omega : (200 : ℤ) ≠ 0)
    have h0 : ((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 200 + c1 : ℕ) : ℤ).toNat = c0 * 200 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
