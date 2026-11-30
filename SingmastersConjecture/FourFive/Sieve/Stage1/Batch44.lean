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
# Mordell–Weil Sieve Stage 1 Batch44 (Pillar 6)

Proves `sieve45_stage1_batch_44` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch44`). -/
theorem sieve45_stage1_batch_44 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1637) [Fact (Nat.Prime 1637)] [Fact ((5 : ZMod 1637) ≠ 0)]
    (h2 : (2 : ZMod 1637) ≠ 0)
    (x y W : ZMod 1637)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1637)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1637)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1637 h2 0 + m 1 • sieve45BasisModP 1637 h2 1 +
      m 2 • sieve45BasisModP 1637 h2 2 + m 3 • sieve45BasisModP 1637 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1637)⁻¹ * y + 5)
    (hlo : 410 ≤ x.val) (hhi : x.val < 820) :
    Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = true :=
  by
  rcases hArith 1637 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1637 h2 0
  set P1 := sieve45BasisModP 1637 h2 1
  set P2 := sieve45BasisModP 1637 h2 2
  set P3 := sieve45BasisModP 1637 h2 3
  have hkr_0 : sieve45LinComb 1637 (7146) (0) (385884) (3573) = s45Zero := by decide +kernel
  have hk0 : (7146 : ℤ) • P0 + (0 : ℤ) • P1 + (385884 : ℤ) • P2 + (3573 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1637 h2 valid toJ hM (7146) (0) (385884) (3573)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1637 (0) (3573) (100044) (0) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (3573 : ℤ) • P1 + (100044 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1637 h2 valid toJ hM (0) (3573) (100044) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1637 (0) (0) (643140) (0) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (643140 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1637 h2 valid toJ hM (0) (0) (643140) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1637 (0) (0) (0) (7146) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (7146 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1637 h2 valid toJ hM (0) (0) (0) (7146)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1637 (3573) (0) (192942) (0) = s45Deg2 1398 933 1431 1406 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1637 h2 valid toJ hM (3573) (0) (192942) (0)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 1398 933 1431 1406) := hdg_0.1
  set g0 : J45 (ZMod 1637) := toJ (s45Deg2 1398 933 1431 1406)
  have hg0_eq : g0 = (3573 : ℤ) • P0 + (0 : ℤ) • P1 + (192942 : ℤ) • P2 + (0 : ℤ) • P3 := hdg_0.2
  have hord0 : (4 : ℤ) • g0 = 0 := by
    have hlin : (4 : ℤ) • g0 = (2 : ℤ) • ((7146 : ℤ) • P0 + (0 : ℤ) • P1 + (385884 : ℤ) • P2 +
        (3573 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (3573 : ℤ) • P1 + (100044 : ℤ) • P2 +
        (0 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (643140 : ℤ) • P2 +
        (0 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (7146 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 1637 (3573) (0) (189369) (0) = s45Deg2 642 1258 815 844 := by
    decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 1637 h2 valid toJ hM (3573) (0) (189369) (0)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 642 1258 815 844) := hdg_1.1
  set g1 : J45 (ZMod 1637) := toJ (s45Deg2 642 1258 815 844)
  have hg1_eq : g1 = (3573 : ℤ) • P0 + (0 : ℤ) • P1 + (189369 : ℤ) • P2 + (0 : ℤ) • P3 := hdg_1.2
  have hord1 : (180 : ℤ) • g1 = 0 := by
    have hlin : (180 : ℤ) • g1 = (90 : ℤ) • ((7146 : ℤ) • P0 + (0 : ℤ) • P1 + (385884 : ℤ) • P2 +
        (3573 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (3573 : ℤ) • P1 + (100044 : ℤ) • P2 +
        (0 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (643140 : ℤ) • P2 +
        (0 : ℤ) • P3) + (-45 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (7146 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)).toNat
  have ha0_lt : a0 < 4 := by
    have hnn : 0 ≤ ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) < (4 : ℤ) := Int.emod_lt_of_pos _
        (by omega)
    omega
  have ha0_smul : ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) (4 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ)).toNat
  have ha1_lt : a1 < 180 := by
    have hnn : 0 ≤ ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) < (180 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) • g1 = (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) (180 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (180 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (3573 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (3573 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) • g0 + ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 +
        (179 : ℤ) * m 2) • g1) + (((-28 : ℤ) * m 0 + (-14 : ℤ) * m 1 + (-90 : ℤ) * m 2 +
        -m 3) • ((7146 : ℤ) • P0 + (0 : ℤ) • P1 + (385884 : ℤ) • P2 + (3573 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (3573 : ℤ) • P1 + (100044 : ℤ) • P2 + (0 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (643140 : ℤ) • P2 + (0 : ℤ) • P3) +
        ((14 : ℤ) * m 0 + (7 : ℤ) * m 1 + (45 : ℤ) * m 2 + m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (0 : ℤ) • P2 + (7146 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 1637 (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844))
      && !(sieve45DivEq (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (90 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 1637 (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 1637 h2 valid toJ hM 90
        (by decide) (s45Deg2 642 1258 815 844) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406))
      && !(sieve45DivEq (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_1_0 : (2 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    have hne := hComb.2.1 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) hnz_q2_1_0_chk.1
    rcases hComb.2.2.1 1637 h2 valid toJ hM 2
        (by decide) (s45Deg2 1398 933 1431 1406) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hc_q2_1_1_p0 : sieve45DivCanonical 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) =
      true := by decide +kernel
  have h_q2_1_1_p0 := hComb.2.2.1 1637 h2 valid toJ hM 2
      (by decide) (s45Deg2 1398 933 1431 1406) hvg0 (hComb.2.1 1637 _ hc_q2_1_1_p0)
  have hv_q2_1_1_p0 : valid (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) := h_q2_1_1_p0.1
  have hj_q2_1_1_p0 : toJ (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406)) = (2 : ℤ) • g0 := by
    rw [h_q2_1_1_p0.2]; exact (natCast_zsmul g0 2).symm
  have hc_q2_1_1_p1 : sieve45DivCanonical 1637 (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 1637 h2 valid toJ hM 90
      (by decide) (s45Deg2 642 1258 815 844) hvg1 (hComb.2.1 1637 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844)) = (90 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 90).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 1637 (sieve45Add 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398
      933 1431 1406)) (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 1637 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406))
      (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844))) = (2 : ℤ) • g0 + (90 : ℤ) • g1 := by
        rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431
      1406)) (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (2 : ℤ) • g0 + (90 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 1637 (sieve45Nsmul 1637 2 (s45Deg2 1398 933 1431 1406))
        (sieve45Nsmul 1637 90 (s45Deg2 642 1258 815 844))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 1637 (sieve45Nsmul 1637 60 (s45Deg2 642 1258 815 844)) &&
      !(sieve45DivEq (sieve45Nsmul 1637 60 (s45Deg2 642 1258 815 844)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (60 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1637 (sieve45Nsmul 1637 60 (s45Deg2 642 1258 815 844)) hnz_q3_chk.1
    rcases hComb.2.2.1 1637 h2 valid toJ hM 60
        (by decide) (s45Deg2 642 1258 815 844) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1637 60 (s45Deg2 642 1258 815 844)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1637 60 (s45Deg2 642 1258 815 844)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 1637 (sieve45Nsmul 1637 36 (s45Deg2 642 1258 815 844)) &&
      !(sieve45DivEq (sieve45Nsmul 1637 36 (s45Deg2 642 1258 815 844)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (36 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 1637 (sieve45Nsmul 1637 36 (s45Deg2 642 1258 815 844)) hnz_q5_chk.1
    rcases hComb.2.2.1 1637 h2 valid toJ hM 36
        (by decide) (s45Deg2 642 1258 815 844) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1637 36 (s45Deg2 642 1258 815 844)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1637 36 (s45Deg2 642 1258 815 844)) s45Zero = true := by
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
  have hker : ∀ d0 d1 : ℕ, d0 < 4 → d1 < 180 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 4 / Nat.gcd d0 4
    have ho0_mul : o0 * Nat.gcd d0 4 = 4 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 4)
    have ho0_dvd_s : o0 ∣ 180 := dvd_trans ⟨Nat.gcd d0 4, ho0_mul.symm⟩ (by decide : 4 ∣ 180)
    set o1 := 180 / Nat.gcd d1 180
    have ho1_mul : o1 * Nat.gcd d1 180 = 180 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 180)
    have ho1_dvd_s : o1 ∣ 180 := dvd_trans ⟨Nat.gcd d1 180, ho1_mul.symm⟩ (by decide : 180 ∣ 180)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 180 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
    have ho0_dvd_L : o0 ∣ L := Nat.dvd_lcm_left o0 o1
    have ho1_dvd_L : o1 ∣ L := Nat.dvd_lcm_right o0 o1
    have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd (by omega)
    have hL_ne1 : L ≠ 1 := by
      intro hL1; apply hne
      refine ⟨?_, ?_⟩
      · have ho1 : o0 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho0_dvd_L)
        have hgeq : Nat.gcd d0 4 = 4 := by rw [ho1, one_mul] at ho0_mul; exact ho0_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d0 4) hd0
      · have ho1 : o1 = 1 := Nat.eq_one_of_dvd_one (hL1 ▸ ho1_dvd_L)
        have hgeq : Nat.gcd d1 180 = 180 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 180) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 180 := dvd_trans hqd hL_dvd
    set t := L / q
    have hqt : q * t = L := Nat.mul_div_cancel' hqd
    set r0 := (t * d0) % 4
    have hr0_lt : r0 < 4 := Nat.mod_lt _ (by omega)
    have hsdvd0 : 4 ∣ q * (t * d0) := by
      rcases ho0_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d0 4 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d0) = L * (Nat.gcd d0 4 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o0 * Nat.gcd d0 4) * (u * k) := by rw [hu]; ring
        _ = 4 * (u * k) := by rw [ho0_mul]⟩
    have hqr0 : 4 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 4
      have h1 : q * (t * d0) = 4 * (q * ((t * d0) / 4)) + q * r0 := by
        calc q * (t * d0) = q * (4 * ((t * d0) / 4) + r0) := by conv_lhs => rw [← hdiv]
          _ = 4 * (q * ((t * d0) / 4)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 4), rfl⟩).mp (h1 ▸ hsdvd0)
    have hr0_smul : (t : ℤ) • ((d0 : ℤ) • g0) = (r0 : ℤ) • g0 := by
      have hdiv := Nat.div_add_mod (t * d0) 4
      have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d0 : ℕ) : ℤ) = ((4 * ((t * d0) / 4) : ℕ) : ℤ) + (r0 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add]
    set r1 := (t * d1) % 180
    have hr1_lt : r1 < 180 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 180 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 180 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 180 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 180) * (u * k) := by rw [hu]; ring
        _ = 180 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 180 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 180
      have h1 : q * (t * d1) = 180 * (q * ((t * d1) / 180)) + q * r1 := by
        calc q * (t * d1) = q * (180 * ((t * d1) / 180) + r1) := by conv_lhs => rw [← hdiv]
          _ = 180 * (q * ((t * d1) / 180)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 180), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 180
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((180 * ((t * d1) / 180) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (180 : ℤ), mul_zsmul, hord1, smul_zero,
          zero_add]
    have hr_sum0 : (r0 : ℤ) • g0 + (r1 : ℤ) • g1 = 0 := by
      have ht0 : (t : ℤ) • ((d0 : ℤ) • g0 + (d1 : ℤ) • g1) = 0 := by rw [h0, smul_zero]
      simp only [smul_add, hr0_smul, hr1_smul] at ht0; exact ht0
    have hr_not_all0 : ¬ (r0 = 0 ∧ r1 = 0) := by
      rintro ⟨hz0, hz1⟩
      have ho0_t : o0 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz0 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d0 4 := Nat.gcd_pos_of_pos_right d0 (by omega)
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 4) o0 := by
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 4) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d0 4 * (t * (d0 / Nat.gcd d0 4)) = t * (Nat.gcd d0 4 *
              (d0 / Nat.gcd d0 4)) := by ring
            _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 4)]
            _ = 4 * k := hk
            _ = (o0 * Nat.gcd d0 4) * k := by rw [ho0_mul]
            _ = Nat.gcd d0 4 * (o0 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have ho1_t : o1 ∣ t := by
        rcases Nat.dvd_of_mod_eq_zero hz1 with ⟨k, hk⟩
        have hpos : 0 < Nat.gcd d1 180 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 180) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 180) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 180 * (t * (d1 / Nat.gcd d1 180)) = t * (Nat.gcd d1 180 *
              (d1 / Nat.gcd d1 180)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 180)]
            _ = 180 * k := hk
            _ = (o1 * Nat.gcd d1 180) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 180 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_0 : 2 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 2 = 4 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 90 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 90 = 180 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 90 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 2 := by omega
          have hrv_1 : r1 = 90 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 4 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 60 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 60 = 180 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (60 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((180 : ℤ) • g1) +
            (60 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (60 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 60)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (60 : ℤ) = (180 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (180 : ℤ) + (60 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (60 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (60 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (60 : ℤ)) + (60 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (180 : ℤ) + (60 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 4 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 36 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 36 = 180 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((180 : ℤ) • g1) +
            (36 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (36 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 36)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (36 : ℤ) = (180 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (180 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (180 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 4 → u1 < 180 → v0 < 4 → v1 < 180 →
      (u0 : ℤ) • g0 + (u1 : ℤ) • g1 = (v0 : ℤ) • g0 + (v1 : ℤ) • g1 → u0 = v0 ∧ u1 = v1 := by
    intro u0 u1 v0 v1 hu0 hu1 hv0 hv1 heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (4 : ℤ)).toNat
    have hd0_lt : d0 < 4 := by
      have := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u0 : ℤ) - (v0 : ℤ)) (by omega : (0 : ℤ) < 4); omega
    have hd0_smul : ((u0 : ℤ) - (v0 : ℤ)) • g0 = (d0 : ℤ) • g0 := by
      have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (4 : ℤ) ≠ 0)
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (4 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (4 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (180 : ℤ)).toNat
    have hd1_lt : d1 < 180 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 180); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (180 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (180 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (180 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hd_sum0 : (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 := by
      have hsub : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) = 0 :=
          sub_eq_zero.mpr heq
      have hlin : ((u0 : ℤ) • g0 + (u1 : ℤ) • g1) - ((v0 : ℤ) • g0 + (v1 : ℤ) • g1) =
          ((u0 : ℤ) - (v0 : ℤ)) • g0 + ((u1 : ℤ) - (v1 : ℤ)) • g1 := by module
      rw [hlin, hd0_smul, hd1_smul] at hsub; exact hsub
    rcases hker d0 d1 hd0_lt hd1_lt hd_sum0 with ⟨hdz0, hdz1⟩
    refine ⟨?_, ?_⟩
    · have hnn := Int.emod_nonneg ((u0 : ℤ) - (v0 : ℤ)) (by omega : (4 : ℤ) ≠ 0)
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (4 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (180 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (180 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 1637 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 1637 a2 b2 w
        match Nat.beq r.1 1637 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 1637 a2 b2 w).1 1637 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 1637 a2 b2 w).1 ≠ 1637 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1637 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1637)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1637 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 642 1258 815 844, 0),
      (s45Deg2 463 288 1289 598, 0), (s45Deg2 68 734 1494 66, 559), (s45Deg2 916 486 863 1105,
      663), (s45Deg2 1412 1377 343 448, 143), (s45Deg2 1484 1067 1053 114, 66),
      (s45Deg2 150 941 838 989, 1465), (s45Deg2 413 569 383 1526, 1180),
      (s45Deg2 1284 941 958 1524, 1164), (s45Deg2 271 299 1401 970, 619),
      (s45Deg2 621 810 331 1279, 81), (s45Deg2 429 916 1089 629, 1013), (s45Deg2 379 816 1140 1498,
      320)]
  have hbaby_chk : chkChain (s45Deg2 642 1258 815 844) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 14 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 642 1258 815 844) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1637 (s45Deg2 1490 158 298 887) && sieve45DivEq (stepAdd
      (getBaby 13) (s45Deg2 642 1258 815 844) 1157) (s45Deg2 1490 158 298 887)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 1490 158 298 887) ∧ toJ (s45Deg2 1490 158 298 887) =
      (14 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 13) (s45Deg2 642 1258 815 844) 1157 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1637 _ hstepB_chk.1
    rcases hgetBaby 13 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 13) (s45Deg2 642 1258 815 844) 1157 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 1490 158 298 887, 0),
      (s45Deg2 1482 1287 1211 1099, 0), (s45Deg2 1192 1435 922 677, 542), (s45Deg2 299 744 642 900,
      1613), (s45Deg2 512 148 305 672, 1312), (s45Deg2 878 1403 1329 208, 399),
      (s45Deg2 510 1036 1263 258, 158), (s45Deg2 846 409 1175 390, 795),
      (s45Deg2 1379 1345 1465 1493, 853), (s45Deg2 628 614 516 461, 408),
      (s45Deg2 208 1477 134 238, 1235), (s45Deg2 429 916 548 1008, 37)]
  have hgiant_chk : chkChain (s45Deg2 1490 158 298 887) giantTail s45Zero = true := by
    decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 13 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((14 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((14 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 1490 158 298 887) ((14 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 1398 933 1431 1406, 0), (s45Deg1 400 0, 0),
      (s45Deg2 1398 933 206 231, 0)]
  have hext_chk0 : chkChain (s45Deg2 1398 933 1431 1406) extTail0 s45Zero = true := by
    decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 4 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 1398 933 1431 1406) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 3321714426569 (BinaryTree.node 1581584731618 (BinaryTree.node 866790642141
      (BinaryTree.node 471519779898 (BinaryTree.node 229164265392 (BinaryTree.node 108037602564
      (BinaryTree.node 32728911418 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 209930289250 (BinaryTree.node 117794317179 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 392975029059 (BinaryTree.node
      388421878929 (BinaryTree.node 306292770684 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 425342450869 (BinaryTree.node 393405999414 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 708879845050 (BinaryTree.node
      646530293513 (BinaryTree.node 541195765294 (BinaryTree.node 497530134011 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 704851910325 (BinaryTree.node
      683172146321 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      773779320429 (BinaryTree.node 773059187421 (BinaryTree.node 718967724384 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 857779346038 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1177182396342 (BinaryTree.node 979779006760
      (BinaryTree.node 958057550688 (BinaryTree.node 950359291773 (BinaryTree.node 940735627952
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 973934720345
      (BinaryTree.node 973932865102 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1107833307098 (BinaryTree.node 1089810178900 (BinaryTree.node 1052849418864
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1162564002871
      (BinaryTree.node 1146731680358 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1457517238050 (BinaryTree.node 1407514126645 (BinaryTree.node 1394227240860
      (BinaryTree.node 1335525200547 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1447273381794 (BinaryTree.node 1435073320649 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1573458318447 (BinaryTree.node
      1547887655261 (BinaryTree.node 1486607286838 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1573971688049 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 2747408131442 (BinaryTree.node 2167865807892 (BinaryTree.node 1819786158794
      (BinaryTree.node 1703032627690 (BinaryTree.node 1650398877901 (BinaryTree.node 1624106953775
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1805222853211
      (BinaryTree.node 1785606350437 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1993456469416 (BinaryTree.node 1916589031429 (BinaryTree.node 1900015694139
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2142517657773
      (BinaryTree.node 2076428350134 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 2445503382838 (BinaryTree.node 2333038556056 (BinaryTree.node 2223082824436
      (BinaryTree.node 2221091170648 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2394796189569 (BinaryTree.node 2361235006579 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2656496071360 (BinaryTree.node
      2488457632037 (BinaryTree.node 2458252884411 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2723839390312 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 3014006977776 (BinaryTree.node 2883258435578 (BinaryTree.node 2808970902010
      (BinaryTree.node 2803501238824 (BinaryTree.node 2757255315822 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2844779996512 (BinaryTree.node
      2831207041444 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      2934744216950 (BinaryTree.node 2906001891847 (BinaryTree.node 2887418540880 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2972327091556 (BinaryTree.node
      2964902979596 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      3195209863259 (BinaryTree.node 3064946526034 (BinaryTree.node 3056878183870 (BinaryTree.node
      3050308124820 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3111310951802 (BinaryTree.node 3073552289103 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3262574031229 (BinaryTree.node 3257159049395
      (BinaryTree.node 3235728493813 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3294599244946 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      5380334833339 (BinaryTree.node 4213231643772 (BinaryTree.node 3981332533617 (BinaryTree.node
      3712132839581 (BinaryTree.node 3473424376599 (BinaryTree.node 3355210745621 (BinaryTree.node
      3324758975875 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3628687433226 (BinaryTree.node 3558647403056 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3830344508397 (BinaryTree.node 3811098509816
      (BinaryTree.node 3740871262132 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3922981663127 (BinaryTree.node 3863842414345 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 4128678593110 (BinaryTree.node
      4054790597744 (BinaryTree.node 4043584013929 (BinaryTree.node 3998749031104 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4112005652907 (BinaryTree.node
      4074248425186 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      4171549275940 (BinaryTree.node 4160342452339 (BinaryTree.node 4135250121236 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4189334871544 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 4824323244777 (BinaryTree.node 4428300309304
      (BinaryTree.node 4302297952300 (BinaryTree.node 4279555009563 (BinaryTree.node 4220653452072
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4382056685040
      (BinaryTree.node 4354350224278 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4636537922588 (BinaryTree.node 4529512440390 (BinaryTree.node 4461717822654
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4790761573855
      (BinaryTree.node 4697096444147 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 5192098421810 (BinaryTree.node 4936982347441 (BinaryTree.node 4919633677754
      (BinaryTree.node 4878287403257 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5017692948632 (BinaryTree.node 4964467167632 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 5285539377055 (BinaryTree.node
      5268969331353 (BinaryTree.node 5221328233790 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 5365769049892 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 6411777476757 (BinaryTree.node 6132705287872 (BinaryTree.node 5791331564048
      (BinaryTree.node 5698946897014 (BinaryTree.node 5674002105480 (BinaryTree.node 5611584999887
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5778040500891
      (BinaryTree.node 5738285650272 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 6032633720822 (BinaryTree.node 5904040168383 (BinaryTree.node 5832965940253
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6095747299812
      (BinaryTree.node 6038826854612 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 6244818488266 (BinaryTree.node 6211621768672 (BinaryTree.node 6205778757952
      (BinaryTree.node 6172431335026 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6235196051129 (BinaryTree.node 6211623623915 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 6318764594027 (BinaryTree.node
      6287407902269 (BinaryTree.node 6265913382612 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 6408855794229 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 6807983018978 (BinaryTree.node 6644358943718 (BinaryTree.node 6502387001505
      (BinaryTree.node 6476675292662 (BinaryTree.node 6416352711811 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6564401838716 (BinaryTree.node
      6524387414553 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      6714036305860 (BinaryTree.node 6688026984145 (BinaryTree.node 6682638175148 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6797132318733 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 6975628836158 (BinaryTree.node 6838956344304
      (BinaryTree.node 6829038110824 (BinaryTree.node 6809214079456 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6959599248015 (BinaryTree.node
      6879262331112 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      7125331019267 (BinaryTree.node 7077516503308 (BinaryTree.node 7067764499603 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7152826908576 (BinaryTree.nil)
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (3321714426569, 1, 72,
      198, 1612) (BinaryTree.node (1581584731618, 2, 138, 0, 641) (BinaryTree.node (866790642141,
      0, 164, 0, 909) (BinaryTree.node (471519779898, 2, 2, 0, 0) (BinaryTree.node (229164265392,
      2, 41, 0, 1631) (BinaryTree.node (108037602564, 3, 128, 924,
      1474) (BinaryTree.node (32728911418, 2, 112, 0, 0) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (209930289250, 0,
      117, 0, 978) (BinaryTree.node (117794317179, 1, 81, 1348,
      275) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (392975029059, 2,
      79, 0, 916) (BinaryTree.node (388421878929, 1, 65, 305, 183) (BinaryTree.node (306292770684,
      3, 69, 942,
      995) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (425342450869, 1,
      6, 1411, 0) (BinaryTree.node (393405999414, 0, 52, 0,
      19) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (708879845050, 2,
      34, 0, 411) (BinaryTree.node (646530293513, 3, 48, 968, 1613) (BinaryTree.node (541195765294,
      0, 132, 0, 1095) (BinaryTree.node (497530134011, 0, 171, 0,
      782) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (704851910325, 0,
      22, 0, 900) (BinaryTree.node (683172146321, 2, 3, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (773779320429, 1,
      46, 491, 1493) (BinaryTree.node (773059187421, 1, 159, 399,
      798) (BinaryTree.node (718967724384, 0, 66, 0,
      569) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (857779346038, 2,
      124, 0, 1447) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1177182396342, 0, 133,
      0, 157) (BinaryTree.node (979779006760, 1, 10, 433, 0) (BinaryTree.node (958057550688, 3,
      145, 1265, 873) (BinaryTree.node (950359291773, 3, 164, 1234,
      909) (BinaryTree.node (940735627952, 2, 11, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (973934720345, 3,
      175, 330, 632) (BinaryTree.node (973932865102, 3, 5, 1531,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1107833307098, 1,
      142, 209, 211) (BinaryTree.node (1089810178900, 1, 47, 744,
      1316) (BinaryTree.node (1052849418864, 2, 137, 0,
      704) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1162564002871, 0,
      57, 0, 1479) (BinaryTree.node (1146731680358, 2, 110, 0,
      926) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1457517238050,
      0, 91, 0, 746) (BinaryTree.node (1407514126645, 1, 140, 1012,
      0) (BinaryTree.node (1394227240860, 1, 15, 1475, 566) (BinaryTree.node (1335525200547, 2, 69,
      0, 995) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1447273381794,
      3, 60, 1101, 401) (BinaryTree.node (1435073320649, 1, 139, 136,
      1221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1573458318447,
      1, 1, 508, 0) (BinaryTree.node (1547887655261, 1, 93, 416,
      1138) (BinaryTree.node (1486607286838, 3, 43, 530,
      1469) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1573971688049,
      0, 169, 0, 989) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2747408131442, 3,
      153, 908, 1613) (BinaryTree.node (2167865807892, 1, 73, 855,
      282) (BinaryTree.node (1819786158794, 1, 153, 722, 1613) (BinaryTree.node (1703032627690, 0,
      43, 0, 1469) (BinaryTree.node (1650398877901, 1, 149, 569,
      449) (BinaryTree.node (1624106953775, 2, 151, 0,
      209) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1805222853211, 3,
      147, 661, 1244) (BinaryTree.node (1785606350437, 1, 64, 1446,
      126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1993456469416,
      1, 28, 784, 0) (BinaryTree.node (1916589031429, 2, 133, 0,
      157) (BinaryTree.node (1900015694139, 3, 135, 949,
      1049) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2142517657773,
      2, 44, 0, 613) (BinaryTree.node (2076428350134, 3, 57, 1173,
      1479) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (2445503382838,
      1, 119, 842, 470) (BinaryTree.node (2333038556056, 0, 120, 0,
      240) (BinaryTree.node (2223082824436, 0, 75, 0, 1414) (BinaryTree.node (2221091170648, 1, 91,
      307, 746) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      (2394796189569, 1, 104, 540, 1016) (BinaryTree.node (2361235006579, 0, 152, 0,
      297) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2656496071360,
      2, 99, 0, 903) (BinaryTree.node (2488457632037, 0, 163, 0,
      715) (BinaryTree.node (2458252884411, 3, 65, 531,
      183) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2723839390312, 1,
      69, 659, 995) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3014006977776, 3, 97,
      1, 1533) (BinaryTree.node (2883258435578, 1, 148, 1152,
      1595) (BinaryTree.node (2808970902010, 1, 128, 905, 1474) (BinaryTree.node (2803501238824, 3,
      106, 1346, 1587) (BinaryTree.node (2757255315822, 1, 125, 944,
      882) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2844779996512, 0,
      173, 0, 478) (BinaryTree.node (2831207041444, 2, 82, 0,
      62) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2934744216950, 2,
      172, 0, 799) (BinaryTree.node (2906001891847, 0, 121, 0,
      1417) (BinaryTree.node (2887418540880, 3, 44, 831,
      613) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2972327091556, 0,
      42, 0, 0) (BinaryTree.node (2964902979596, 1, 152, 1369,
      297) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (3195209863259,
      1, 110, 245, 926) (BinaryTree.node (3064946526034, 1, 11, 1529,
      0) (BinaryTree.node (3056878183870, 2, 157, 0, 397) (BinaryTree.node (3050308124820, 2, 15,
      0, 566) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3111310951802,
      3, 149, 1449, 449) (BinaryTree.node (3073552289103, 3, 33, 324,
      1147) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3262574031229,
      1, 174, 1224, 1168) (BinaryTree.node (3257159049395, 1, 90, 634,
      1108) (BinaryTree.node (3235728493813, 0, 124, 0,
      1447) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3294599244946,
      2, 85, 0, 259) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (5380334833339, 1,
      33, 976, 1147) (BinaryTree.node (4213231643772, 0, 138, 0,
      641) (BinaryTree.node (3981332533617, 2, 155, 0, 1348) (BinaryTree.node (3712132839581, 2,
      46, 0, 1493) (BinaryTree.node (3473424376599, 2, 134, 0, 67) (BinaryTree.node (3355210745621,
      0, 69, 0, 995) (BinaryTree.node (3324758975875, 2, 53, 0,
      1157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3628687433226,
      2, 89, 0, 372) (BinaryTree.node (3558647403056, 0, 27, 0,
      1583) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3830344508397,
      0, 111, 0, 674) (BinaryTree.node (3811098509816, 0, 144, 0,
      112) (BinaryTree.node (3740871262132, 1, 29, 103,
      446) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3922981663127, 3,
      6, 413, 0) (BinaryTree.node (3863842414345, 3, 108, 1439,
      194) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (4128678593110,
      2, 23, 0, 620) (BinaryTree.node (4054790597744, 2, 87, 0,
      1491) (BinaryTree.node (4043584013929, 2, 129, 0, 81) (BinaryTree.node (3998749031104, 0,
      148, 0,
      1595) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4112005652907,
      1, 147, 1313, 1244) (BinaryTree.node (4074248425186, 1, 31, 188,
      1337) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4171549275940,
      1, 83, 1636, 741) (BinaryTree.node (4160342452339, 1, 34, 733,
      411) (BinaryTree.node (4135250121236, 2, 165, 0,
      92) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4189334871544, 2,
      158, 0, 322) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (4824323244777, 0, 28, 0,
      0) (BinaryTree.node (4428300309304, 3, 55, 693, 836) (BinaryTree.node (4302297952300, 3, 32,
      485, 78) (BinaryTree.node (4279555009563, 0, 59, 0, 974) (BinaryTree.node (4220653452072, 3,
      28, 268,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4382056685040, 1,
      74, 291, 554) (BinaryTree.node (4354350224278, 2, 98, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4636537922588, 3,
      121, 260, 1417) (BinaryTree.node (4529512440390, 1, 130, 863,
      203) (BinaryTree.node (4461717822654, 3, 111, 978,
      674) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4790761573855, 3,
      76, 1097, 236) (BinaryTree.node (4697096444147, 0, 17, 0,
      799) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (5192098421810,
      3, 152, 853, 297) (BinaryTree.node (4936982347441, 1, 48, 1072,
      1613) (BinaryTree.node (4919633677754, 3, 143, 223, 1085) (BinaryTree.node (4878287403257, 1,
      141, 109,
      310) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5017692948632, 3,
      107, 782, 670) (BinaryTree.node (4964467167632, 3, 89, 1330,
      372) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5285539377055,
      1, 45, 688, 1305) (BinaryTree.node (5268969331353, 2, 47, 0,
      1316) (BinaryTree.node (5221328233790, 2, 120, 0,
      240) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5365769049892, 3,
      27, 915, 1583) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (6411777476757, 3,
      134, 1146, 67) (BinaryTree.node (6132705287872, 2, 43, 0,
      1469) (BinaryTree.node (5791331564048, 3, 165, 162, 92) (BinaryTree.node (5698946897014, 1,
      137, 1107, 704) (BinaryTree.node (5674002105480, 3, 172, 1449,
      799) (BinaryTree.node (5611584999887, 0, 11, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5778040500891, 3,
      40, 625, 914) (BinaryTree.node (5738285650272, 1, 120, 536,
      240) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6032633720822,
      1, 40, 1218, 914) (BinaryTree.node (5904040168383, 3, 53, 346,
      1157) (BinaryTree.node (5832965940253, 1, 114, 119,
      370) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6095747299812, 3,
      133, 893, 157) (BinaryTree.node (6038826854612, 2, 70, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (6244818488266, 2,
      169, 0, 989) (BinaryTree.node (6211621768672, 1, 175, 106,
      632) (BinaryTree.node (6205778757952, 3, 170, 1204, 1213) (BinaryTree.node (6172431335026, 0,
      64, 0,
      126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6235196051129, 1,
      16, 403, 1583) (BinaryTree.node (6211623623915, 1, 5, 1307,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6318764594027, 0,
      16, 0, 1583) (BinaryTree.node (6287407902269, 1, 80, 1406,
      1521) (BinaryTree.node (6265913382612, 2, 9, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6408855794229, 0,
      118, 0, 1419) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (6807983018978, 2, 154,
      0, 0) (BinaryTree.node (6644358943718, 0, 48, 0, 1613) (BinaryTree.node (6502387001505, 2,
      177, 0, 1004) (BinaryTree.node (6476675292662, 2, 146, 0,
      1429) (BinaryTree.node (6416352711811, 1, 96, 982,
      1525) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6564401838716,
      0, 78, 0, 1475) (BinaryTree.node (6524387414553, 0, 77, 0,
      1188) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6714036305860,
      2, 178, 0, 471) (BinaryTree.node (6688026984145, 0, 9, 0, 0) (BinaryTree.node (6682638175148,
      0, 174, 0,
      1168) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6797132318733,
      3, 115, 1332, 52) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6975628836158, 0,
      63, 0, 122) (BinaryTree.node (6838956344304, 0, 119, 0, 470) (BinaryTree.node (6829038110824,
      0, 143, 0, 1085) (BinaryTree.node (6809214079456, 2, 141, 0,
      310) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6959599248015, 0,
      149, 0, 449) (BinaryTree.node (6879262331112, 1, 111, 695,
      674) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (7125331019267,
      1, 162, 655, 479) (BinaryTree.node (7077516503308, 1, 52, 713,
      19) (BinaryTree.node (7067764499603, 3, 99, 289,
      903) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7152826908576, 2,
      68, 0, 274) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 14)) (getBaby (c1 % 14)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 4 && Nat.blt c1 180 && Nat.testBit
            0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (c0 * 180 + c1) &&
            sieve45DivCanonical 1637 d1 && sieve45DivCanonical 1637 dc && Nat.beq (sieve45DivPack
              1637 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 4 ∧ c1 <
        180 ∧ Nat.testBit
        0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (c0 * 180 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 1637 dc = pk := by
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
          have hc0_lt : c0 < 4 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          have hc1_lt : c1 < 180 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 14) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 14) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 1637 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 1637 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((14 * (c1 / 14) : ℕ) : ℤ) + ((c1 % 14 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 14
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 1637 3573 655 true bst 410 ([(true,
      0x2b00007000000000000003b0000003f009f000000c400000323000002ce0000), (true,
      0x2f70000012f02510080019300ba002e0000017c000001cc0165001002e90000), (true,
      0x3400d5012200f00052021c024600000000000000000000000002e40215), (true,
      0x23e01b5000000000000023d02d70000000000ec00ff00cb025c00000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2b00007000000000000003b0000003f009f000000c400000323000002ce0000), (true,
      0x2f70000012f02510080019300ba002e0000017c000001cc0165001002e90000), (true,
      0x3400d5012200f00052021c024600000000000000000000000002e40215), (true,
      0x23e01b5000000000000023d02d70000000000ec00ff00cb025c00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1637 3573 655 true bst 474 ([(true,
      0x320012b00000064000000e700de01850023008f000001ce0000018c00db), (true,
      0xa4027c0000029c02e3012a024b01820308), (true,
      0x1160000008d0000000001cd027b0000007f000001320000), (true,
      0x19d029800000035000003290000000000000221030a00b3026600000000020a)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x320012b00000064000000e700de01850023008f000001ce0000018c00db), (true,
      0xa4027c0000029c02e3012a024b01820308), (true,
      0x1160000008d0000000001cd027b0000007f000001320000), (true,
      0x19d029800000035000003290000000000000221030a00b3026600000000020a)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1637 3573 655 true bst 538 ([(true,
      0x106021b00de000000000045031c000000360047004400000325), (true,
      0x1f0000022e0000000002bb025f000102a7000000000082020500f4), (true,
      0x25d02900251000001f302610064000000890000), (true,
      0x7d012f03160216000000000000000000000000012700ec000002180000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true, 0x106021b00de000000000045031c000000360047004400000325),
      (true, 0x1f0000022e0000000002bb025f000102a7000000000082020500f4), (true,
      0x25d02900251000001f302610064000000890000), (true,
      0x7d012f03160216000000000000000000000000012700ec000002180000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1637 3573 655 true bst 602 ([(true,
      0x2c301820000000000000000000002ca000000000000025300000000), (true,
      0x13a000000fd014e005d00000000000001c6016e00e80050002300dd025c), (true,
      0x20500000020000002270142029700000000000002a402690000000000370000), (true,
      0x2cd014e0000012d007800000000000000f1000001e400000000000001340000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x2c301820000000000000000000002ca000000000000025300000000), (true,
      0x13a000000fd014e005d00000000000001c6016e00e80050002300dd025c), (true,
      0x20500000020000002270142029700000000000002a402690000000000370000), (true,
      0x2cd014e0000012d007800000000000000f1000001e400000000000001340000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1637 3573 655 true bst 666 ([(true,
      0x11007f00000320022202ee02b1016800fd0000000001860000002c0000), (true,
      0x2f9002000c900000305004700000145025d0000015c00000000021300bc0000), (true,
      0x1500000000900000000025f00000233014d), (true,
      0x17f02bc0263000002ec00000243000c00000000019702460000021f000000c7)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x11007f00000320022202ee02b1016800fd0000000001860000002c0000), (true,
      0x2f9002000c900000305004700000145025d0000015c00000000021300bc0000), (true,
      0x1500000000900000000025f00000233014d), (true,
      0x17f02bc0263000002ec00000243000c00000000019702460000021f000000c7)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1637 3573 655 true bst 730 ([(true,
      0x20d0186021b0000019c0000000000000000014d013102f00000000001eb), (true,
      0x16a01a500c70321027c000001d80000000000000000000000000000), (true,
      0x2cf00a500000140031b00000000015a00460000000000000000000000f00129), (true,
      0x2d9021e00000000000000c5000000000000000000000203000001e7)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x20d0186021b0000019c0000000000000000014d013102f00000000001eb), (true,
      0x16a01a500c70321027c000001d80000000000000000000000000000), (true,
      0x2cf00a500000140031b00000000015a00460000000000000000000000f00129), (true,
      0x2d9021e00000000000000c5000000000000000000000203000001e7)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1637 3573 655 true bst 794 ([(true,
      0x1ec013e000000000000000000000237019f02d40000000000000000023e0000), (false, 0), (false, 300),
      (false, 539), (false, 292), (false, 525), (false, 98), (false, 0), (false, 0), (false, 0),
      (false, 261)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x1ec013e000000000000000000000237019f02d40000000000000000023e0000), (false, 0), (false, 300),
      (false, 539), (false, 292), (false, 525), (false, 98), (false, 0), (false, 0), (false, 0),
      (false, 261)]) = 26 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (3573 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1637 d) = true := by
    by_cases hxc_0 : x.val < 474
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 410 ([(true,
                    0x2b00007000000000000003b0000003f009f000000c400000323000002ce0000), (true,
                    0x2f70000012f02510080019300ba002e0000017c000001cc0165001002e90000), (true,
                    0x3400d5012200f00052021c024600000000000000000000000002e40215), (true,
                    0x23e01b5000000000000023d02d70000000000ec00ff00cb025c00000000)]) hyt_0 x y W hy
                    hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 538
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 474 ([(true,
                    0x320012b00000064000000e700de01850023008f000001ce0000018c00db), (true,
                    0xa4027c0000029c02e3012a024b01820308), (true,
                    0x1160000008d0000000001cd027b0000007f000001320000), (true,
                    0x19d029800000035000003290000000000000221030a00b3026600000000020a)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 602
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 538 ([(true,
                    0x106021b00de000000000045031c000000360047004400000325), (true,
                    0x1f0000022e0000000002bb025f000102a7000000000082020500f4), (true,
                    0x25d02900251000001f302610064000000890000), (true,
                    0x7d012f03160216000000000000000000000000012700ec000002180000)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 666
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 602 ([(true,
                    0x2c301820000000000000000000002ca000000000000025300000000), (true,
                    0x13a000000fd014e005d00000000000001c6016e00e80050002300dd025c), (true,
                    0x20500000020000002270142029700000000000002a402690000000000370000), (true,
                    0x2cd014e0000012d007800000000000000f1000001e400000000000001340000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 730
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 666 ([(true,
                    0x11007f00000320022202ee02b1016800fd0000000001860000002c0000), (true,
                    0x2f9002000c900000305004700000145025d0000015c00000000021300bc0000), (true,
                    0x1500000000900000000025f00000233014d), (true,
                    0x17f02bc0263000002ec00000243000c00000000019702460000021f000000c7)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 794
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 730 ([(true,
                    0x20d0186021b0000019c0000000000000000014d013102f00000000001eb), (true,
                    0x16a01a500c70321027c000001d80000000000000000000000000000), (true,
                    0x2cf00a500000140031b00000000015a00460000000000000000000000f00129), (true,
                    0x2d9021e00000000000000c5000000000000000000000203000001e7)]) hyt_5 x y W hy hs
                    (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 794 ([(true,
                    0x1ec013e000000000000000000000237019f02d40000000000000000023e0000), (false, 0),
                    (false, 300), (false, 539), (false, 292), (false, 525), (false, 98), (false,
                    0), (false, 0), (false, 0), (false, 261)]) hyt_6 x y W hy hs
                      (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1637 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1637 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 +
      (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = c0 * 180 + c1 := by
    have hnn0 := Int.emod_nonneg ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) (by omega : (4 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2)
        (by omega : (180 : ℤ) ≠ 0)
    have h0 : ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) = (c1 : ℤ) := by
      rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 180 + c1 : ℕ) : ℤ).toNat = c0 * 180 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
