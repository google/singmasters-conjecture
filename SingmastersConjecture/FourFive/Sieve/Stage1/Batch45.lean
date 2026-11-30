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
# Mordell–Weil Sieve Stage 1 Batch45 (Pillar 6)

Proves `sieve45_stage1_batch_45` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch45`). -/
theorem sieve45_stage1_batch_45 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 820 ≤ x.val) (hhi : x.val < 1230) :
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
      BinaryTree.node 3534101808868 (BinaryTree.node 2100933098519 (BinaryTree.node 935167965296
      (BinaryTree.node 704851910325 (BinaryTree.node 471519779898 (BinaryTree.node 87380633929
      (BinaryTree.node 32728911418 (BinaryTree.node 401 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 324129533665 (BinaryTree.node 121818000555 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 646530293513 (BinaryTree.node
      621156555136 (BinaryTree.node 578105131336 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 667533674980 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 811532594362 (BinaryTree.node 776699534321 (BinaryTree.node 734347112217
      (BinaryTree.node 723948393722 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 810324006716 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      911617473868 (BinaryTree.node 857438754886 (BinaryTree.node 835077207759 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 934300180667 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1440579068170 (BinaryTree.node 1162564002871
      (BinaryTree.node 1107833307098 (BinaryTree.node 995033052667 (BinaryTree.node 940735627952
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1152924438886
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1298506822242 (BinaryTree.node
      1230846357457 (BinaryTree.node 1213650841385 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1391661768759 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 1662300230349 (BinaryTree.node 1581584731618 (BinaryTree.node 1547887655261
      (BinaryTree.node 1461848340619 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1599038945658 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1917847751933 (BinaryTree.node 1713997001394 (BinaryTree.node 1688902752780 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2076428350134 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 2883258435578 (BinaryTree.node 2549019309740
      (BinaryTree.node 2446156850567 (BinaryTree.node 2333038556056 (BinaryTree.node 2315660102055
      (BinaryTree.node 2265922751510 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2397013540740 (BinaryTree.node 2389545412826 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2533051137844 (BinaryTree.node
      2488457632037 (BinaryTree.node 2453530894156 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2535485579160 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 2682488116960 (BinaryTree.node 2643325976659 (BinaryTree.node 2626752922024
      (BinaryTree.node 2559684965527 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2652538035834 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      2799751173474 (BinaryTree.node 2747372862438 (BinaryTree.node 2707269843930 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2803501238824 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 3206618686353 (BinaryTree.node 3014006977776
      (BinaryTree.node 2971361927761 (BinaryTree.node 2934744216950 (BinaryTree.node 2906001891847
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2972327091556
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3195209863259 (BinaryTree.node
      3130768729778 (BinaryTree.node 3064946526034 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3204226321307 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 3293785087661 (BinaryTree.node 3272987543521 (BinaryTree.node 3272604665535
      (BinaryTree.node 3262401714586 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3273567930115 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      3346185509851 (BinaryTree.node 3325478932205 (BinaryTree.node 3324758975875 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3464710667137 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 4919633677754 (BinaryTree.node 4213231643772
      (BinaryTree.node 3891770180473 (BinaryTree.node 3720848347695 (BinaryTree.node 3564530698626
      (BinaryTree.node 3558647403056 (BinaryTree.node 3539796319598 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3645759745396 (BinaryTree.node
      3626911838562 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      3860076769091 (BinaryTree.node 3839370196611 (BinaryTree.node 3811098509816 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3890955038206 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 3981332533617 (BinaryTree.node 3923152356916
      (BinaryTree.node 3912951546699 (BinaryTree.node 3911990737137 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3961118950084 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 4160342452339 (BinaryTree.node 4120609366356
      (BinaryTree.node 4054790597744 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4201833920528 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      4529512440390 (BinaryTree.node 4304481289079 (BinaryTree.node 4258935923283 (BinaryTree.node
      4220653452072 (BinaryTree.node 4214195913657 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4279555009563 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 4428300309304 (BinaryTree.node 4382056685040 (BinaryTree.node 4340777119376
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4438183832064
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4788541227562 (BinaryTree.node
      4650069858908 (BinaryTree.node 4558802056568 (BinaryTree.node 4542231728211 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4697096444147 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 4869898003019 (BinaryTree.node 4852519853090
      (BinaryTree.node 4796010132054 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4912406664191 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      6190526313563 (BinaryTree.node 5674002105480 (BinaryTree.node 5493445934777 (BinaryTree.node
      5280302228149 (BinaryTree.node 5256023791318 (BinaryTree.node 5233942668132 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5285539377055 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 5535158165979 (BinaryTree.node 5523257810169
      (BinaryTree.node 5496656198874 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5586519139044 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      5924919272240 (BinaryTree.node 5793895169813 (BinaryTree.node 5744979462572 (BinaryTree.node
      5723710081915 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      5887048483252 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6078330612355
      (BinaryTree.node 6032633720822 (BinaryTree.node 5954710993429 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6081395420478 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 6451210870215 (BinaryTree.node 6350481291875
      (BinaryTree.node 6273937074090 (BinaryTree.node 6251256651257 (BinaryTree.node 6227501716908
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6328117494392
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6375234143338 (BinaryTree.node
      6374025579346 (BinaryTree.node 6367332125637 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 6408855794229 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 6607451392886 (BinaryTree.node 6564401838716 (BinaryTree.node 6480295510517
      (BinaryTree.node 6461607159160 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6574458168395 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      6975628836158 (BinaryTree.node 6717178536543 (BinaryTree.node 6714036305860 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7063738156903 (BinaryTree.nil)
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (3534101808868, 2, 144, 0,
      112) (BinaryTree.node (2100933098519, 2, 162, 0, 479) (BinaryTree.node (935167965296, 0, 18,
      0, 734) (BinaryTree.node (704851910325, 0, 22, 0, 900) (BinaryTree.node (471519779898, 2, 2,
      0, 0) (BinaryTree.node (87380633929, 2, 92, 0, 1524) (BinaryTree.node (32728911418, 2, 112,
      0, 0) (BinaryTree.node (401, 2, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (324129533665, 2,
      123, 0, 287) (BinaryTree.node (121818000555, 0, 157, 0,
      397) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (646530293513, 3,
      48, 968, 1613) (BinaryTree.node (621156555136, 0, 102, 0,
      920) (BinaryTree.node (578105131336, 0, 131, 0,
      386) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (667533674980, 0,
      73, 0, 282) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (811532594362, 1, 150, 32,
      523) (BinaryTree.node (776699534321, 0, 62, 0, 823) (BinaryTree.node (734347112217, 1, 163,
      746, 715) (BinaryTree.node (723948393722, 0, 65, 0,
      183) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (810324006716, 2,
      149, 0, 449) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (911617473868, 1, 102, 143,
      920) (BinaryTree.node (857438754886, 1, 50, 451, 528) (BinaryTree.node (835077207759, 2, 160,
      0, 912) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (934300180667,
      1, 4, 150, 0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1440579068170, 1, 9,
      1347, 0) (BinaryTree.node (1162564002871, 0, 57, 0, 1479) (BinaryTree.node (1107833307098, 1,
      142, 209, 211) (BinaryTree.node (995033052667, 3, 63, 134,
      122) (BinaryTree.node (940735627952, 2, 11, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1152924438886, 3,
      140, 419, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1298506822242, 3, 67,
      1511, 1557) (BinaryTree.node (1230846357457, 0, 92, 0, 1524) (BinaryTree.node (1213650841385,
      2, 84, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1391661768759, 3,
      136, 1371, 758) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1662300230349, 3, 156,
      1511, 733) (BinaryTree.node (1581584731618, 2, 138, 0, 641) (BinaryTree.node (1547887655261,
      1, 93, 416, 1138) (BinaryTree.node (1461848340619, 1, 53, 1091,
      1157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1599038945658,
      2, 74, 0, 554) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1917847751933, 1, 26,
      704, 639) (BinaryTree.node (1713997001394, 0, 112, 0, 0) (BinaryTree.node (1688902752780, 2,
      52, 0,
      19) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2076428350134, 3,
      57, 1173, 1479) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2883258435578, 1,
      148, 1152, 1595) (BinaryTree.node (2549019309740, 1, 59, 1377,
      974) (BinaryTree.node (2446156850567, 3, 8, 1395, 0) (BinaryTree.node (2333038556056, 0, 120,
      0, 240) (BinaryTree.node (2315660102055, 1, 100, 427, 38) (BinaryTree.node (2265922751510, 1,
      37, 1414,
      512) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2397013540740, 1,
      171, 880, 782) (BinaryTree.node (2389545412826, 1, 155, 1024,
      1348) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2533051137844,
      2, 132, 0, 1095) (BinaryTree.node (2488457632037, 0, 163, 0,
      715) (BinaryTree.node (2453530894156, 1, 23, 1267,
      620) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2535485579160, 0,
      146, 0, 1429) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2682488116960, 1, 61,
      1198, 1606) (BinaryTree.node (2643325976659, 0, 30, 0, 1114) (BinaryTree.node (2626752922024,
      0, 2, 0, 0) (BinaryTree.node (2559684965527, 2, 45, 0,
      1305) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2652538035834,
      0, 33, 0, 1147) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2799751173474, 1, 67,
      973, 1557) (BinaryTree.node (2747372862438, 3, 126, 1313, 0) (BinaryTree.node (2707269843930,
      3, 150, 292,
      523) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2803501238824, 3,
      106, 1346, 1587) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3206618686353, 3,
      11, 704, 0) (BinaryTree.node (3014006977776, 3, 97, 1, 1533) (BinaryTree.node (2971361927761,
      2, 35, 0, 951) (BinaryTree.node (2934744216950, 2, 172, 0,
      799) (BinaryTree.node (2906001891847, 0, 121, 0,
      1417) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2972327091556,
      0, 42, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3195209863259, 1, 110,
      245, 926) (BinaryTree.node (3130768729778, 2, 93, 0, 1138) (BinaryTree.node (3064946526034,
      1, 11, 1529,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3204226321307, 2,
      25, 0, 1211) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3293785087661, 0, 24, 0,
      578) (BinaryTree.node (3272987543521, 2, 142, 0, 211) (BinaryTree.node (3272604665535, 0, 53,
      0, 1157) (BinaryTree.node (3262401714586, 1, 151, 927,
      209) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3273567930115, 1,
      160, 350, 912) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3346185509851, 1, 98,
      1090, 0) (BinaryTree.node (3325478932205, 3, 162, 1475, 479) (BinaryTree.node (3324758975875,
      2, 53, 0,
      1157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3464710667137,
      0, 141, 0, 310) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (4919633677754, 3,
      143, 223, 1085) (BinaryTree.node (4213231643772, 0, 138, 0,
      641) (BinaryTree.node (3891770180473, 0, 156, 0, 733) (BinaryTree.node (3720848347695, 0, 39,
      0, 1338) (BinaryTree.node (3564530698626, 1, 76, 1100, 236) (BinaryTree.node (3558647403056,
      0, 27, 0, 1583) (BinaryTree.node (3539796319598, 0, 159, 0,
      798) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3645759745396, 0,
      21, 0, 1076) (BinaryTree.node (3626911838562, 0, 153, 0,
      1613) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3860076769091,
      1, 18, 162, 734) (BinaryTree.node (3839370196611, 3, 82, 547,
      62) (BinaryTree.node (3811098509816, 0, 144, 0,
      112) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3890955038206, 2,
      95, 0, 1317) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3981332533617, 2, 155, 0,
      1348) (BinaryTree.node (3923152356916, 3, 29, 710, 446) (BinaryTree.node (3912951546699, 0,
      127, 0, 1175) (BinaryTree.node (3911990737137, 3, 20, 1287,
      30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3961118950084, 0,
      67, 0, 1557) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4160342452339, 1, 34, 733,
      411) (BinaryTree.node (4120609366356, 3, 169, 108, 989) (BinaryTree.node (4054790597744, 2,
      87, 0,
      1491) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4201833920528,
      3, 73, 665, 282) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (4529512440390, 1,
      130, 863, 203) (BinaryTree.node (4304481289079, 2, 66, 0,
      569) (BinaryTree.node (4258935923283, 0, 10, 0, 0) (BinaryTree.node (4220653452072, 3, 28,
      268, 0) (BinaryTree.node (4214195913657, 2, 145, 0,
      873) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4279555009563, 0,
      59, 0, 974) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4428300309304, 3, 55, 693,
      836) (BinaryTree.node (4382056685040, 1, 74, 291, 554) (BinaryTree.node (4340777119376, 0, 7,
      0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4438183832064,
      1, 54, 324, 603) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (4788541227562, 3, 9,
      757, 0) (BinaryTree.node (4650069858908, 0, 34, 0, 411) (BinaryTree.node (4558802056568, 0,
      178, 0, 471) (BinaryTree.node (4542231728211, 0, 150, 0,
      523) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4697096444147, 0,
      17, 0, 799) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4869898003019, 3, 80, 1210,
      1521) (BinaryTree.node (4852519853090, 0, 60, 0, 401) (BinaryTree.node (4796010132054, 3, 25,
      613, 1211) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      (4912406664191, 2, 150, 0,
      523) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (6190526313563, 1, 117, 1503,
      978) (BinaryTree.node (5674002105480, 3, 172, 1449, 799) (BinaryTree.node (5493445934777, 2,
      159, 0, 798) (BinaryTree.node (5280302228149, 0, 93, 0,
      1138) (BinaryTree.node (5256023791318, 1, 71, 266, 75) (BinaryTree.node (5233942668132, 1,
      166, 771,
      78) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5285539377055, 1,
      45, 688, 1305) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5535158165979, 3, 31,
      1068, 1337) (BinaryTree.node (5523257810169, 1, 24, 126,
      578) (BinaryTree.node (5496656198874, 2, 128, 0,
      1474) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5586519139044,
      2, 106, 0, 1587) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5924919272240, 3,
      158, 873, 322) (BinaryTree.node (5793895169813, 1, 44, 266,
      613) (BinaryTree.node (5744979462572, 3, 171, 290, 782) (BinaryTree.node (5723710081915, 3,
      127, 546,
      1175) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5887048483252,
      1, 113, 126, 324) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6078330612355, 1, 3,
      719, 0) (BinaryTree.node (6032633720822, 1, 40, 1218, 914) (BinaryTree.node (5954710993429,
      0, 88, 0,
      264) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6081395420478, 3,
      46, 35, 1493) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (6451210870215, 3, 17,
      891, 799) (BinaryTree.node (6350481291875, 2, 20, 0, 30) (BinaryTree.node (6273937074090, 3,
      78, 1494, 1475) (BinaryTree.node (6251256651257, 3, 176, 1487,
      193) (BinaryTree.node (6227501716908, 1, 35, 372,
      951) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6328117494392, 3,
      130, 1186, 203) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6375234143338, 2, 31,
      0, 1337) (BinaryTree.node (6374025579346, 3, 30, 1605, 1114) (BinaryTree.node (6367332125637,
      1, 62, 0,
      823) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6408855794229, 0,
      118, 0, 1419) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6607451392886, 0, 49, 0,
      472) (BinaryTree.node (6564401838716, 0, 78, 0, 1475) (BinaryTree.node (6480295510517, 3,
      144, 662, 112) (BinaryTree.node (6461607159160, 0, 115, 0,
      52) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6574458168395, 0,
      13, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6975628836158, 0, 63, 0,
      122) (BinaryTree.node (6717178536543, 3, 58, 1294, 1428) (BinaryTree.node (6714036305860, 2,
      178, 0,
      471) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7063738156903, 0,
      23, 0, 620) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 1637 3573 655 true bst 820 ([(true,
      0x149000001a7014b000000000000026300000141000000e901330000), (true,
      0x17000001d90000026d01ce012501b60078032e000000000000000000000179), (true,
      0x2bf0000026e0000031000000000000000000000000001d10000000000000000), (true,
      0x2c0015c01b9000000000000000000000000027700000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x149000001a7014b000000000000026300000141000000e901330000), (true,
      0x17000001d90000026d01ce012501b60078032e000000000000000000000179), (true,
      0x2bf0000026e0000031000000000000000000000000001d10000000000000000), (true,
      0x2c0015c01b9000000000000000000000000027700000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1637 3573 655 true bst 884 ([(true,
      0x1ed0222000000000000031a000000000000027b000000000000005000000000), (true,
      0x1f600000262001402cf012c000000cc0000008d0000011a022e02f202430000), (true,
      0x1a90000032200000000000000c4000000000000000000680000), (true,
      0x570000015d01cc02f20000000000000000000002a501da)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x1ed0222000000000000031a000000000000027b000000000000005000000000), (true,
      0x1f600000262001402cf012c000000cc0000008d0000011a022e02f202430000), (true,
      0x1a90000032200000000000000c4000000000000000000680000), (true,
      0x570000015d01cc02f20000000000000000000002a501da)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1637 3573 655 true bst 948 ([(true,
      0xf302ba0000000001fe005d000001f900000000016a00000311), (true,
      0x97000000000000028c000000000063000000370172031a0000000000270325), (true,
      0x1e500000000015d000000000000000000d300000000000002490000), (true,
      0x1e70000000000000027000002ac000000cb002c00dc000000e30000000002ab)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true, 0xf302ba0000000001fe005d000001f900000000016a00000311),
      (true, 0x97000000000000028c000000000063000000370172031a0000000000270325), (true,
      0x1e500000000015d000000000000000000d300000000000002490000), (true,
      0x1e70000000000000027000002ac000000cb002c00dc000000e30000000002ab)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1637 3573 655 true bst 1012 ([(true,
      0x2b30000000002f400b50000023d0000000001100000000000000093000e0000), (true,
      0xf031200000025032b000000fb030500000000000000000227000001690130), (true,
      0x3110277013000000000000002050000000000000000018800b9021b0000), (true,
      0x2d10000022f0131000f009f03220045029c028300000000000000b002ad0000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x2b30000000002f400b50000023d0000000001100000000000000093000e0000), (true,
      0xf031200000025032b000000fb030500000000000000000227000001690130), (true,
      0x3110277013000000000000002050000000000000000018800b9021b0000), (true,
      0x2d10000022f0131000f009f03220045029c028300000000000000b002ad0000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1637 3573 655 true bst 1076 ([(true,
      0x18101cf011b0000026f00000241000000000000000000000000007c00070000), (true,
      0x1bf0000000000c8000000ea000000a101680000024c0000000000a500000000), (true,
      0x26c00000000005b0305000000d000ca000000b7000000000000), (true,
      0x14700000000000a018b0000000000d50327000000000000000002450046)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x18101cf011b0000026f00000241000000000000000000000000007c00070000), (true,
      0x1bf0000000000c8000000ea000000a101680000024c0000000000a500000000), (true,
      0x26c00000000005b0305000000d000ca000000b7000000000000), (true,
      0x14700000000000a018b0000000000d50327000000000000000002450046)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1637 3573 655 true bst 1140 ([(true,
      0x11b02fe012b00000000000000f30000017100b5021500000164000000000000), (true,
      0x31c000002970000032e000000000000020202d900000000000001b3), (true,
      0xce000000000000000002fb00000251000000000000000000000000), (true,
      0x323000000060000000002800225024b000002020097031702b600000000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x11b02fe012b00000000000000f30000017100b5021500000164000000000000), (true,
      0x31c000002970000032e000000000000020202d900000000000001b3), (true,
      0xce000000000000000002fb00000251000000000000000000000000), (true,
      0x323000000060000000002800225024b000002020097031702b600000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1637 3573 655 true bst 1204 ([(true,
      0x240017702f8013700000001000000000000000000cf02f9000001a80000), (false, 31), (false, 715),
      (false, 0), (false, 420), (false, 186), (false, 0), (false, 0), (false, 0), (false, 0),
      (false, 142)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x240017702f8013700000001000000000000000000cf02f9000001a80000), (false, 31), (false, 715),
      (false, 0), (false, 420), (false, 186), (false, 0), (false, 0), (false, 0), (false, 0),
      (false, 142)]) = 26 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (3573 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1637 d) = true := by
    by_cases hxc_0 : x.val < 884
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 820 ([(true,
                    0x149000001a7014b000000000000026300000141000000e901330000), (true,
                    0x17000001d90000026d01ce012501b60078032e000000000000000000000179), (true,
                    0x2bf0000026e0000031000000000000000000000000001d10000000000000000), (true,
                    0x2c0015c01b9000000000000000000000000027700000000)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 948
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 884 ([(true,
                    0x1ed0222000000000000031a000000000000027b000000000000005000000000), (true,
                    0x1f600000262001402cf012c000000cc0000008d0000011a022e02f202430000), (true,
                    0x1a90000032200000000000000c4000000000000000000680000), (true,
                    0x570000015d01cc02f20000000000000000000002a501da)]) hyt_1 x y W hy hs (by omega)
                    (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 1012
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 948 ([(true,
                    0xf302ba0000000001fe005d000001f900000000016a00000311), (true,
                    0x97000000000000028c000000000063000000370172031a0000000000270325), (true,
                    0x1e500000000015d000000000000000000d300000000000002490000), (true,
                    0x1e70000000000000027000002ac000000cb002c00dc000000e30000000002ab)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 1076
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1012 ([(true,
                    0x2b30000000002f400b50000023d0000000001100000000000000093000e0000), (true,
                    0xf031200000025032b000000fb030500000000000000000227000001690130), (true,
                    0x3110277013000000000000002050000000000000000018800b9021b0000), (true,
                    0x2d10000022f0131000f009f03220045029c028300000000000000b002ad0000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1140
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1076 ([(true,
                    0x18101cf011b0000026f00000241000000000000000000000000007c00070000), (true,
                    0x1bf0000000000c8000000ea000000a101680000024c0000000000a500000000), (true,
                    0x26c00000000005b0305000000d000ca000000b7000000000000), (true,
                    0x14700000000000a018b0000000000d50327000000000000000002450046)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 1204
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1140 ([(true,
                    0x11b02fe012b00000000000000f30000017100b5021500000164000000000000), (true,
                    0x31c000002970000032e000000000000020202d900000000000001b3), (true,
                    0xce000000000000000002fb00000251000000000000000000000000), (true,
                    0x323000000060000000002800225024b000002020097031702b600000000)]) hyt_5 x y W hy
                    hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1204 ([(true,
                    0x240017702f8013700000001000000000000000000cf02f9000001a80000), (false, 31),
                    (false, 715), (false, 0), (false, 420), (false, 186), (false, 0), (false, 0),
                    (false, 0), (false, 0), (false, 142)]) hyt_6 x y W hy hs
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
