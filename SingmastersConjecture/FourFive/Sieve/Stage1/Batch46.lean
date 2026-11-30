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
# Mordell–Weil Sieve Stage 1 Batch46 (Pillar 6)

Proves `sieve45_stage1_batch_46` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch46`). -/
theorem sieve45_stage1_batch_46 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 1230 ≤ x.val) (hhi : x.val < 1637) :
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
      BinaryTree.node 3860076769091 (BinaryTree.node 1852650521181 (BinaryTree.node 958057550688
      (BinaryTree.node 542540998722 (BinaryTree.node 306292770684 (BinaryTree.node 7953589469
      (BinaryTree.node 5121537 (BinaryTree.node 401 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 291104648018 (BinaryTree.node 32728911418 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 393405999414 (BinaryTree.node
      392975029059 (BinaryTree.node 351237130962 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 502919355932 (BinaryTree.node 462423029562 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 769321638493 (BinaryTree.node
      708879845050 (BinaryTree.node 643166458594 (BinaryTree.node 632162390014 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 769205824117 (BinaryTree.node
      762313709847 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      866790642141 (BinaryTree.node 810324006716 (BinaryTree.node 776699534321 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 934300180667 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1547887655261 (BinaryTree.node 1279619004171
      (BinaryTree.node 1152924438886 (BinaryTree.node 1089810178900 (BinaryTree.node 1013125674706
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1262947871597
      (BinaryTree.node 1213650841385 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1394227240860 (BinaryTree.node 1380201532957 (BinaryTree.node 1335525200547
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1398696699222
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1692113215207 (BinaryTree.node
      1647025183376 (BinaryTree.node 1599038945658 (BinaryTree.node 1582500912732 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1688902752780 (BinaryTree.node
      1669943591072 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1819786158794 (BinaryTree.node 1793043597717 (BinaryTree.node 1734410159362 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1844085821498 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 2578568183165 (BinaryTree.node 2333038556056
      (BinaryTree.node 2083160765565 (BinaryTree.node 1914157595172 (BinaryTree.node 1900015694139
      (BinaryTree.node 1898923975817 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2069132275548 (BinaryTree.node 1961441915724 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2253616033961 (BinaryTree.node
      2223082824436 (BinaryTree.node 2115384666811 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2315660102055 (BinaryTree.node 2273150411933
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 2458252884411
      (BinaryTree.node 2394796189569 (BinaryTree.node 2361235006579 (BinaryTree.node 2335845563270
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2453154410891
      (BinaryTree.node 2397013540740 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2558763103971 (BinaryTree.node 2535485579160 (BinaryTree.node 2508917225182
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2559684965527
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3111310951802 (BinaryTree.node
      2715272486887 (BinaryTree.node 2652538035834 (BinaryTree.node 2621824033940 (BinaryTree.node
      2607595433554 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      2704733198365 (BinaryTree.node 2656496071360 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2972327091556 (BinaryTree.node 2926557444881
      (BinaryTree.node 2757255315822 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3056878183870 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      3444687113638 (BinaryTree.node 3204226321307 (BinaryTree.node 3195209863259 (BinaryTree.node
      3130768729778 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3325478932205 (BinaryTree.node 3225641892998 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3699270236207 (BinaryTree.node 3558647403056
      (BinaryTree.node 3486287555625 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3740871262132 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      5392514678055 (BinaryTree.node 4533017695742 (BinaryTree.node 4240430901626 (BinaryTree.node
      3990345561401 (BinaryTree.node 3928398307591 (BinaryTree.node 3890955038206 (BinaryTree.node
      3867495986987 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3981332533617 (BinaryTree.node 3959914677612 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4128678593110 (BinaryTree.node 4071693916585
      (BinaryTree.node 4054790597744 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4184650350048 (BinaryTree.node 4160342452339 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 4438149427074 (BinaryTree.node
      4280620349946 (BinaryTree.node 4258997546599 (BinaryTree.node 4258612937664 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4400416713326 (BinaryTree.node
      4385804613352 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      4529059693642 (BinaryTree.node 4505738313221 (BinaryTree.node 4470285362215 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4529512440390 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 4878287403257 (BinaryTree.node 4824323244777
      (BinaryTree.node 4676641324200 (BinaryTree.node 4626794436651 (BinaryTree.node 4563734718404
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4788541227562
      (BinaryTree.node 4732399776613 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4869898003019 (BinaryTree.node 4852519853090 (BinaryTree.node 4849710064480
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4872480728828
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 5224114268604 (BinaryTree.node
      4951177243498 (BinaryTree.node 4931943318239 (BinaryTree.node 4910992715762 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5116426234360 (BinaryTree.node
      5102397542947 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      5341468422012 (BinaryTree.node 5286634350237 (BinaryTree.node 5285539377055 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5365769049892 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 6250387945574 (BinaryTree.node 5905940048543
      (BinaryTree.node 5637670709991 (BinaryTree.node 5515615768516 (BinaryTree.node 5496656198874
      (BinaryTree.node 5493445934777 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5561448669171 (BinaryTree.node 5538532129796 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 5805357678037 (BinaryTree.node
      5791331564048 (BinaryTree.node 5744979462572 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 5904040168383 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 6141140602981 (BinaryTree.node 6038826854612 (BinaryTree.node 6032633720822
      (BinaryTree.node 5922610601867 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6095747299812 (BinaryTree.node 6077722175422 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 6227501716908 (BinaryTree.node
      6190526313563 (BinaryTree.node 6172431335026 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 6235196051129 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 6682638175148 (BinaryTree.node 6480295510517 (BinaryTree.node 6375234143338
      (BinaryTree.node 6374025579346 (BinaryTree.node 6294523611455 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6454616364496 (BinaryTree.node
      6423245329277 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      6574458168395 (BinaryTree.node 6515496783344 (BinaryTree.node 6480702743551 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6643013689070 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 6809214079456 (BinaryTree.node 6769171739178
      (BinaryTree.node 6695259070841 (BinaryTree.node 6688026984145 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6792579613801 (BinaryTree.node
      6792153058076 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      7098176213115 (BinaryTree.node 6892021379426 (BinaryTree.node 6879262331112 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7177600515437 (BinaryTree.nil)
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (3860076769091, 1, 18,
      162, 734) (BinaryTree.node (1852650521181, 2, 73, 0, 282) (BinaryTree.node (958057550688, 3,
      145, 1265, 873) (BinaryTree.node (542540998722, 1, 121, 1034,
      1417) (BinaryTree.node (306292770684, 3, 69, 942, 995) (BinaryTree.node (7953589469, 2, 86,
      0, 664) (BinaryTree.node (5121537, 0, 90, 0, 1108) (BinaryTree.node (401, 2, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (291104648018, 3,
      161, 36, 26) (BinaryTree.node (32728911418, 2, 112, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (393405999414, 0,
      52, 0, 19) (BinaryTree.node (392975029059, 2, 79, 0, 916) (BinaryTree.node (351237130962, 2,
      7, 0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (502919355932,
      0, 6, 0, 0) (BinaryTree.node (462423029562, 2, 62, 0,
      823) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (769321638493,
      3, 72, 763, 1612) (BinaryTree.node (708879845050, 2, 34, 0,
      411) (BinaryTree.node (643166458594, 3, 68, 840, 274) (BinaryTree.node (632162390014, 0, 54,
      0, 603) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (769205824117,
      3, 84, 655, 0) (BinaryTree.node (762313709847, 3, 86, 1500,
      664) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (866790642141, 0,
      164, 0, 909) (BinaryTree.node (810324006716, 2, 149, 0, 449) (BinaryTree.node (776699534321,
      0, 62, 0,
      823) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (934300180667, 1,
      4, 150, 0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1547887655261, 1, 93, 416,
      1138) (BinaryTree.node (1279619004171, 1, 55, 1401, 836) (BinaryTree.node (1152924438886, 3,
      140, 419, 0) (BinaryTree.node (1089810178900, 1, 47, 744,
      1316) (BinaryTree.node (1013125674706, 0, 116, 0,
      205) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1262947871597, 1,
      116, 46, 205) (BinaryTree.node (1213650841385, 2, 84, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1394227240860, 1,
      15, 1475, 566) (BinaryTree.node (1380201532957, 3, 105, 1402,
      689) (BinaryTree.node (1335525200547, 2, 69, 0,
      995) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1398696699222, 3,
      83, 22, 741) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1692113215207, 2, 21, 0,
      1076) (BinaryTree.node (1647025183376, 2, 75, 0, 1414) (BinaryTree.node (1599038945658, 2,
      74, 0, 554) (BinaryTree.node (1582500912732, 2, 16, 0,
      1583) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1688902752780,
      2, 52, 0, 19) (BinaryTree.node (1669943591072, 3, 35, 435,
      951) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1819786158794,
      1, 153, 722, 1613) (BinaryTree.node (1793043597717, 1, 66, 856,
      569) (BinaryTree.node (1734410159362, 1, 49, 1112,
      472) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1844085821498, 0,
      71, 0, 75) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2578568183165, 2, 121, 0,
      1417) (BinaryTree.node (2333038556056, 0, 120, 0, 240) (BinaryTree.node (2083160765565, 0,
      19, 0, 306) (BinaryTree.node (1914157595172, 3, 94, 1532,
      1496) (BinaryTree.node (1900015694139, 3, 135, 949, 1049) (BinaryTree.node (1898923975817, 3,
      91, 416,
      746) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2069132275548, 2,
      17, 0, 799) (BinaryTree.node (1961441915724, 2, 122, 0,
      1064) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2253616033961,
      1, 14, 410, 0) (BinaryTree.node (2223082824436, 0, 75, 0,
      1414) (BinaryTree.node (2115384666811, 2, 113, 0,
      324) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2315660102055, 1,
      100, 427, 38) (BinaryTree.node (2273150411933, 2, 30, 0,
      1114) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (2458252884411,
      3, 65, 531, 183) (BinaryTree.node (2394796189569, 1, 104, 540,
      1016) (BinaryTree.node (2361235006579, 0, 152, 0, 297) (BinaryTree.node (2335845563270, 0,
      176, 0,
      193) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2453154410891, 3,
      117, 498, 978) (BinaryTree.node (2397013540740, 1, 171, 880,
      782) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2558763103971,
      2, 61, 0, 1606) (BinaryTree.node (2535485579160, 0, 146, 0,
      1429) (BinaryTree.node (2508917225182, 2, 175, 0,
      632) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2559684965527, 2,
      45, 0, 1305) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3111310951802, 3, 149,
      1449, 449) (BinaryTree.node (2715272486887, 0, 135, 0, 1049) (BinaryTree.node (2652538035834,
      0, 33, 0, 1147) (BinaryTree.node (2621824033940, 2, 33, 0,
      1147) (BinaryTree.node (2607595433554, 1, 2, 1085,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2704733198365, 2,
      40, 0, 914) (BinaryTree.node (2656496071360, 2, 99, 0,
      903) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2972327091556,
      0, 42, 0, 0) (BinaryTree.node (2926557444881, 1, 126, 1083,
      0) (BinaryTree.node (2757255315822, 1, 125, 944,
      882) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3056878183870, 2,
      157, 0, 397) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3444687113638, 3, 151,
      1534, 209) (BinaryTree.node (3204226321307, 2, 25, 0, 1211) (BinaryTree.node (3195209863259,
      1, 110, 245, 926) (BinaryTree.node (3130768729778, 2, 93, 0,
      1138) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3325478932205,
      3, 162, 1475, 479) (BinaryTree.node (3225641892998, 0, 99, 0,
      903) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3699270236207,
      0, 94, 0, 1496) (BinaryTree.node (3558647403056, 0, 27, 0,
      1583) (BinaryTree.node (3486287555625, 0, 86, 0,
      664) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3740871262132, 1,
      29, 103, 446) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (5392514678055, 3,
      114, 781, 370) (BinaryTree.node (4533017695742, 0, 147, 0,
      1244) (BinaryTree.node (4240430901626, 1, 56, 844, 0) (BinaryTree.node (3990345561401, 3, 70,
      1392, 0) (BinaryTree.node (3928398307591, 3, 90, 1003, 1108) (BinaryTree.node (3890955038206,
      2, 95, 0, 1317) (BinaryTree.node (3867495986987, 3, 16, 956,
      1583) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3981332533617,
      2, 155, 0, 1348) (BinaryTree.node (3959914677612, 0, 81, 0,
      275) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4128678593110,
      2, 23, 0, 620) (BinaryTree.node (4071693916585, 1, 43, 607,
      1469) (BinaryTree.node (4054790597744, 2, 87, 0,
      1491) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4184650350048,
      2, 126, 0, 0) (BinaryTree.node (4160342452339, 1, 34, 733,
      411) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (4438149427074,
      1, 27, 729, 1583) (BinaryTree.node (4280620349946, 1, 51, 152,
      981) (BinaryTree.node (4258997546599, 3, 54, 554, 603) (BinaryTree.node (4258612937664, 1,
      20, 363,
      30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4400416713326, 1,
      84, 564, 0) (BinaryTree.node (4385804613352, 3, 113, 664,
      324) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4529059693642,
      2, 81, 0, 275) (BinaryTree.node (4505738313221, 2, 65, 0,
      183) (BinaryTree.node (4470285362215, 0, 45, 0,
      1305) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4529512440390,
      1, 130, 863, 203) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (4878287403257, 1,
      141, 109, 310) (BinaryTree.node (4824323244777, 0, 28, 0, 0) (BinaryTree.node (4676641324200,
      2, 5, 0, 0) (BinaryTree.node (4626794436651, 2, 119, 0, 470) (BinaryTree.node (4563734718404,
      2, 147, 0,
      1244) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4788541227562,
      3, 9, 757, 0) (BinaryTree.node (4732399776613, 1, 63, 1139,
      122) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4869898003019,
      3, 80, 1210, 1521) (BinaryTree.node (4852519853090, 0, 60, 0,
      401) (BinaryTree.node (4849710064480, 0, 4, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4872480728828, 3,
      168, 1566, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5224114268604, 2, 58, 0,
      1428) (BinaryTree.node (4951177243498, 2, 78, 0, 1475) (BinaryTree.node (4931943318239, 3,
      166, 1227, 78) (BinaryTree.node (4910992715762, 2, 116, 0,
      205) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5116426234360, 2,
      163, 0, 715) (BinaryTree.node (5102397542947, 0, 161, 0,
      26) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5341468422012, 0,
      109, 0, 130) (BinaryTree.node (5286634350237, 1, 89, 1221,
      372) (BinaryTree.node (5285539377055, 1, 45, 688,
      1305) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5365769049892,
      3, 27, 915, 1583) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (6250387945574, 0,
      162, 0, 479) (BinaryTree.node (5905940048543, 3, 125, 236,
      882) (BinaryTree.node (5637670709991, 3, 87, 1221, 1491) (BinaryTree.node (5515615768516, 1,
      145, 1202, 873) (BinaryTree.node (5496656198874, 2, 128, 0,
      1474) (BinaryTree.node (5493445934777, 2, 159, 0,
      798) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5561448669171, 2,
      29, 0, 446) (BinaryTree.node (5538532129796, 2, 105, 0,
      689) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5805357678037,
      1, 75, 235, 1414) (BinaryTree.node (5791331564048, 3, 165, 162,
      92) (BinaryTree.node (5744979462572, 3, 171, 290,
      782) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5904040168383, 3,
      53, 346, 1157) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6141140602981, 0, 26,
      0, 639) (BinaryTree.node (6038826854612, 2, 70, 0, 0) (BinaryTree.node (6032633720822, 1, 40,
      1218, 914) (BinaryTree.node (5922610601867, 3, 64, 1591,
      126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6095747299812, 3,
      133, 893, 157) (BinaryTree.node (6077722175422, 3, 38, 1428,
      1615) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6227501716908,
      1, 35, 372, 951) (BinaryTree.node (6190526313563, 1, 117, 1503,
      978) (BinaryTree.node (6172431335026, 0, 64, 0,
      126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6235196051129, 1,
      16, 403, 1583) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (6682638175148, 0, 174,
      0, 1168) (BinaryTree.node (6480295510517, 3, 144, 662, 112) (BinaryTree.node (6375234143338,
      2, 31, 0, 1337) (BinaryTree.node (6374025579346, 3, 30, 1605,
      1114) (BinaryTree.node (6294523611455, 1, 79, 903,
      916) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6454616364496, 0,
      46, 0, 1493) (BinaryTree.node (6423245329277, 1, 94, 137,
      1496) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (6574458168395,
      0, 13, 0, 0) (BinaryTree.node (6515496783344, 1, 88, 189,
      264) (BinaryTree.node (6480702743551, 0, 158, 0,
      322) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6643013689070, 3,
      59, 603, 974) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6809214079456, 2, 141,
      0, 310) (BinaryTree.node (6769171739178, 3, 7, 170, 0) (BinaryTree.node (6695259070841, 0, 8,
      0, 0) (BinaryTree.node (6688026984145, 0, 9, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6792579613801, 2,
      101, 0, 1502) (BinaryTree.node (6792153058076, 0, 128, 0,
      1474) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (7098176213115,
      2, 88, 0, 264) (BinaryTree.node (6892021379426, 0, 177, 0,
      1004) (BinaryTree.node (6879262331112, 1, 111, 695,
      674) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7177600515437, 2,
      94, 0, 1496) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 1637 3573 655 true bst 1230 ([(true,
      0x2b10000007902920000000000be0157000002f7020501e20000026f00a20210), (true,
      0x115000002b900000000015501e902a700040000005301fa0000020002eb), (true,
      0xc800be002e0000000000000000000000000000004e0237008f000002bd02a7), (true,
      0x3202980208004c0000000000cf0000000002b8027b00000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2b10000007902920000000000be0157000002f7020501e20000026f00a20210), (true,
      0x115000002b900000000015501e902a700040000005301fa0000020002eb), (true,
      0xc800be002e0000000000000000000000000000004e0237008f000002bd02a7), (true,
      0x3202980208004c0000000000cf0000000002b8027b00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1637 3573 655 true bst 1294 ([(true,
      0x24302d60000000000000186019c0233000003170000), (true,
      0x313007d00000000000002260307000000c300000000018101f200000315), (true,
      0x600000008d00000263010f033101b501a200d6000001cf0000), (true,
      0x1000000006800000000024b023f000002fa0292000000de000001b0)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true, 0x24302d60000000000000186019c0233000003170000), (true,
      0x313007d00000000000002260307000000c300000000018101f200000315), (true,
      0x600000008d00000263010f033101b501a200d6000001cf0000), (true,
      0x1000000006800000000024b023f000002fa0292000000de000001b0)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1637 3573 655 true bst 1358 ([(true,
      0x20e0000000000000048000001ab0000012c0062000000000050000000c00000), (true,
      0x2a80327017f0000022d003d00000296012302ad0000000000b30000000002b4), (true,
      0x271000000080000017c00000000000000000000001a00640000006901f00000), (true,
      0x2050000000001220000006302800061000001dc000000000000006802ff)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x20e0000000000000048000001ab0000012c0062000000000050000000c00000), (true,
      0x2a80327017f0000022d003d00000296012302ad0000000000b30000000002b4), (true,
      0x271000000080000017c00000000000000000000001a00640000006901f00000), (true,
      0x2050000000001220000006302800061000001dc000000000000006802ff)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1637 3573 655 true bst 1422 ([(true,
      0xd30000000003180187028600a50000000000000084007500000000008b), (true,
      0x1c6017c001f006b0000023a0000019500000000029000ec02d600890122016d), (true,
      0x930000000001e7015100000000026b021402b8005d0000000902b70000), (true,
      0x9e0000017b000000000000013100000000010c0000027d0000000001db0000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0xd30000000003180187028600a50000000000000084007500000000008b), (true,
      0x1c6017c001f006b0000023a0000019500000000029000ec02d600890122016d), (true,
      0x930000000001e7015100000000026b021402b8005d0000000902b70000), (true,
      0x9e0000017b000000000000013100000000010c0000027d0000000001db0000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1637 3573 655 true bst 1486 ([(true,
      0xc0000000001220261000302fe006f0000000000000000000000000000), (true,
      0xb4000000000000000000c2000000000197029c0000000000000152000001a6), (true,
      0x29d00e60000000001890000000000000000027a012c0245001d00000265), (true,
      0xc101bc0000000000000000014601f0013600cb000001bc0016)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xc0000000001220261000302fe006f0000000000000000000000000000), (true,
      0xb4000000000000000000c2000000000197029c0000000000000152000001a6), (true,
      0x29d00e60000000001890000000000000000027a012c0245001d00000265), (true,
      0xc101bc0000000000000000014601f0013600cb000001bc0016)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1637 3573 655 true bst 1550 ([(true,
      0xe024f00f3000000c6002a00000000001601d3000000c2022c00000000), (true,
      0x3210096012f000000000063006e000000000000013300bd02c3000000000000), (true,
      0x90000003240325000000000000000000000091000002b6000002cc0000008a), (true,
      0x1bf01280000000000000114000001fc031000000000030100000257024c0000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0xe024f00f3000000c6002a00000000001601d3000000c2022c00000000), (true,
      0x3210096012f000000000063006e000000000000013300bd02c3000000000000), (true,
      0x90000003240325000000000000000000000091000002b6000002cc0000008a), (true,
      0x1bf01280000000000000114000001fc031000000000030100000257024c0000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1637 3573 655 true bst 1614 ([(true,
      0xe0000001b700880000000000000000000001e901bc00000086000000000000), (false, 166), (false,
      387), (false, 788), (false, 521), (false, 516), (false, 5), (false, 5)]) = true := by
        decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0xe0000001b700880000000000000000000001e901bc00000086000000000000), (false, 166), (false,
      387), (false, 788), (false, 521), (false, 516), (false, 5), (false, 5)]) = 23 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (3573 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1637 d) = true := by
    by_cases hxc_0 : x.val < 1294
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1230 ([(true,
                    0x2b10000007902920000000000be0157000002f7020501e20000026f00a20210), (true,
                    0x115000002b900000000015501e902a700040000005301fa0000020002eb), (true,
                    0xc800be002e0000000000000000000000000000004e0237008f000002bd02a7), (true,
                    0x3202980208004c0000000000cf0000000002b8027b00000000)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 1358
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1294 ([(true, 0x24302d60000000000000186019c0233000003170000),
                    (true, 0x313007d00000000000002260307000000c300000000018101f200000315), (true,
                    0x600000008d00000263010f033101b501a200d6000001cf0000), (true,
                    0x1000000006800000000024b023f000002fa0292000000de000001b0)]) hyt_1 x y W hy hs
                    (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 1422
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1358 ([(true,
                    0x20e0000000000000048000001ab0000012c0062000000000050000000c00000), (true,
                    0x2a80327017f0000022d003d00000296012302ad0000000000b30000000002b4), (true,
                    0x271000000080000017c00000000000000000000001a00640000006901f00000), (true,
                    0x2050000000001220000006302800061000001dc000000000000006802ff)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 1486
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1422 ([(true,
                    0xd30000000003180187028600a50000000000000084007500000000008b), (true,
                    0x1c6017c001f006b0000023a0000019500000000029000ec02d600890122016d), (true,
                    0x930000000001e7015100000000026b021402b8005d0000000902b70000), (true,
                    0x9e0000017b000000000000013100000000010c0000027d0000000001db0000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1550
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1486 ([(true,
                    0xc0000000001220261000302fe006f0000000000000000000000000000), (true,
                    0xb4000000000000000000c2000000000197029c0000000000000152000001a6), (true,
                    0x29d00e60000000001890000000000000000027a012c0245001d00000265), (true,
                    0xc101bc0000000000000000014601f0013600cb000001bc0016)]) hyt_4 x y W hy hs
                      (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 1614
    · exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1550 ([(true,
                    0xe024f00f3000000c6002a00000000001601d3000000c2022c00000000), (true,
                    0x3210096012f000000000063006e000000000000013300bd02c3000000000000), (true,
                    0x90000003240325000000000000000000000091000002b6000002cc0000008a), (true,
                    0x1bf01280000000000000114000001fc031000000000030100000257024c0000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1637 3573 655 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1614 ([(true,
                    0xe0000001b700880000000000000000000001e901bc00000086000000000000), (false,
                    166), (false, 387), (false, 788), (false, 521), (false, 516), (false, 5),
                    (false, 5)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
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
