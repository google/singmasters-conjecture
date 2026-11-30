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
# Mordell–Weil Sieve Stage 1 P2_263C01_1 (Pillar 6)

Proves `sieve45_stage1_p2_263_c01_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_263C01_1`). -/
theorem sieve45_stage1_p2_263_c01_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 263) [Fact (Nat.Prime 263)] [Fact ((5 : ZMod 263) ≠ 0)]
    (h2 : (2 : ZMod 263) ≠ 0)
    (x y W : ZMod 263)
    (hy : y ^ 2 = (curvePoly45 (ZMod 263)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 263)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 263 h2 0 + m 1 • sieve45BasisModP 263 h2 1 +
      m 2 • sieve45BasisModP 263 h2 2 + m 3 • sieve45BasisModP 263 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 263)⁻¹ * y + 5)
    (hlo : 132 ≤ x.val) (hhi : x.val < 263)
    (hfix0 : (m 1) % (2 : ℤ) = (0 : ℤ))
    (hfix1 : (m 0 + m 3) % (2 : ℤ) = (1 : ℤ)) :
    Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) + (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ)))).toNat) = true :=
  by
  rcases hArith 263 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 263 h2 0
  set P1 := sieve45BasisModP 263 h2 1
  set P2 := sieve45BasisModP 263 h2 2
  set P3 := sieve45BasisModP 263 h2 3
  have hkr_0 : sieve45LinComb 263 (27) (0) (81) (837) = s45Zero := by decide +kernel
  have hk0 : (27 : ℤ) • P0 + (0 : ℤ) • P1 + (81 : ℤ) • P2 + (837 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 263 h2 valid toJ hM (27) (0) (81) (837)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 263 (0) (54) (54) (3240) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (54 : ℤ) • P1 + (54 : ℤ) • P2 + (3240 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (54) (54) (3240)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 263 (0) (0) (108) (2214) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (108 : ℤ) • P2 + (2214 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (0) (108) (2214)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 263 (0) (0) (0) (4860) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4860 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (0) (0) (4860)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 263 (0) (27) (27) (1620) = s45Deg2 131 45 0 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (27) (27) (1620)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 131 45 0 0) := hdg_0.1
  set g0 : J45 (ZMod 263) := toJ (s45Deg2 131 45 0 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (27 : ℤ) • P1 + (27 : ℤ) • P2 + (1620 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((27 : ℤ) • P0 + (0 : ℤ) • P1 + (81 : ℤ) • P2 +
        (837 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (54 : ℤ) • P1 + (54 : ℤ) • P2 +
        (3240 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (108 : ℤ) • P2 +
        (2214 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4860 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 263 (0) (0) (54) (1107) = s45Deg1 25 0 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (0) (54) (1107)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg1 25 0) := hdg_1.1
  set g1 : J45 (ZMod 263) := toJ (s45Deg1 25 0)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (54 : ℤ) • P2 + (1107 : ℤ) • P3 := hdg_1.2
  have hord1 : (2 : ℤ) • g1 = 0 := by
    have hlin : (2 : ℤ) • g1 = (0 : ℤ) • ((27 : ℤ) • P0 + (0 : ℤ) • P1 + (81 : ℤ) • P2 +
        (837 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (54 : ℤ) • P1 + (54 : ℤ) • P2 +
        (3240 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (108 : ℤ) • P2 +
        (2214 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4860 : ℤ) • P3) := by rw [hg1_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_2 : sieve45LinComb 263 (0) (0) (27) (540) = s45Deg2 30 21 18 213 := by decide +kernel
  have hdg_2 := hComb.2.2.2.2.1 263 h2 valid toJ hM (0) (0) (27) (540)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_2]; decide)
  rw [hdge_2] at hdg_2
  have hvg2 : valid (s45Deg2 30 21 18 213) := hdg_2.1
  set g2 : J45 (ZMod 263) := toJ (s45Deg2 30 21 18 213)
  have hg2_eq : g2 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (27 : ℤ) • P2 + (540 : ℤ) • P3 := hdg_2.2
  have hord2 : (360 : ℤ) • g2 = 0 := by
    have hlin : (360 : ℤ) • g2 = (0 : ℤ) • ((27 : ℤ) • P0 + (0 : ℤ) • P1 + (81 : ℤ) • P2 +
        (837 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (54 : ℤ) • P1 + (54 : ℤ) • P2 +
        (3240 : ℤ) • P3) + (90 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (108 : ℤ) • P2 +
        (2214 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4860 : ℤ) • P3) := by rw [hg2_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := ((m 1) % (2 : ℤ)).toNat
  have ha0_lt : a0 < 2 := by
    have hnn : 0 ≤ (m 1) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 1) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : (m 1) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ (m 1) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = (m 1) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 1) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  set a1 : ℕ := ((m 0 + m 3) % (2 : ℤ)).toNat
  have ha1_lt : a1 < 2 := by
    have hnn : 0 ≤ (m 0 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : (m 0 + m 3) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : (m 0 + m 3) • g1 = (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ (m 0 + m 3) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = (m 0 + m 3) % (2 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod (m 0 + m 3) (2 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  set a2 : ℕ := (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
      (358 : ℤ) * m 3) % (360 : ℤ)).toNat
  have ha2_lt : a2 < 360 := by
    have hnn : 0 ≤ ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) % (360 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ) <
        (360 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha2_smul : ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) • g2 =
      (a2 : ℤ) • g2 := by
    have hnn : 0 ≤ ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) % (360 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a2 : ℤ) = ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) % (360 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) (360 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (360 : ℤ), mul_zsmul, hord2, smul_zero, zero_add, hca]
  have hphi_m : (27 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 + (a2 : ℤ) • g2 := by
    have h1 : (27 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1) • g0 + (m 0 + m 3) • g1 + ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
        (358 : ℤ) * m 3) • g2) + ((m 0) • ((27 : ℤ) • P0 + (0 : ℤ) • P1 + (81 : ℤ) • P2 +
        (837 : ℤ) • P3) + ((0 : ℤ)) • ((0 : ℤ) • P0 + (54 : ℤ) • P1 + (54 : ℤ) • P2 +
        (3240 : ℤ) • P3) + ((-76 : ℤ) * m 0 + (-20 : ℤ) * m 1 + (-10 : ℤ) * m 2 +
        (-90 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (108 : ℤ) • P2 + (2214 : ℤ) • P3) +
        (m 0 + m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4860 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, hg2_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul, ha2_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_0_1_chk : (sieve45DivCanonical 263 (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) &&
      !(sieve45DivEq (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_0_1 : (180 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_0_1_chk
    have hne := hComb.2.1 263 (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) hnz_q2_0_0_1_chk.1
    rcases hComb.2.2.1 263 h2 valid toJ hM 180
        (by decide) (s45Deg2 30 21 18 213) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_0_1_chk; cases hnz_q2_0_0_1_chk.2
  have hnz_q2_0_1_0_chk : (sieve45DivCanonical 263 (s45Deg1 25 0) && !(sieve45DivEq (s45Deg1 25 0)
      s45Zero)) = true := by decide +kernel
  have hnz_q2_0_1_0 : (1 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg1 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g1).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg1 25 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_0_chk; cases hnz_q2_0_1_0_chk.2
  have hv_q2_0_1_1_p0 : valid (s45Deg1 25 0) := hvg1
  have hj_q2_0_1_1_p0 : toJ (s45Deg1 25 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_0_1_1_p1 : sieve45DivCanonical 263 (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) =
      true := by decide +kernel
  have h_q2_0_1_1_p1 := hComb.2.2.1 263 h2 valid toJ hM 180
      (by decide) (s45Deg2 30 21 18 213) hvg2 (hComb.2.1 263 _ hc_q2_0_1_1_p1)
  have hv_q2_0_1_1_p1 : valid (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) := h_q2_0_1_1_p1.1
  have hj_q2_0_1_1_p1 : toJ (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) = (180 : ℤ) • g2 := by
    rw [h_q2_0_1_1_p1.2]; exact (natCast_zsmul g2 180).symm
  have hc_q2_0_1_1_c1 : sieve45DivCanonical 263 (sieve45Add 263 (s45Deg1 25 0) (sieve45Nsmul 263 180
      (s45Deg2 30 21 18 213))) = true := by decide +kernel
  have h_q2_0_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_0_1_1_p0 hv_q2_0_1_1_p1 (hComb.2.1 263 _ hc_q2_0_1_1_c1)
  have hj_q2_0_1_1_c1 : toJ (sieve45Add 263 (s45Deg1 25 0) (sieve45Nsmul 263 180 (s45Deg2 30 21 18
      213))) = (1 : ℤ) • g1 + (180 : ℤ) • g2 := by
        rw [h_q2_0_1_1_c1.2, hj_q2_0_1_1_p0, hj_q2_0_1_1_p1]
  have hnz_q2_0_1_1_eq : sieve45DivEq (sieve45Add 263 (s45Deg1 25 0) (sieve45Nsmul 263 180 (s45Deg2
      30 21 18 213))) s45Zero = false := by decide +kernel
  have hnz_q2_0_1_1 : (1 : ℤ) • g1 + (180 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_0_1_1_c1.1 hM.1
      (by rw [hj_q2_0_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 263 (s45Deg1 25 0) (sieve45Nsmul 263 180 (s45Deg2 30 21 18
        213))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_1_eq; cases hnz_q2_0_1_1_eq
  have hnz_q2_1_0_0_chk : (sieve45DivCanonical 263 (s45Deg2 131 45 0 0) && !(sieve45DivEq (s45Deg2
      131 45 0 0) s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 131 45 0 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_0_chk; cases hnz_q2_1_0_0_chk.2
  have hv_q2_1_0_1_p0 : valid (s45Deg2 131 45 0 0) := hvg0
  have hj_q2_1_0_1_p0 : toJ (s45Deg2 131 45 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_0_1_p1 : sieve45DivCanonical 263 (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) =
      true := by decide +kernel
  have h_q2_1_0_1_p1 := hComb.2.2.1 263 h2 valid toJ hM 180
      (by decide) (s45Deg2 30 21 18 213) hvg2 (hComb.2.1 263 _ hc_q2_1_0_1_p1)
  have hv_q2_1_0_1_p1 : valid (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) := h_q2_1_0_1_p1.1
  have hj_q2_1_0_1_p1 : toJ (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) = (180 : ℤ) • g2 := by
    rw [h_q2_1_0_1_p1.2]; exact (natCast_zsmul g2 180).symm
  have hc_q2_1_0_1_c1 : sieve45DivCanonical 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (sieve45Nsmul
      263 180 (s45Deg2 30 21 18 213))) = true := by decide +kernel
  have h_q2_1_0_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_0_1_p0 hv_q2_1_0_1_p1 (hComb.2.1 263 _ hc_q2_1_0_1_c1)
  have hj_q2_1_0_1_c1 : toJ (sieve45Add 263 (s45Deg2 131 45 0 0) (sieve45Nsmul 263 180 (s45Deg2 30
      21 18 213))) = (1 : ℤ) • g0 + (180 : ℤ) • g2 := by
        rw [h_q2_1_0_1_c1.2, hj_q2_1_0_1_p0, hj_q2_1_0_1_p1]
  have hnz_q2_1_0_1_eq : sieve45DivEq (sieve45Add 263 (s45Deg2 131 45 0 0) (sieve45Nsmul 263 180
      (s45Deg2 30 21 18 213))) s45Zero = false := by decide +kernel
  have hnz_q2_1_0_1 : (1 : ℤ) • g0 + (180 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_0_1_c1.1 hM.1
      (by rw [hj_q2_1_0_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 263 (s45Deg2 131 45 0 0) (sieve45Nsmul 263 180 (s45Deg2 30 21
        18 213))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_1_eq; cases hnz_q2_1_0_1_eq
  have hv_q2_1_1_0_p0 : valid (s45Deg2 131 45 0 0) := hvg0
  have hj_q2_1_1_0_p0 : toJ (s45Deg2 131 45 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hv_q2_1_1_0_p1 : valid (s45Deg1 25 0) := hvg1
  have hj_q2_1_1_0_p1 : toJ (s45Deg1 25 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_1_1_0_c1 : sieve45DivCanonical 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0))
      = true := by decide +kernel
  have h_q2_1_1_0_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_0_p0 hv_q2_1_1_0_p1 (hComb.2.1 263 _ hc_q2_1_1_0_c1)
  have hj_q2_1_1_0_c1 : toJ (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0)) =
      (1 : ℤ) • g0 + (1 : ℤ) • g1 := by rw [h_q2_1_1_0_c1.2, hj_q2_1_1_0_p0, hj_q2_1_1_0_p1]
  have hnz_q2_1_1_0_eq : sieve45DivEq (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0)) s45Zero =
      false := by decide +kernel
  have hnz_q2_1_1_0 : (1 : ℤ) • g0 + (1 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_0_c1.1 hM.1
      (by rw [hj_q2_1_1_0_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_0_eq; cases hnz_q2_1_1_0_eq
  have hv_q2_1_1_1_p0 : valid (s45Deg2 131 45 0 0) := hvg0
  have hj_q2_1_1_1_p0 : toJ (s45Deg2 131 45 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hv_q2_1_1_1_p1 : valid (s45Deg1 25 0) := hvg1
  have hj_q2_1_1_1_p1 : toJ (s45Deg1 25 0) = (1 : ℤ) • g1 := by rw [one_zsmul]
  have hc_q2_1_1_1_p2 : sieve45DivCanonical 263 (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) =
      true := by decide +kernel
  have h_q2_1_1_1_p2 := hComb.2.2.1 263 h2 valid toJ hM 180
      (by decide) (s45Deg2 30 21 18 213) hvg2 (hComb.2.1 263 _ hc_q2_1_1_1_p2)
  have hv_q2_1_1_1_p2 : valid (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) := h_q2_1_1_1_p2.1
  have hj_q2_1_1_1_p2 : toJ (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213)) = (180 : ℤ) • g2 := by
    rw [h_q2_1_1_1_p2.2]; exact (natCast_zsmul g2 180).symm
  have hc_q2_1_1_1_c1 : sieve45DivCanonical 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0))
      = true := by decide +kernel
  have h_q2_1_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_1_p0 hv_q2_1_1_1_p1 (hComb.2.1 263 _ hc_q2_1_1_1_c1)
  have hj_q2_1_1_1_c1 : toJ (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0)) =
      (1 : ℤ) • g0 + (1 : ℤ) • g1 := by rw [h_q2_1_1_1_c1.2, hj_q2_1_1_1_p0, hj_q2_1_1_1_p1]
  have hc_q2_1_1_1_c2 : sieve45DivCanonical 263 (sieve45Add 263 (sieve45Add 263 (s45Deg2 131 45 0 0)
      (s45Deg1 25 0)) (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213))) = true := by decide +kernel
  have h_q2_1_1_1_c2 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ h_q2_1_1_1_c1.1 hv_q2_1_1_1_p2 (hComb.2.1 263 _ hc_q2_1_1_1_c2)
  have hj_q2_1_1_1_c2 : toJ (sieve45Add 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0))
      (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213))) = (1 : ℤ) • g0 + (1 : ℤ) • g1 +
      (180 : ℤ) • g2 := by rw [h_q2_1_1_1_c2.2, hj_q2_1_1_1_c1, hj_q2_1_1_1_p2]
  have hnz_q2_1_1_1_eq : sieve45DivEq (sieve45Add 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1
      25 0)) (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1_1 : (1 : ℤ) • g0 + (1 : ℤ) • g1 + (180 : ℤ) • g2 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_1_c2.1 hM.1
      (by rw [hj_q2_1_1_1_c2, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 263 (sieve45Add 263 (s45Deg2 131 45 0 0) (s45Deg1 25 0))
        (sieve45Nsmul 263 180 (s45Deg2 30 21 18 213))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_1_eq; cases hnz_q2_1_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 263 (sieve45Nsmul 263 120 (s45Deg2 30 21 18 213)) &&
      !(sieve45DivEq (sieve45Nsmul 263 120 (s45Deg2 30 21 18 213)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (120 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 263 (sieve45Nsmul 263 120 (s45Deg2 30 21 18 213)) hnz_q3_chk.1
    rcases hComb.2.2.1 263 h2 valid toJ hM 120
        (by decide) (s45Deg2 30 21 18 213) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 263 120 (s45Deg2 30 21 18 213)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 263 120 (s45Deg2 30 21 18 213)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 263 (sieve45Nsmul 263 72 (s45Deg2 30 21 18 213)) &&
      !(sieve45DivEq (sieve45Nsmul 263 72 (s45Deg2 30 21 18 213)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (72 : ℤ) • g2 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 263 (sieve45Nsmul 263 72 (s45Deg2 30 21 18 213)) hnz_q5_chk.1
    rcases hComb.2.2.1 263 h2 valid toJ hM 72
        (by decide) (s45Deg2 30 21 18 213) hvg2 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 263 72 (s45Deg2 30 21 18 213)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 263 72 (s45Deg2 30 21 18 213)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 360 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 360 := Nat.le_of_dvd (by omega) hqd
    have hprod : 360 = 2 * 2 * 2 * 3 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((((h0 | h1) | h2) | h3) | h4) | h5)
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
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
  have hker : ∀ d0 d1 d2 : ℕ, d0 < 2 → d1 < 2 → d2 < 360 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 +
      (d2 : ℤ) • g2 = 0 → d0 = 0 ∧ d1 = 0 ∧ d2 = 0 := by
    intro d0 d1 d2 hd0 hd1 hd2 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 360 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 360)
    set o1 := 2 / Nat.gcd d1 2
    have ho1_mul : o1 * Nat.gcd d1 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 2)
    have ho1_dvd_s : o1 ∣ 360 := dvd_trans ⟨Nat.gcd d1 2, ho1_mul.symm⟩ (by decide : 2 ∣ 360)
    set o2 := 360 / Nat.gcd d2 360
    have ho2_mul : o2 * Nat.gcd d2 360 = 360 := Nat.div_mul_cancel (Nat.gcd_dvd_right d2 360)
    have ho2_dvd_s : o2 ∣ 360 := dvd_trans ⟨Nat.gcd d2 360, ho2_mul.symm⟩ (by decide : 360 ∣ 360)
    set L := Nat.lcm o0 (Nat.lcm o1 o2)
    have hL_dvd : L ∣ 360 := Nat.lcm_dvd ho0_dvd_s (Nat.lcm_dvd ho1_dvd_s ho2_dvd_s)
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
        have hgeq : Nat.gcd d2 360 = 360 := by rw [ho1, one_mul] at ho2_mul; exact ho2_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d2 360) hd2
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 360 := dvd_trans hqd hL_dvd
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
    set r2 := (t * d2) % 360
    have hr2_lt : r2 < 360 := Nat.mod_lt _ (by omega)
    have hsdvd2 : 360 ∣ q * (t * d2) := by
      rcases ho2_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d2 360 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d2) = L * (Nat.gcd d2 360 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o2 * Nat.gcd d2 360) * (u * k) := by rw [hu]; ring
        _ = 360 * (u * k) := by rw [ho2_mul]⟩
    have hqr2 : 360 ∣ q * r2 := by
      have hdiv := Nat.div_add_mod (t * d2) 360
      have h1 : q * (t * d2) = 360 * (q * ((t * d2) / 360)) + q * r2 := by
        calc q * (t * d2) = q * (360 * ((t * d2) / 360) + r2) := by conv_lhs => rw [← hdiv]
          _ = 360 * (q * ((t * d2) / 360)) + q * r2 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d2) / 360), rfl⟩).mp (h1 ▸ hsdvd2)
    have hr2_smul : (t : ℤ) • ((d2 : ℤ) • g2) = (r2 : ℤ) • g2 := by
      have hdiv := Nat.div_add_mod (t * d2) 360
      have h1 : (t : ℤ) • ((d2 : ℤ) • g2) = ((t * d2 : ℕ) : ℤ) • g2 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d2 : ℕ) : ℤ) = ((360 * ((t * d2) / 360) : ℕ) : ℤ) + (r2 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (360 : ℤ), mul_zsmul, hord2, smul_zero,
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
        have hpos : 0 < Nat.gcd d2 360 := Nat.gcd_pos_of_pos_right d2 (by omega)
        have hcop : Nat.Coprime (d2 / Nat.gcd d2 360) o2 := by
          simpa [o2] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o2 ∣ t * (d2 / Nat.gcd d2 360) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d2 360 * (t * (d2 / Nat.gcd d2 360)) = t * (Nat.gcd d2 360 *
              (d2 / Nat.gcd d2 360)) := by ring
            _ = t * d2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 360)]
            _ = 360 * k := hk
            _ = (o2 * Nat.gcd d2 360) * k := by rw [ho2_mul]
            _ = Nat.gcd d2 360 * (o2 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t (Nat.lcm_dvd ho1_t ho2_t)
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · -- q = 2, q_rk = 3
      have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 1 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hdvd_2 : 180 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 180 = 360 by decide]; exact hqr2)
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
            have hrv_2 : r2 = 180 := by omega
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
            have hrv_2 : r2 = 180 := by omega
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
            have hrv_2 : r2 = 180 := by omega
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
            have hrv_2 : r2 = 180 := by omega
            simp only [hrv_0, hrv_1, hrv_2, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1_1 hr_sum0
    · -- q = 3, q_rk = 1
      have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hr1_z : r1 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr1) hr1_lt
      have hdvd_2 : 120 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 120 = 360 by decide]; exact hqr2)
      rcases hdvd_2 with ⟨c2, hc2⟩
      have hc2_lt : c2 < 3 := by omega
      have hc_pos : 0 < c2 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, hr1_z, by omega⟩
      have hr_last0 : (r2 : ℤ) • g2 = 0 := by
        simp only [hr0_z, hr1_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c2 hc2_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (120 : ℤ) • g2 = 0 := by
        have hkm : k * c2 = 3 * ((k * c2) / 3) + 1 := by linarith [Nat.div_add_mod (k * c2) 3]
        have h2 : (k : ℤ) • ((r2 : ℤ) • g2) = (((k * c2) / 3 : ℕ) : ℤ) • ((360 : ℤ) • g2) +
            (120 : ℤ) • g2 := by
          have hrc : (r2 : ℤ) = (c2 : ℤ) * (120 : ℤ) := by
            exact_mod_cast (by linarith : r2 = c2 * 120)
          have hkmz : (k : ℤ) * (c2 : ℤ) = (3 : ℤ) * (((k * c2) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (120 : ℤ) = (360 : ℤ) := by decide
          have hsc : (k : ℤ) * (r2 : ℤ) = (((k * c2) / 3 : ℕ) : ℤ) * (360 : ℤ) + (120 : ℤ) := by
            calc (k : ℤ) * (r2 : ℤ) = ((k : ℤ) * (c2 : ℤ)) * (120 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c2) / 3 : ℕ) : ℤ) + 1) * (120 : ℤ) := by rw [hkmz]
              _ = (((k * c2) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (120 : ℤ)) + (120 : ℤ) := by ring
              _ = (((k * c2) / 3 : ℕ) : ℤ) * (360 : ℤ) + (120 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord2, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · -- q = 5, q_rk = 1
      have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hr1_z : r1 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr1) hr1_lt
      have hdvd_2 : 72 ∣ r2 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 72 = 360 by decide]; exact hqr2)
      rcases hdvd_2 with ⟨c2, hc2⟩
      have hc2_lt : c2 < 5 := by omega
      have hc_pos : 0 < c2 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, hr1_z, by omega⟩
      have hr_last0 : (r2 : ℤ) • g2 = 0 := by
        simp only [hr0_z, hr1_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c2 hc2_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (72 : ℤ) • g2 = 0 := by
        have hkm : k * c2 = 5 * ((k * c2) / 5) + 1 := by linarith [Nat.div_add_mod (k * c2) 5]
        have h2 : (k : ℤ) • ((r2 : ℤ) • g2) = (((k * c2) / 5 : ℕ) : ℤ) • ((360 : ℤ) • g2) +
            (72 : ℤ) • g2 := by
          have hrc : (r2 : ℤ) = (c2 : ℤ) * (72 : ℤ) := by
            exact_mod_cast (by linarith : r2 = c2 * 72)
          have hkmz : (k : ℤ) * (c2 : ℤ) = (5 : ℤ) * (((k * c2) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (72 : ℤ) = (360 : ℤ) := by decide
          have hsc : (k : ℤ) * (r2 : ℤ) = (((k * c2) / 5 : ℕ) : ℤ) * (360 : ℤ) + (72 : ℤ) := by
            calc (k : ℤ) * (r2 : ℤ) = ((k : ℤ) * (c2 : ℤ)) * (72 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c2) / 5 : ℕ) : ℤ) + 1) * (72 : ℤ) := by rw [hkmz]
              _ = (((k * c2) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (72 : ℤ)) + (72 : ℤ) := by ring
              _ = (((k * c2) / 5 : ℕ) : ℤ) * (360 : ℤ) + (72 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord2, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 u2 v0 v1 v2 : ℕ, u0 < 2 → u1 < 2 → u2 < 360 → v0 < 2 → v1 < 2 → v2 < 360 →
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
    set d2 := (((u2 : ℤ) - (v2 : ℤ)) % (360 : ℤ)).toNat
    have hd2_lt : d2 < 360 := by
      have := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (360 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u2 : ℤ) - (v2 : ℤ)) (by omega : (0 : ℤ) < 360); omega
    have hd2_smul : ((u2 : ℤ) - (v2 : ℤ)) • g2 = (d2 : ℤ) • g2 := by
      have hnn := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (360 : ℤ) ≠ 0)
      have hca : (d2 : ℤ) = ((u2 : ℤ) - (v2 : ℤ)) % (360 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u2 : ℤ) - (v2 : ℤ)) (360 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (360 : ℤ), mul_zsmul, hord2, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u2 : ℤ) - (v2 : ℤ)) (by omega : (360 : ℤ) ≠ 0)
      have hmod0 : ((u2 : ℤ) - (v2 : ℤ)) % (360 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 263 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 263 a2 b2 w
            match Nat.beq r.1 263 with | true => s45Invalid | false => s45Div2ToDiv r
          | _, _ => s45Invalid
  have hstepAdd : ∀ a b w, valid a → valid b → stepAdd a b w ≠ s45Invalid →
      valid (stepAdd a b w) ∧ toJ (stepAdd a b w) = toJ a + toJ b := by
    intro a b w hva hvb hne
    dsimp only [stepAdd] at hne ⊢
    cases ha0 : sieve45DivEq a s45Zero with
    | true =>
      simp only [ha0] at hne ⊢; have ha := hComb.1 _ _ ha0; exact ⟨hvb, by
          rw [ha, hM.2.1, zero_add]⟩
    | false =>
      simp only [ha0] at hne ⊢
      cases hb0 : sieve45DivEq b s45Zero with
      | true =>
        simp only [hb0] at hne ⊢; have hb := hComb.1 _ _ hb0; exact ⟨hva, by
            rw [hb, hM.2.1, add_zero]⟩
      | false =>
        simp only [hb0] at hne ⊢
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
          cases hrp : Nat.beq (sieve45HarleyWit 263 a2 b2 w).1 263 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 263 a2 b2 w).1 ≠ 263 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 263 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 263)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 263 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 30 21 18 213, 0), (s45Deg2 76 123 9 114, 0),
      (s45Deg2 65 4 80 37, 6), (s45Deg2 60 160 162 35, 85), (s45Deg2 198 140 16 188, 221),
      (s45Deg2 5 195 102 157, 58), (s45Deg2 60 82 79 41, 9), (s45Deg2 149 245 120 33, 140),
      (s45Deg2 206 140 66 229, 240), (s45Deg2 156 108 211 119, 53), (s45Deg2 173 142 9 159, 236),
      (s45Deg2 18 55 83 125, 3), (s45Deg2 84 34 55 147, 108), (s45Deg2 191 159 119 218, 23),
      (s45Deg2 38 143 54 221, 102), (s45Deg2 28 71 35 110, 256), (s45Deg2 3 16 233 135, 122),
      (s45Deg2 226 185 189 120, 85)]
  have hbaby_chk : chkChain (s45Deg2 30 21 18 213) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 19 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g2 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g2 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 30 21 18 213) g2 hvg2 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 263 (s45Deg2 76 23 247 80) && sieve45DivEq (stepAdd
      (getBaby 18) (s45Deg2 30 21 18 213) 258) (s45Deg2 76 23 247 80)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 76 23 247 80) ∧ toJ (s45Deg2 76 23 247 80) = (19 : ℤ) • g2 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 18) (s45Deg2 30 21 18 213) 258 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 263 _ hstepB_chk.1
    rcases hgetBaby 18 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 18) (s45Deg2 30 21 18 213) 258 hvb hvg2 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 76 23 247 80, 0), (s45Deg2 79 2 60 71, 0),
      (s45Deg2 1 72 1 39, 219), (s45Deg2 170 246 84 81, 211), (s45Deg2 243 109 147 154, 93),
      (s45Deg2 7 195 26 114, 70), (s45Deg2 126 222 23 58, 187), (s45Deg2 162 255 218 8, 62),
      (s45Deg2 82 242 92 4, 254), (s45Deg2 121 236 216 213, 124), (s45Deg2 49 124 67 192, 260),
      (s45Deg2 54 132 14 83, 47), (s45Deg2 182 234 116 153, 102), (s45Deg2 17 180 20 82, 42),
      (s45Deg2 177 226 23 169, 215), (s45Deg2 111 164 66 171, 143), (s45Deg2 120 152 107 120, 80),
      (s45Deg2 226 185 74 143, 79)]
  have hgiant_chk : chkChain (s45Deg2 76 23 247 80) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 19 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((19 * j : ℕ) : ℤ) • g2 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((19 : ℤ) • g2) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 76 23 247 80) ((19 : ℤ) • g2) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
          0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 131 45 0 0, 0)]
  have hext_chk0 : chkChain (s45Deg2 131 45 0 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 131 45 0 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let extTail1 : List (Sieve45Div × Nat) := [(s45Deg1 25 0, 0)]
  have hext_chk1 : chkChain (s45Deg1 25 0) extTail1 s45Zero = true := by decide +kernel
  let getExt1 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail1.getD k (s45Zero, 0)).1
  have hgetExt1 : ∀ i : ℕ, i < 2 → valid (getExt1 i) ∧ toJ (getExt1 i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt1, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg1 25 0) g1 hvg1 rfl extTail1 s45Zero 0 hext_chk1 hM.1 h0z k
          (by simp only [extTail1, List.length_cons, List.length_nil]; omega)
      simpa only [getExt1, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 2279755555 (BinaryTree.node 912954652 (BinaryTree.node 477287607
      (BinaryTree.node 414760700 (BinaryTree.node 50734 (BinaryTree.node 18911 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 435939667 (BinaryTree.node 420924938
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 872496575
      (BinaryTree.node 684689052 (BinaryTree.node 497108780 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 903068687 (BinaryTree.node 876302609 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1604743491 (BinaryTree.node 1279976352
      (BinaryTree.node 1219982377 (BinaryTree.node 1019647698 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1547995034 (BinaryTree.node 1402386644 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2001423940 (BinaryTree.node 1948278711
      (BinaryTree.node 1766346651 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2218098031 (BinaryTree.node 2211589895 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 3783087586 (BinaryTree.node 2801294256 (BinaryTree.node
      2522953759 (BinaryTree.node 2476429833 (BinaryTree.node 2339767739 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2591189367 (BinaryTree.node 2584693731
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3277517884
      (BinaryTree.node 3036427829 (BinaryTree.node 2850075624 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3522712008 (BinaryTree.node 3400402378 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 4366813937 (BinaryTree.node 3926378833
      (BinaryTree.node 3899746443 (BinaryTree.node 3821740979 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4093094513 (BinaryTree.node 3930319727 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4565820723 (BinaryTree.node 4387966398
      (BinaryTree.node 4375228953 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4641726857 (BinaryTree.nil) (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
      BinaryTree.node (2279755555, 0, 0, 12, 0, 0, 0) (BinaryTree.node (912954652, 0, 0, 170, 0, 0,
      188) (BinaryTree.node (477287607, 0, 1, 264, 0, 0, 210) (BinaryTree.node (414760700, 0, 1,
      61, 0, 0, 256) (BinaryTree.node (50734, 0, 0, 168, 0, 0, 0) (BinaryTree.node (18911, 0, 0,
      192, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (435939667, 1, 1,
      258, 196, 0, 102) (BinaryTree.node (420924938, 0, 0, 215, 0, 0,
      204) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (872496575, 0, 1,
      212, 0, 0, 152) (BinaryTree.node (684689052, 1, 1, 39, 100, 0,
      237) (BinaryTree.node (497108780, 1, 1, 188, 2, 0,
      235) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (903068687, 0, 0,
      220, 0, 0, 139) (BinaryTree.node (876302609, 1, 0, 281, 135, 0,
      39) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1604743491, 1,
      0, 280, 58, 0, 59) (BinaryTree.node (1279976352, 1, 1, 297, 11, 0,
      233) (BinaryTree.node (1219982377, 0, 0, 109, 0, 0, 240) (BinaryTree.node (1019647698, 1, 0,
      273, 253, 0,
      95) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1547995034, 0, 0,
      267, 0, 0, 169) (BinaryTree.node (1402386644, 1, 1, 242, 87, 0,
      3) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2001423940, 0, 0,
      164, 0, 0, 106) (BinaryTree.node (1948278711, 1, 1, 152, 101, 0,
      0) (BinaryTree.node (1766346651, 1, 1, 167, 75, 0,
      94) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2218098031, 1, 1,
      310, 11, 0, 0) (BinaryTree.node (2211589895, 0, 0, 269, 0, 0,
      191) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (3783087586, 1,
      0, 87, 10, 0, 195) (BinaryTree.node (2801294256, 0, 0, 196, 0, 0,
      157) (BinaryTree.node (2522953759, 0, 0, 348, 0, 0, 93) (BinaryTree.node (2476429833, 1, 1,
      196, 148, 0, 157) (BinaryTree.node (2339767739, 0, 1, 190, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2591189367, 0, 0,
      91, 0, 0, 15) (BinaryTree.node (2584693731, 1, 1, 50, 252, 0,
      193) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3277517884, 0,
      1, 155, 0, 0, 124) (BinaryTree.node (3036427829, 1, 1, 193, 188, 0,
      172) (BinaryTree.node (2850075624, 1, 1, 333, 242, 0,
      248) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3522712008, 1, 1,
      63, 252, 0, 33) (BinaryTree.node (3400402378, 1, 1, 118, 176, 0,
      151) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (4366813937, 1,
      1, 102, 67, 0, 111) (BinaryTree.node (3926378833, 1, 0, 79, 128, 0,
      55) (BinaryTree.node (3899746443, 0, 0, 140, 0, 0, 93) (BinaryTree.node (3821740979, 0, 1,
      117, 0, 0,
      16) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4093094513, 0, 0,
      303, 0, 0, 208) (BinaryTree.node (3930319727, 0, 1, 148, 0, 0,
      193) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4565820723, 1,
      0, 291, 57, 0, 197) (BinaryTree.node (4387966398, 0, 1, 299, 0, 0,
      74) (BinaryTree.node (4375228953, 0, 0, 155, 0, 0,
      124) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4641726857, 0, 0,
      153, 0, 0, 69) (BinaryTree.nil) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Bool :=
      fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, c2, w0, w1, w2) lw rw =>
          let d2 := stepAdd (getGiant (c2 / 19)) (getBaby (c2 % 19)) w2
          let d12 := stepAdd (getExt1 c1) d2 w1
          let dc := stepAdd (getExt0 c0) d12 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 2 && Nat.blt c2 360 &&
            Nat.testBit
              0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((c0 * 2 + c1) * 360 + c2) &&
            sieve45DivCanonical 263 d2 && sieve45DivCanonical 263 d12 && sieve45DivCanonical 263 dc
              &&
            Nat.beq (sieve45DivPack 263 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 c2 : ℕ, c0 < 2 ∧ c1 < 2 ∧ c2 <
        360 ∧ Nat.testBit
        0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((c0 * 2 + c1) * 360 + c2) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 +
          (c2 : ℤ) • g2 ∧ sieve45DivPack 263 dc = pk := by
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
          have hc2_lt : c2 < 360 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.1.2
          rcases hgetGiant (c2 / 19) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c2 % 19) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w2 hvg hvb (hComb.2.1 263 _ hchk.1.1.1.1.1.2) with ⟨hvd2, hjd2⟩
          rcases hgetExt1 c1 hc1_lt with ⟨hve1, hje1⟩
          rcases hstepAdd _ _ w1 hve1 hvd2 (hComb.2.1 263 _ hchk.1.1.1.1.2) with ⟨hvd12, hjd12⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd12 (hComb.2.1 263 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, c2, hc0_lt, hc1_lt, hc2_lt, hchk.1.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((19 * (c2 / 19) : ℕ) : ℤ) + ((c2 % 19 : ℕ) : ℤ) = (c2 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c2 19
          rw [hjd, hje0, hjd12, hje1, hjd2, hjg, hjb, ← add_zsmul, hcast, add_assoc]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 2401179055 (BinaryTree.node 1054754329 (BinaryTree.node 477287607
      (BinaryTree.node 214890447 (BinaryTree.node 140137492 (BinaryTree.node 43660257
      (BinaryTree.node 29798552 (BinaryTree.node 122000 (BinaryTree.node 26 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 37444920 (BinaryTree.node 31264948
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 82900465
      (BinaryTree.node 79892545 (BinaryTree.node 49128417 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 92479147 (BinaryTree.node 83601343 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 200865301 (BinaryTree.node 184047526
      (BinaryTree.node 180842932 (BinaryTree.node 141071460 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 200658154 (BinaryTree.node 193844956 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 211837542 (BinaryTree.node 203020271
      (BinaryTree.node 202075455 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 214190507 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 336018313
      (BinaryTree.node 278515572 (BinaryTree.node 249854767 (BinaryTree.node 223754105
      (BinaryTree.node 220819822 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 265123181 (BinaryTree.node 255867663 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 306939418 (BinaryTree.node 305837666 (BinaryTree.node
      290485124 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 325686632
      (BinaryTree.node 315487981 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 418362385 (BinaryTree.node 381874692 (BinaryTree.node 366623709
      (BinaryTree.node 353949889 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 414760700 (BinaryTree.node 385307304 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 454653282 (BinaryTree.node 450088144 (BinaryTree.node
      423994954 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 454667387
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 808144369 (BinaryTree.node 649420963
      (BinaryTree.node 547489737 (BinaryTree.node 516592756 (BinaryTree.node 513527920
      (BinaryTree.node 495859209 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 535843102 (BinaryTree.node 527737638 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 584049245 (BinaryTree.node 567872773 (BinaryTree.node
      555550169 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 628241796
      (BinaryTree.node 604140185 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 746899188 (BinaryTree.node 710716748 (BinaryTree.node 671840622
      (BinaryTree.node 655768925 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 742775740 (BinaryTree.node 721836828 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 762040283 (BinaryTree.node 748655224 (BinaryTree.node
      747593691 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 765536072
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 932014927 (BinaryTree.node 869530462
      (BinaryTree.node 829052686 (BinaryTree.node 811864859 (BinaryTree.node 808282801
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 846421035
      (BinaryTree.node 846074122 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 897534322 (BinaryTree.node 878675115 (BinaryTree.node 872496575
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 921033071
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1008814753 (BinaryTree.node 980517284
      (BinaryTree.node 948807705 (BinaryTree.node 935225344 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 990318269 (BinaryTree.node 980970149 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1040413201 (BinaryTree.node 1038813773
      (BinaryTree.node 1025533277 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1043542738 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      1853834507 (BinaryTree.node 1415280005 (BinaryTree.node 1296054902 (BinaryTree.node 1175096191
      (BinaryTree.node 1148670101 (BinaryTree.node 1134987102 (BinaryTree.node 1075162213
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1165097380
      (BinaryTree.node 1155520226 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1258627963 (BinaryTree.node 1202324062 (BinaryTree.node 1198022262
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1276524123
      (BinaryTree.node 1271068255 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1381763734 (BinaryTree.node 1365278863 (BinaryTree.node 1313191859
      (BinaryTree.node 1310707080 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1378043680 (BinaryTree.node 1369703746 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1407872270 (BinaryTree.node 1389269088 (BinaryTree.node
      1387348537 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1408103057
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1677703581 (BinaryTree.node 1483726376
      (BinaryTree.node 1433364341 (BinaryTree.node 1432194352 (BinaryTree.node 1430657764
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1471683535
      (BinaryTree.node 1442242811 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1528336219 (BinaryTree.node 1525190438 (BinaryTree.node 1486064500
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1606498284
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1754729927 (BinaryTree.node 1705817936
      (BinaryTree.node 1683237980 (BinaryTree.node 1677954139 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1736570444 (BinaryTree.node 1733479577 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1832642924 (BinaryTree.node 1805622011
      (BinaryTree.node 1805263142 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1846418750 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 2166646631
      (BinaryTree.node 1997035627 (BinaryTree.node 1947449088 (BinaryTree.node 1911064616
      (BinaryTree.node 1887017940 (BinaryTree.node 1861411242 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1945398407 (BinaryTree.node 1928234932 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1987115177 (BinaryTree.node 1963196124
      (BinaryTree.node 1956481724 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1995583007 (BinaryTree.node 1993047885 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 2100506829 (BinaryTree.node 2081252401 (BinaryTree.node
      2072137103 (BinaryTree.node 2070155366 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2090905298 (BinaryTree.node 2086462645 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2136002922 (BinaryTree.node 2119965465 (BinaryTree.node
      2117096907 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2138845525
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2291061666 (BinaryTree.node 2208695103
      (BinaryTree.node 2183545158 (BinaryTree.node 2182967783 (BinaryTree.node 2171618710
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2208645627
      (BinaryTree.node 2200766403 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2226545429 (BinaryTree.node 2224455317 (BinaryTree.node 2211453035
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2246485004
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2348687406 (BinaryTree.node 2327018043
      (BinaryTree.node 2313973853 (BinaryTree.node 2303363440 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2348665663 (BinaryTree.node 2339767739 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2386176462 (BinaryTree.node 2379781355
      (BinaryTree.node 2375754622 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2395712301 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      3727655025 (BinaryTree.node 2941277670 (BinaryTree.node 2636165803 (BinaryTree.node 2511710776
      (BinaryTree.node 2454079219 (BinaryTree.node 2416610822 (BinaryTree.node 2407056017
      (BinaryTree.node 2401594069 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2426939682 (BinaryTree.node 2422942811 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2475731393 (BinaryTree.node 2463026897 (BinaryTree.node
      2454100962 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2499388386
      (BinaryTree.node 2488833085 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 2594104771 (BinaryTree.node 2578323921 (BinaryTree.node 2576263893
      (BinaryTree.node 2556223786 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2594055295 (BinaryTree.node 2591329183 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2619839187 (BinaryTree.node 2619171520 (BinaryTree.node
      2601946603 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2631177546
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2805759575 (BinaryTree.node 2711904580
      (BinaryTree.node 2682724449 (BinaryTree.node 2666805828 (BinaryTree.node 2663838235
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2702277129
      (BinaryTree.node 2685666087 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2730625983 (BinaryTree.node 2721480665 (BinaryTree.node 2716315559
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2732656048
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2855361382 (BinaryTree.node 2815621459
      (BinaryTree.node 2809657099 (BinaryTree.node 2807212053 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2846271740 (BinaryTree.node 2839567354 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2891742698 (BinaryTree.node 2874466852
      (BinaryTree.node 2857322503 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2915699308 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 3387426533
      (BinaryTree.node 3124995737 (BinaryTree.node 3048051889 (BinaryTree.node 2970057960
      (BinaryTree.node 2956304524 (BinaryTree.node 2948918115 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2997460026 (BinaryTree.node 2997127205 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3096944864 (BinaryTree.node 3069271305
      (BinaryTree.node 3066136962 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3124831281 (BinaryTree.node 3119463096 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 3331084593 (BinaryTree.node 3277517884 (BinaryTree.node
      3274438455 (BinaryTree.node 3196278580 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3319056622 (BinaryTree.node 3316691254 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3370586408 (BinaryTree.node 3369404651 (BinaryTree.node
      3360575857 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3372093256
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3506696142 (BinaryTree.node 3424754390
      (BinaryTree.node 3413430704 (BinaryTree.node 3394820964 (BinaryTree.node 3394636737
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3421004192
      (BinaryTree.node 3415383617 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3489525275 (BinaryTree.node 3437443765 (BinaryTree.node 3433015016
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3492020664
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3627690593 (BinaryTree.node 3544110061
      (BinaryTree.node 3531649513 (BinaryTree.node 3526176679 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3604688448 (BinaryTree.node 3600413292 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3654109619 (BinaryTree.node 3647264282
      (BinaryTree.node 3637612454 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3667817544 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      4306932771 (BinaryTree.node 3994621861 (BinaryTree.node 3870729061 (BinaryTree.node 3793973707
      (BinaryTree.node 3762351689 (BinaryTree.node 3759256016 (BinaryTree.node 3748056851
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3777214435
      (BinaryTree.node 3763934035 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3822256480 (BinaryTree.node 3821740979 (BinaryTree.node 3812413469
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3867575930
      (BinaryTree.node 3853905705 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 3956397613 (BinaryTree.node 3924047847 (BinaryTree.node 3905279118
      (BinaryTree.node 3881742947 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3933163810 (BinaryTree.node 3930319727 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3990872099 (BinaryTree.node 3973752102 (BinaryTree.node
      3956742390 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3994483617
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4153384165 (BinaryTree.node 4059982642
      (BinaryTree.node 4054103396 (BinaryTree.node 4040650883 (BinaryTree.node 4037229772
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4055805810
      (BinaryTree.node 4055116933 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4130843974 (BinaryTree.node 4091974144 (BinaryTree.node 4080960144
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4147005031
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4255224813 (BinaryTree.node 4218741857
      (BinaryTree.node 4198576439 (BinaryTree.node 4174536426 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4247238037 (BinaryTree.node 4234936477 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4286164918 (BinaryTree.node 4275037382
      (BinaryTree.node 4266957300 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4289186954 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 4581925272
      (BinaryTree.node 4466790993 (BinaryTree.node 4384374507 (BinaryTree.node 4348052059
      (BinaryTree.node 4348037954 (BinaryTree.node 4325435753 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4378801698 (BinaryTree.node 4352603124 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4420929278 (BinaryTree.node 4417444990
      (BinaryTree.node 4387966398 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4448754689 (BinaryTree.node 4436112655 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 4524247130 (BinaryTree.node 4495814058 (BinaryTree.node
      4487208709 (BinaryTree.node 4477071674 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4512284208 (BinaryTree.node 4496925714 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4552858257 (BinaryTree.node 4546835747 (BinaryTree.node
      4537692311 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4579049359
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4661680624 (BinaryTree.node 4601950433
      (BinaryTree.node 4590926932 (BinaryTree.node 4588576405 (BinaryTree.node 4587892965
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4600670503
      (BinaryTree.node 4599678587 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4618748792 (BinaryTree.node 4608902226 (BinaryTree.node 4602158300
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4621907746
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4753588783 (BinaryTree.node 4719169385
      (BinaryTree.node 4710201587 (BinaryTree.node 4662545050 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4722792501 (BinaryTree.node 4719851887 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4771416518 (BinaryTree.node 4765284408
      (BinaryTree.node 4759049325 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4772993558 (BinaryTree.nil) (BinaryTree.nil))))))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 263 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 263 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 263)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 263)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 263 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 263 _ hchk.1.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = base + ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs, add_assoc]; exact congrArg (base + ·)
            (by push_cast; rw [add_zsmul, one_zsmul])
      cases i with
      | zero => exact ⟨hd.1, hvn, by simpa using hjn', hchk.1.2⟩
      | succ i' =>
        have hrec := ih hd.1 base (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let d_off : Sieve45Div := s45Deg1 25 0
  have hd_off : valid d_off ∧ toJ d_off = (0 : ℤ) • g0 + (1 : ℤ) • g1 := ⟨hvg1, by
      simp only [d_off, zero_zsmul, zero_add, one_zsmul]; rfl⟩
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 263 d_off) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 64 167 181 131, 0), (s45Deg2 87 74 3 239,
      45), (s45Deg2 100 176 260 131, 150), (s45Deg2 4 81 185 215, 150), (s45Deg2 106 134 200 192,
      4), (s45Deg2 193 0 21 5, 19), (s45Deg2 171 109 215 194, 82), (s45Deg2 81 236 101 62, 109),
      (s45Deg2 40 195 146 81, 22), (s45Deg2 260 120 203 212, 227), (s45Deg2 100 80 12 75, 80),
      (s45Deg2 40 70 72 160, 187), (s45Deg2 131 24 102 77, 56), (s45Deg2 200 20 69 239, 0),
      (s45Deg2 30 39 156 142, 0), (s45Deg2 125 220 29 10, 168), (s45Deg2 12 20 246 224, 168),
      (s45Deg2 6 65 239 233, 227), (s45Deg2 244 130 66 99, 92), (s45Deg2 257 196 142 148, 123),
      (s45Deg2 16 70 80 261, 88), (s45Deg2 93 148 46 223, 27), (s45Deg2 233 38 44 70, 177),
      (s45Deg2 94 220 97 119, 29), (s45Deg2 28 225 94 57, 222), (s45Deg2 176 193 147 121, 216),
      (s45Deg2 128 6 150 117, 212), (s45Deg2 192 248 256 57, 250), (s45Deg2 254 36 167 187, 79),
      (s45Deg2 19 54 135 140, 60), (s45Deg2 228 258 131 217, 87), (s45Deg2 7 253 176 214, 10),
      (s45Deg2 102 257 254 252, 237), (s45Deg2 99 108 23 66, 93), (s45Deg2 234 136 118 259, 111),
      (s45Deg2 19 186 139 34, 231), (s45Deg2 1 188 191 141, 217), (s45Deg2 232 181 99 213, 135),
      (s45Deg2 253 177 252 227, 150), (s45Deg2 217 171 155 4, 9), (s45Deg2 116 51 143 168, 81),
      (s45Deg2 29 221 184 240, 123), (s45Deg2 95 205 236 134, 181), (s45Deg2 86 179 261 179, 246),
      (s45Deg2 193 124 236 252, 13), (s45Deg2 94 143 180 81, 175), (s45Deg2 225 157 212 16, 100),
      (s45Deg2 65 260 238 204, 19), (s45Deg2 14 205 123 233, 231), (s45Deg2 59 237 182 35, 33),
      (s45Deg2 16 245 208 232, 123), (s45Deg2 67 246 245 114, 213), (s45Deg2 212 223 67 188, 112),
      (s45Deg2 198 40 2 158, 127), (s45Deg2 142 162 243 221, 36), (s45Deg2 7 139 35 247, 29),
      (s45Deg2 72 163 110 44, 174), (s45Deg2 181 122 236 134, 45), (s45Deg2 141 205 145 208, 76),
      (s45Deg2 6 198 128 200, 44), (s45Deg2 231 88 209 22, 259), (s45Deg2 152 236 149 45, 189),
      (s45Deg2 23 62 7 143, 153), (s45Deg2 199 258 257 252, 14), (s45Deg2 131 107 2 241, 261),
      (s45Deg2 140 26 156 130, 204), (s45Deg2 16 127 92 253, 219), (s45Deg2 16 234 77 12, 177),
      (s45Deg2 198 156 62 170, 107), (s45Deg2 60 212 66 27, 171), (s45Deg2 184 97 149 209, 96),
      (s45Deg2 100 136 66 256, 169), (s45Deg2 186 133 17 254, 99), (s45Deg2 106 137 26 162, 65),
      (s45Deg2 244 256 114 249, 200), (s45Deg2 157 177 28 210, 28), (s45Deg2 190 57 224 65, 70),
      (s45Deg2 259 179 1 29, 0), (s45Deg2 191 160 214 206, 0), (s45Deg2 59 100 106 114, 13),
      (s45Deg2 50 35 41 11, 245), (s45Deg2 33 2 188 1, 69), (s45Deg2 93 218 60 154, 82),
      (s45Deg2 49 18 140 116, 262), (s45Deg2 37 71 228 69, 29), (s45Deg2 164 107 164 44, 63),
      (s45Deg2 80 83 214 130, 144), (s45Deg2 18 128 97 56, 87), (s45Deg2 254 68 209 230, 146),
      (s45Deg2 100 247 12 107, 17), (s45Deg2 28 90 251 191, 213), (s45Deg2 208 49 54 186, 63),
      (s45Deg2 20 8 244 36, 68), (s45Deg2 25 134 188 168, 167), (s45Deg2 147 210 237 231, 102),
      (s45Deg2 203 81 202 237, 213), (s45Deg2 32 62 192 13, 222), (s45Deg2 246 69 215 191, 167),
      (s45Deg2 107 81 202 164, 39), (s45Deg2 191 240 261 119, 212), (s45Deg2 225 62 223 211, 122),
      (s45Deg2 245 8 102 4, 203), (s45Deg2 149 156 80 15, 142), (s45Deg2 17 46 119 19, 81),
      (s45Deg2 44 245 122 18, 76), (s45Deg2 45 169 10 248, 168), (s45Deg2 18 31 174 246, 210),
      (s45Deg2 11 39 194 100, 46), (s45Deg2 232 166 28 183, 74), (s45Deg2 124 26 209 47, 127),
      (s45Deg2 166 163 112 44, 121), (s45Deg2 66 128 26 57, 247), (s45Deg2 129 98 195 187, 57),
      (s45Deg2 11 158 23 156, 118), (s45Deg2 125 212 166 1, 149), (s45Deg2 52 245 102 122, 232),
      (s45Deg2 136 58 21 210, 19), (s45Deg2 205 136 46 21, 0), (s45Deg2 129 183 80 88, 0),
      (s45Deg2 130 106 39 20, 59), (s45Deg2 152 55 104 2, 67), (s45Deg2 31 93 249 261, 23),
      (s45Deg2 222 43 16 14, 130), (s45Deg2 24 123 228 251, 211), (s45Deg2 168 65 204 235, 22),
      (s45Deg2 254 262 191 184, 160), (s45Deg2 238 192 144 167, 21), (s45Deg2 236 190 73 185, 127),
      (s45Deg2 227 46 249 222, 107), (s45Deg2 30 251 238 144, 142), (s45Deg2 94 134 168 78, 141),
      (s45Deg2 147 57 24 41, 30), (s45Deg2 55 148 27 246, 26), (s45Deg2 246 159 95 252, 9),
      (s45Deg2 189 221 177 39, 188), (s45Deg2 78 157 237 113, 151), (s45Deg2 131 166 250 75, 187),
      (s45Deg2 160 81 133 162, 215), (s45Deg2 79 203 43 131, 190), (s45Deg2 91 131 240 127, 244),
      (s45Deg2 30 77 17 157, 45), (s45Deg2 212 148 224 222, 58), (s45Deg2 10 186 181 114, 75),
      (s45Deg2 247 195 51 252, 259), (s45Deg2 74 16 84 102, 124), (s45Deg2 236 229 106 51, 71),
      (s45Deg2 244 262 137 46, 122), (s45Deg2 123 258 12 216, 120), (s45Deg2 29 244 155 146, 31),
      (s45Deg2 242 188 227 200, 55), (s45Deg2 138 168 207 78, 249), (s45Deg2 6 235 4 243, 235),
      (s45Deg2 18 69 7 120, 171), (s45Deg2 107 39 125 171, 210), (s45Deg2 48 53 43 180, 248),
      (s45Deg2 220 46 117 154, 98), (s45Deg2 92 202 155 64, 42), (s45Deg2 149 20 30 222, 132),
      (s45Deg2 8 73 187 188, 135), (s45Deg2 17 36 58 92, 8), (s45Deg2 199 199 202 171, 64),
      (s45Deg2 3 107 60 109, 23), (s45Deg2 175 240 51 127, 117), (s45Deg2 62 227 156 142, 123),
      (s45Deg2 22 175 17 138, 93), (s45Deg2 4 113 105 77, 49), (s45Deg2 63 228 118 29, 117),
      (s45Deg2 1 139 120 156, 221), (s45Deg2 100 241 12 105, 21), (s45Deg2 73 217 102 135, 9),
      (s45Deg2 46 249 208 113, 193), (s45Deg2 2 147 160 235, 153), (s45Deg2 15 56 11 64, 255),
      (s45Deg2 234 135 161 126, 54), (s45Deg2 45 4 184 7, 53), (s45Deg2 22 218 81 154, 167),
      (s45Deg2 32 157 165 147, 139), (s45Deg2 184 20 3 239, 218), (s45Deg2 150 164 202 11, 222),
      (s45Deg2 230 200 0 0, 23), (s45Deg2 150 164 61 252, 186), (s45Deg2 184 20 260 24, 104),
      (s45Deg2 32 157 98 116, 148), (s45Deg2 22 218 182 109, 82), (s45Deg2 45 4 79 256, 141),
      (s45Deg2 234 135 102 137, 126), (s45Deg2 15 56 252 199, 88), (s45Deg2 2 147 103 28, 90),
      (s45Deg2 46 249 55 150, 151), (s45Deg2 73 217 161 128, 42), (s45Deg2 100 241 251 158, 178),
      (s45Deg2 1 139 143 107, 58), (s45Deg2 63 228 145 234, 162), (s45Deg2 4 113 158 186, 70),
      (s45Deg2 22 175 246 125, 183), (s45Deg2 62 227 107 121, 108), (s45Deg2 175 240 212 136, 201),
      (s45Deg2 3 107 203 154, 25), (s45Deg2 199 199 61 92, 61), (s45Deg2 17 36 205 171, 187),
      (s45Deg2 8 73 76 75, 148), (s45Deg2 149 20 233 41, 229), (s45Deg2 92 202 108 199, 143),
      (s45Deg2 220 46 146 109, 76), (s45Deg2 48 53 220 83, 98), (s45Deg2 107 39 138 92, 43),
      (s45Deg2 18 69 256 143, 178), (s45Deg2 6 235 259 20, 30), (s45Deg2 138 168 56 185, 25),
      (s45Deg2 242 188 36 63, 233), (s45Deg2 29 244 108 117, 226), (s45Deg2 123 258 251 47, 207),
      (s45Deg2 244 262 126 217, 130), (s45Deg2 236 229 157 212, 153), (s45Deg2 74 16 179 161, 167),
      (s45Deg2 247 195 212 11, 93), (s45Deg2 10 186 82 149, 5), (s45Deg2 212 148 39 41, 144),
      (s45Deg2 30 77 246 106, 57), (s45Deg2 91 131 23 136, 182), (s45Deg2 79 203 220 132, 143),
      (s45Deg2 160 81 130 101, 156), (s45Deg2 131 166 13 188, 257), (s45Deg2 78 157 26 150, 176),
      (s45Deg2 189 221 86 224, 27), (s45Deg2 246 159 168 11, 67), (s45Deg2 55 148 236 17, 102),
      (s45Deg2 147 57 239 222, 72), (s45Deg2 94 134 95 185, 246), (s45Deg2 30 251 25 119, 146),
      (s45Deg2 227 46 14 41, 261), (s45Deg2 236 190 190 78, 28), (s45Deg2 238 192 119 96, 80),
      (s45Deg2 254 262 72 79, 152), (s45Deg2 168 65 59 28, 65), (s45Deg2 24 123 35 12, 2),
      (s45Deg2 222 43 247 249, 113), (s45Deg2 31 93 14 2, 229), (s45Deg2 152 55 159 261, 2),
      (s45Deg2 130 106 224 243, 239), (s45Deg2 129 183 183 175, 67), (s45Deg2 205 136 217 242, 27),
      (s45Deg2 136 58 242 53, 0), (s45Deg2 52 245 161 141, 0), (s45Deg2 125 212 97 262, 55),
      (s45Deg2 11 158 240 107, 18), (s45Deg2 129 98 68 76, 229), (s45Deg2 66 128 237 206, 152),
      (s45Deg2 166 163 151 219, 82), (s45Deg2 124 26 54 216, 206), (s45Deg2 232 166 235 80, 115),
      (s45Deg2 11 39 69 163, 208), (s45Deg2 18 31 89 17, 121), (s45Deg2 45 169 253 15, 205),
      (s45Deg2 44 245 141 245, 191), (s45Deg2 17 46 144 244, 245), (s45Deg2 149 156 183 248, 249),
      (s45Deg2 245 8 161 259, 131), (s45Deg2 225 62 40 52, 18), (s45Deg2 191 240 2 144, 235),
      (s45Deg2 107 81 61 99, 113), (s45Deg2 246 69 48 72, 196), (s45Deg2 32 62 71 250, 259),
      (s45Deg2 203 81 61 26, 108), (s45Deg2 147 210 26 32, 229), (s45Deg2 25 134 75 95, 31),
      (s45Deg2 20 8 19 227, 174), (s45Deg2 208 49 209 77, 204), (s45Deg2 28 90 12 72, 261),
      (s45Deg2 100 247 251 156, 112), (s45Deg2 254 68 54 33, 54), (s45Deg2 18 128 166 207, 220),
      (s45Deg2 80 83 49 133, 252), (s45Deg2 164 107 99 219, 98), (s45Deg2 37 71 35 194, 91),
      (s45Deg2 49 18 123 147, 47), (s45Deg2 93 218 203 109, 126), (s45Deg2 33 2 75 262, 7),
      (s45Deg2 50 35 222 252, 208), (s45Deg2 59 100 157 149, 15), (s45Deg2 191 160 49 57, 233),
      (s45Deg2 259 179 262 234, 192), (s45Deg2 190 57 39 198, 0), (s45Deg2 157 177 235 53, 0),
      (s45Deg2 244 256 149 14, 236), (s45Deg2 106 137 237 101, 104), (s45Deg2 186 133 246 9, 114),
      (s45Deg2 100 136 197 7, 36), (s45Deg2 184 97 114 54, 150), (s45Deg2 60 212 197 236, 23),
      (s45Deg2 198 156 201 93, 84), (s45Deg2 16 234 186 251, 197), (s45Deg2 16 127 171 10, 107),
      (s45Deg2 140 26 107 133, 228), (s45Deg2 131 107 261 22, 244), (s45Deg2 199 258 6 11, 152),
      (s45Deg2 23 62 256 120, 230), (s45Deg2 152 236 114 218, 172), (s45Deg2 231 88 54 241, 97),
      (s45Deg2 6 198 135 63, 82), (s45Deg2 141 205 118 55, 162), (s45Deg2 181 122 27 129, 214),
      (s45Deg2 72 163 153 219, 213), (s45Deg2 7 139 228 16, 91), (s45Deg2 142 162 20 42, 193),
      (s45Deg2 198 40 261 105, 109), (s45Deg2 212 223 196 75, 107), (s45Deg2 67 246 18 149, 154),
      (s45Deg2 16 245 55 31, 126), (s45Deg2 59 237 81 228, 262), (s45Deg2 14 205 140 30, 49),
      (s45Deg2 65 260 25 59, 65), (s45Deg2 225 157 51 247, 110), (s45Deg2 94 143 83 182, 81),
      (s45Deg2 193 124 27 11, 240), (s45Deg2 86 179 2 84, 50), (s45Deg2 95 205 27 129, 139),
      (s45Deg2 29 221 79 23, 233), (s45Deg2 116 51 120 95, 65), (s45Deg2 217 171 108 259, 162),
      (s45Deg2 253 177 11 36, 223), (s45Deg2 232 181 164 50, 9), (s45Deg2 1 188 72 122, 239),
      (s45Deg2 19 186 124 229, 146), (s45Deg2 234 136 145 4, 55), (s45Deg2 99 108 240 197, 72),
      (s45Deg2 102 257 9 11, 48), (s45Deg2 7 253 87 49, 240), (s45Deg2 228 258 132 46, 38),
      (s45Deg2 19 54 128 123, 259), (s45Deg2 254 36 96 76, 252), (s45Deg2 192 248 7 206, 177),
      (s45Deg2 128 6 113 146, 123), (s45Deg2 176 193 116 142, 228), (s45Deg2 28 225 169 206, 35),
      (s45Deg2 94 220 166 144, 98), (s45Deg2 233 38 219 193, 101), (s45Deg2 93 148 217 40, 76),
      (s45Deg2 16 70 183 2, 75), (s45Deg2 257 196 121 115, 92), (s45Deg2 244 130 197 164, 114),
      (s45Deg2 6 65 24 30, 148), (s45Deg2 12 20 17 39, 110), (s45Deg2 125 220 234 253, 201),
      (s45Deg2 30 39 107 121, 155), (s45Deg2 200 20 194 24, 30), (s45Deg2 131 24 161 186, 0),
      (s45Deg2 40 70 191 103, 0), (s45Deg2 100 80 251 188, 184), (s45Deg2 260 120 60 51, 226),
      (s45Deg2 40 195 117 182, 230), (s45Deg2 81 236 162 201, 1), (s45Deg2 171 109 48 69, 108),
      (s45Deg2 193 0 242 258, 197), (s45Deg2 106 134 63 71, 246), (s45Deg2 4 81 78 48, 11),
      (s45Deg2 100 176 3 132, 43), (s45Deg2 87 74 260 24, 102), (s45Deg2 64 167 82 132, 21)]
  have hfc_chk : chkChainIn (s45Deg2 30 21 18 213) fullChain d_off = true := by decide +kernel
  have hfc_len : fullChain.length = 359 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 360 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      ((0 : ℤ) • g0 + (1 : ℤ) • g1) + (k : ℤ) • g2 ∧ sieve45BSTMem bstDgs (sieve45DivPack 263 dc) =
      true := by
    intro k hk; cases k with
    | zero =>
      exact ⟨d_off, hd_off.1, by
          simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero, zero_add], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ d_off = ((0 : ℤ) • g0 + (1 : ℤ) • g1) + ((0 : ℕ) : ℤ) • g2 := by
        simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero, zero_add]
      simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 30 21 18 213) g2 hvg2 rfl fullChain d_off
          ((0 : ℤ) • g0 + (1 : ℤ) • g1) 0 hfc_chk hd_off.1 h0z j hj
  let segs : List (Bool × ℕ × Sieve45YTree) := [(false, 132, [(false, 0), (false, 25), (false, 66),
      (false, 0), (false, 75)]), (true, 137, [(false, 16), (false, 0), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 0), (false, 0), (false, 89), (false, 0)]), (false, 147,
      [(false, 97), (false, 0), (false, 0)]), (true, 150, [(false, 59), (false, 38), (false, 109),
      (false, 0), (false, 0), (false, 0), (false, 24), (false, 0)]), (false, 158, [(false, 7)]),
      (true, 159, [(false, 99), (false, 81), (false, 0)]), (false, 162, [(false, 109), (false, 40),
      (false, 0), (false, 80)]), (true, 166, [(false, 19), (false, 103)]), (false, 168, [(false,
      115), (false, 0), (false, 102)]), (true, 171, [(false, 4), (false, 0), (false, 0), (false,
      66)]), (false, 175, [(false, 44), (false, 58), (false, 0), (false, 0)]), (true, 179, [(false,
      113), (false, 105), (false, 0)]), (false, 182, [(false, 95)]), (true, 183, [(false, 99),
      (false, 84), (false, 49), (false, 65), (false, 0), (false, 0), (false, 33), (false, 0),
      (false, 0), (false, 30), (false, 0), (false, 0), (false, 0), (false, 0)]), (false, 197,
      [(false, 91), (false, 4)]), (true, 199, [(false, 29), (false, 0), (false, 33), (false, 45)]),
      (false, 203, [(false, 51), (false, 62), (false, 0), (false, 71)]), (true, 207, [(false, 98),
      (false, 2), (false, 0), (false, 0), (false, 0), (false, 0), (false, 39), (false, 0)]),
      (false, 215, [(false, 63)]), (true, 216, [(false, 41), (false, 6), (false, 91), (false, 35),
      (false, 37), (false, 0), (false, 43)]), (false, 223, [(false, 13), (false, 0), (false, 0),
      (false, 0)]), (true, 227, [(false, 99), (false, 0), (false, 0)]), (false, 230, [(false, 27),
      (false, 107), (false, 0), (false, 71), (false, 0), (false, 108), (false, 33), (false, 71),
      (false, 24)]), (true, 239, [(false, 31), (false, 0), (false, 0), (false, 95), (false, 0),
      (false, 20), (false, 120)]), (false, 246, [(false, 103), (false, 127), (false, 0), (false,
      0), (false, 0), (false, 0)]), (true, 252, [(false, 16), (false, 131), (false, 69), (false,
      24), (false, 13), (false, 103)]), (false, 258, [(false, 7), (false, 0), (false, 0)]), (true,
      261, [(false, 5), (false, 5)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 263 27 158 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 263) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 132 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 263) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree
        263 27 158 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 263 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 263 27 158 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
    clear * -; intro xs; induction xs with
    | nil => intro pos hc _ hlo' hhi'; simp only [Nat.beq_eq] at hc; omega
    | cons hd tl ih =>
      intro pos hc ha hlo' hhi'
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc ha
      rcases hc with ⟨rfl, hctl⟩
      by_cases hlt : x.val < hd.2.1 + sieve45YTreeLen hd.2.2
      · exact ⟨hd, hlo', hlt, ha.1⟩
      · exact ih (hd.2.1 + sieve45YTreeLen hd.2.2) hctl ha.2 (Nat.le_of_not_lt hlt) hhi'
  rcases hfind_seg segs 132 hcov_segs hall_segs hlo hhi with ⟨⟨w_seg, cx_seg, yt_seg⟩, hcx0, hcx1,
      hyt_ok⟩
  rcases hComb.2.2.2.2.2.2.2.2.2 263 27 158 h2 valid toJ hM
      (by
          decide)
            (by
                decide) w_seg (if w_seg then bst else bstDgs) cx_seg yt_seg hyt_ok x y W hy hs hcx0
                  hcx1 hW with ⟨d, hvd, hjd, hmem⟩
  cases w_seg with
  | false =>
    rw [if_neg Bool.false_ne_true] at hmem
    rcases hex_in a2 ha2_lt with ⟨dc, hvdc, hjdc, hmem_dc⟩
    have ha0_eq : (a0 : ℤ) = (0 : ℤ) := by
      have hnn0 := Int.emod_nonneg (m 1) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a0]; rw [Int.toNat_of_nonneg hnn0]; exact hfix0
    have ha1_eq : (a1 : ℤ) = (1 : ℤ) := by
      have hnn1 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a1]; rw [Int.toNat_of_nonneg hnn1]; exact hfix1
    have hsub : (0 : ℤ) • g0 + (1 : ℤ) • g1 + (a2 : ℤ) • g2 = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 +
        (a2 : ℤ) • g2 := by rw [ha0_eq, ha1_eq]
    have hd_eq : dc = d := hM.2.2.2.2.2.1 dc d hvdc hvd (by rw [hjdc, hsub, ← hphi_m, hjd])
    rw [← hd_eq, hmem_dc] at hmem; cases hmem
  | true =>
    rw [if_pos rfl] at hmem
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 263 d) hmem with ⟨c0, c1, c2, hc0, hc1, hc2,
        hbit, dc, hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 263 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 + (a2 : ℤ) • g2 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 +
        (c2 : ℤ) • g2 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 a2 c0 c1 c2 ha0_lt ha1_lt ha2_lt hc0 hc1 hc2 hj_eq with ⟨heq0, heq1, heq2⟩
    have hcode : ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) +
        (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) *
        m 3) % (360 : ℤ)))).toNat) = (c0 * 2 + c1) * 360 + c2 := by
      have hnn0 := Int.emod_nonneg (m 1) (by omega : (2 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
      have hnn2 := Int.emod_nonneg ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 +
          (358 : ℤ) * m 3) (by omega : (360 : ℤ) ≠ 0)
      have h0 : (m 1) % (2 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : (m 0 + m 3) % (2 : ℤ) = (c1 : ℤ) := by
        rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      have h2 : ((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ) =
          (c2 : ℤ) := by rw [← heq2]; exact (Int.toNat_of_nonneg hnn2).symm
      rw [h0, h1, h2]; exact_mod_cast (rfl : (((c0 * 2 + c1) * 360 + c2 : ℕ) : ℤ).toNat =
          (c0 * 2 + c1) * 360 + c2)
    rw [hcode]; exact hbit

end SingmastersConjecture
