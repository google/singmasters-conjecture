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
# Mordell–Weil Sieve Stage 1 P2_263C10_1 (Pillar 6)

Proves `sieve45_stage1_p2_263_c10_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_263C10_1`). -/
theorem sieve45_stage1_p2_263_c10_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hfix0 : (m 1) % (2 : ℤ) = (1 : ℤ))
    (hfix1 : (m 0 + m 3) % (2 : ℤ) = (0 : ℤ)) :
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
      BinaryTree.node 2400411372 (BinaryTree.node 1401610401 (BinaryTree.node 840688032
      (BinaryTree.node 428029843 (BinaryTree.node 110582102 (BinaryTree.node 69612701
      (BinaryTree.node 29674969 (BinaryTree.node 91402 (BinaryTree.node 81136 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 50012798 (BinaryTree.node 29793149
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 83609748
      (BinaryTree.node 76305528 (BinaryTree.node 75975194 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 109169813 (BinaryTree.node 100225943 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 308858025 (BinaryTree.node 236948027
      (BinaryTree.node 182382103 (BinaryTree.node 147978765 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 305930194 (BinaryTree.node 260612521 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 345879933 (BinaryTree.node 341805904
      (BinaryTree.node 320031561 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 394116664 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 699636906
      (BinaryTree.node 586238458 (BinaryTree.node 540849167 (BinaryTree.node 489525003
      (BinaryTree.node 454561109 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 546522441 (BinaryTree.node 545712590 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 634850072 (BinaryTree.node 630158772 (BinaryTree.node
      617786439 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 675527617
      (BinaryTree.node 642035459 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 789301917 (BinaryTree.node 756797365 (BinaryTree.node 751308650
      (BinaryTree.node 705340537 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 781934686 (BinaryTree.node 771630463 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 837296154 (BinaryTree.node 820727420 (BinaryTree.node
      790971977 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 840044753
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 1134373134 (BinaryTree.node 960108139
      (BinaryTree.node 909258003 (BinaryTree.node 876302609 (BinaryTree.node 873970194
      (BinaryTree.node 846733772 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 889235920 (BinaryTree.node 879936335 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 946198039 (BinaryTree.node 931712361 (BinaryTree.node
      928270641 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 955526421
      (BinaryTree.node 949305778 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1028427391 (BinaryTree.node 986759696 (BinaryTree.node 976450598
      (BinaryTree.node 962337750 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1019647698 (BinaryTree.node 988383572 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1051787463 (BinaryTree.node 1044849582 (BinaryTree.node
      1042304433 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1125221026
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1268563332 (BinaryTree.node 1186510119
      (BinaryTree.node 1152119343 (BinaryTree.node 1144729987 (BinaryTree.node 1142460933
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1178722997
      (BinaryTree.node 1156080709 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1262812217 (BinaryTree.node 1224100358 (BinaryTree.node 1199947373
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1268288477
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1324125011 (BinaryTree.node 1308168950
      (BinaryTree.node 1303807254 (BinaryTree.node 1268989736 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1323604900 (BinaryTree.node 1320030779 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1387692600 (BinaryTree.node 1364225046
      (BinaryTree.node 1345513928 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1399308766 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      1876968556 (BinaryTree.node 1622274694 (BinaryTree.node 1489399528 (BinaryTree.node 1460640440
      (BinaryTree.node 1420908462 (BinaryTree.node 1406218882 (BinaryTree.node 1402925096
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1460543188
      (BinaryTree.node 1447420405 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1474627455 (BinaryTree.node 1471692882 (BinaryTree.node 1466567723
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1476865447
      (BinaryTree.node 1476110167 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1573110286 (BinaryTree.node 1528443515 (BinaryTree.node 1519231525
      (BinaryTree.node 1515135833 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1562330671 (BinaryTree.node 1534361757 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1583754855 (BinaryTree.node 1574026353 (BinaryTree.node
      1573291805 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1604743491
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1726454252 (BinaryTree.node 1691076679
      (BinaryTree.node 1667706966 (BinaryTree.node 1665326886 (BinaryTree.node 1659115778
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1683088384
      (BinaryTree.node 1680743978 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1701196546 (BinaryTree.node 1698533990 (BinaryTree.node 1696423745
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1702094023
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1795276765 (BinaryTree.node 1755294897
      (BinaryTree.node 1752514053 (BinaryTree.node 1740307922 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1787379600 (BinaryTree.node 1766352324 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1846040603 (BinaryTree.node 1842393030
      (BinaryTree.node 1815380249 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1866877295 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 2130328426
      (BinaryTree.node 2025977717 (BinaryTree.node 1954232028 (BinaryTree.node 1903626539
      (BinaryTree.node 1890805273 (BinaryTree.node 1877866604 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1930685622 (BinaryTree.node 1918865038 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1970265375 (BinaryTree.node 1966301623
      (BinaryTree.node 1964451425 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1995003468 (BinaryTree.node 1987080119 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 2080602292 (BinaryTree.node 2048834934 (BinaryTree.node
      2043284633 (BinaryTree.node 2040312861 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2080333984 (BinaryTree.node 2050097192 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2094025619 (BinaryTree.node 2088045926 (BinaryTree.node
      2085887106 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2101156570
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2252860975 (BinaryTree.node 2154379650
      (BinaryTree.node 2140786250 (BinaryTree.node 2137362926 (BinaryTree.node 2134715414
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2149888173
      (BinaryTree.node 2147780297 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2234266917 (BinaryTree.node 2192843245 (BinaryTree.node 2163764649
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2251400024
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2338528211 (BinaryTree.node 2269036715
      (BinaryTree.node 2265544837 (BinaryTree.node 2259206175 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2333390727 (BinaryTree.node 2327843861 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2380757578 (BinaryTree.node 2364474916
      (BinaryTree.node 2339790987 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2394170251 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      3399834126 (BinaryTree.node 2924946926 (BinaryTree.node 2672475048 (BinaryTree.node 2549872661
      (BinaryTree.node 2464277453 (BinaryTree.node 2421982302 (BinaryTree.node 2408557403
      (BinaryTree.node 2402348104 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2462911807 (BinaryTree.node 2438209070 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2533677309 (BinaryTree.node 2474897155 (BinaryTree.node
      2469376981 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2543490765
      (BinaryTree.node 2537240669 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 2652885141 (BinaryTree.node 2609932315 (BinaryTree.node 2568491525
      (BinaryTree.node 2551316808 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2648384648 (BinaryTree.node 2638955679 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2665399072 (BinaryTree.node 2661905496 (BinaryTree.node
      2654927405 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2668008404
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2776738043 (BinaryTree.node 2722360642
      (BinaryTree.node 2714717066 (BinaryTree.node 2708661353 (BinaryTree.node 2701543490
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2722213936
      (BinaryTree.node 2716846724 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2759460459 (BinaryTree.node 2753943720 (BinaryTree.node 2752715894
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2762437221
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2848448860 (BinaryTree.node 2832526129
      (BinaryTree.node 2815724739 (BinaryTree.node 2807739218 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2838332571 (BinaryTree.node 2836447643 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2899106787 (BinaryTree.node 2883910926
      (BinaryTree.node 2872075712 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2911878051 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 3180513926
      (BinaryTree.node 3076356456 (BinaryTree.node 3007532659 (BinaryTree.node 2956756405
      (BinaryTree.node 2935815021 (BinaryTree.node 2925847272 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2987379785 (BinaryTree.node 2960302408 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3047510155 (BinaryTree.node 3036433502
      (BinaryTree.node 3015406026 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3062404188 (BinaryTree.node 3050262831 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 3119728514 (BinaryTree.node 3104186408 (BinaryTree.node
      3101592120 (BinaryTree.node 3100691203 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3111669601 (BinaryTree.node 3106364641 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3137381544 (BinaryTree.node 3135058132 (BinaryTree.node
      3121949262 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3143620856
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3313386058 (BinaryTree.node 3240370611
      (BinaryTree.node 3228687171 (BinaryTree.node 3219048353 (BinaryTree.node 3197982237
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3229707836
      (BinaryTree.node 3229474341 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3283456039 (BinaryTree.node 3274269075 (BinaryTree.node 3268428587
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3287660627
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3342175578 (BinaryTree.node 3328079979
      (BinaryTree.node 3326657593 (BinaryTree.node 3325891155 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3336205793 (BinaryTree.node 3331093940 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3381849612 (BinaryTree.node 3355378101
      (BinaryTree.node 3342216664 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3396487688 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      3956018660 (BinaryTree.node 3668310280 (BinaryTree.node 3534124758 (BinaryTree.node 3478601023
      (BinaryTree.node 3415035990 (BinaryTree.node 3403411372 (BinaryTree.node 3401147853
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3457243498
      (BinaryTree.node 3438465018 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3494601040 (BinaryTree.node 3482668733 (BinaryTree.node 3479187616
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3533721134
      (BinaryTree.node 3498954638 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 3623985485 (BinaryTree.node 3578613118 (BinaryTree.node 3539994035
      (BinaryTree.node 3534403255 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3616278751 (BinaryTree.node 3602740095 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3658054771 (BinaryTree.node 3650641961 (BinaryTree.node
      3646718061 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3660350871
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3842657045 (BinaryTree.node 3783087586
      (BinaryTree.node 3757934438 (BinaryTree.node 3750900181 (BinaryTree.node 3677557126
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3774298353
      (BinaryTree.node 3760507795 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3826351736 (BinaryTree.node 3816048472 (BinaryTree.node 3814352236
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3840459840
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3893485339 (BinaryTree.node 3856552883
      (BinaryTree.node 3853435412 (BinaryTree.node 3847205635 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3874455027 (BinaryTree.node 3870979847 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3926378833 (BinaryTree.node 3922818983
      (BinaryTree.node 3913581276 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3928749910 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 4348222457
      (BinaryTree.node 4103166720 (BinaryTree.node 4013407345 (BinaryTree.node 3965395010
      (BinaryTree.node 3962748427 (BinaryTree.node 3962008326 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4011757293 (BinaryTree.node 3982027396 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4045921653 (BinaryTree.node 4031150419
      (BinaryTree.node 4020842280 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4097388297 (BinaryTree.node 4051499978 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 4216504254 (BinaryTree.node 4167864254 (BinaryTree.node
      4160662489 (BinaryTree.node 4127199055 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4184970107 (BinaryTree.node 4172579938 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4261864691 (BinaryTree.node 4257044454 (BinaryTree.node
      4256194249 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4313187323
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4654754129 (BinaryTree.node 4493859201
      (BinaryTree.node 4456870279 (BinaryTree.node 4408685424 (BinaryTree.node 4374674645
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4482760319
      (BinaryTree.node 4460958192 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4565820723 (BinaryTree.node 4542173621 (BinaryTree.node 4496879904
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4620403481
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4726760416 (BinaryTree.node 4702454527
      (BinaryTree.node 4693552795 (BinaryTree.node 4692198324 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4726399060 (BinaryTree.node 4719177790 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4772988155 (BinaryTree.node 4752674770
      (BinaryTree.node 4733125019 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4773008313 (BinaryTree.nil) (BinaryTree.nil))))))))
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
  let d_off : Sieve45Div := s45Deg2 131 45 0 0
  have hd_off : valid d_off ∧ toJ d_off = (1 : ℤ) • g0 + (0 : ℤ) • g1 := ⟨hvg0, by
      simp only [d_off, zero_zsmul, add_zero, one_zsmul]; rfl⟩
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 263 d_off) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 2 107 211 172, 114), (s45Deg2 31 209 89 84,
      259), (s45Deg2 186 63 72 234, 213), (s45Deg2 254 153 230 157, 208), (s45Deg2 236 99 34 8,
      219), (s45Deg2 189 13 134 83, 10), (s45Deg2 36 225 120 200, 42), (s45Deg2 229 13 49 206, 97),
      (s45Deg2 60 155 135 146, 221), (s45Deg2 37 76 167 170, 44), (s45Deg2 152 5 98 262, 217),
      (s45Deg2 115 105 86 54, 52), (s45Deg2 45 134 261 211, 74), (s45Deg2 221 205 45 89, 34),
      (s45Deg2 95 69 199 123, 220), (s45Deg2 21 237 127 96, 85), (s45Deg2 111 170 238 71, 57),
      (s45Deg2 11 137 121 217, 89), (s45Deg2 143 31 214 139, 61), (s45Deg2 235 222 235 52, 22),
      (s45Deg2 86 258 96 114, 241), (s45Deg2 31 157 204 114, 201), (s45Deg2 139 183 176 167, 20),
      (s45Deg2 246 89 159 131, 233), (s45Deg2 6 131 241 155, 29), (s45Deg2 134 214 45 46, 186),
      (s45Deg2 65 213 65 191, 250), (s45Deg2 205 181 138 158, 155), (s45Deg2 57 159 206 18, 174),
      (s45Deg2 90 80 1 258, 15), (s45Deg2 153 75 253 215, 220), (s45Deg2 101 60 89 168, 261),
      (s45Deg2 69 190 244 257, 210), (s45Deg2 125 37 132 148, 109), (s45Deg2 18 200 258 253, 178),
      (s45Deg2 158 159 111 118, 135), (s45Deg2 47 92 61 225, 43), (s45Deg2 177 246 213 16, 96),
      (s45Deg2 149 257 218 160, 255), (s45Deg2 80 98 126 211, 0), (s45Deg2 239 153 177 200, 0),
      (s45Deg2 177 42 101 135, 90), (s45Deg2 178 101 173 114, 74), (s45Deg2 2 76 16 145, 173),
      (s45Deg2 42 86 6 51, 255), (s45Deg2 216 132 2 19, 131), (s45Deg2 170 75 241 76, 164),
      (s45Deg2 114 150 14 132, 28), (s45Deg2 167 224 147 79, 167), (s45Deg2 195 176 46 118, 51),
      (s45Deg2 124 18 3 189, 166), (s45Deg2 245 191 97 262, 19), (s45Deg2 102 199 147 93, 250),
      (s45Deg2 176 21 178 117, 25), (s45Deg2 61 0 133 5, 180), (s45Deg2 189 100 168 104, 127),
      (s45Deg2 97 234 144 225, 138), (s45Deg2 144 22 56 51, 60), (s45Deg2 242 199 140 124, 70),
      (s45Deg2 173 5 17 160, 8), (s45Deg2 83 206 206 198, 253), (s45Deg2 7 58 198 69, 31),
      (s45Deg2 102 53 121 172, 7), (s45Deg2 240 231 176 53, 100), (s45Deg2 24 69 253 233, 155),
      (s45Deg2 104 205 198 170, 218), (s45Deg2 141 13 11 198, 135), (s45Deg2 213 145 2 234, 31),
      (s45Deg2 17 168 5 13, 188), (s45Deg2 7 1 111 107, 118), (s45Deg2 190 250 187 206, 132),
      (s45Deg2 135 118 174 109, 240), (s45Deg2 219 247 236 94, 164), (s45Deg2 235 45 125 240, 164),
      (s45Deg2 19 200 35 182, 81), (s45Deg2 157 64 235 34, 135), (s45Deg2 39 151 189 183, 130),
      (s45Deg2 10 212 154 17, 59), (s45Deg2 21 2 219 215, 172), (s45Deg2 72 86 208 175, 126),
      (s45Deg2 93 252 82 151, 30), (s45Deg2 255 54 101 43, 189), (s45Deg2 218 5 170 201, 257),
      (s45Deg2 231 243 77 41, 210), (s45Deg2 136 73 106 222, 103), (s45Deg2 187 236 59 109, 30),
      (s45Deg2 116 104 251 207, 136), (s45Deg2 151 233 14 87, 41), (s45Deg2 1 52 247 145, 54),
      (s45Deg2 30 163 137 177, 33), (s45Deg2 38 27 93 114, 257), (s45Deg2 224 49 78 77, 237),
      (s45Deg2 180 183 6 221, 126), (s45Deg2 85 67 96 111, 219), (s45Deg2 34 201 179 249, 169),
      (s45Deg2 191 13 196 2, 6), (s45Deg2 33 177 161 80, 54), (s45Deg2 241 6 7 134, 186),
      (s45Deg2 200 119 257 49, 55), (s45Deg2 85 211 79 108, 43), (s45Deg2 19 63 137 86, 210),
      (s45Deg2 6 64 72 139, 103), (s45Deg2 19 109 216 3, 76), (s45Deg2 207 221 124 101, 50),
      (s45Deg2 158 259 135 92, 87), (s45Deg2 21 234 237 146, 79), (s45Deg2 114 36 116 191, 153),
      (s45Deg2 23 123 180 151, 27), (s45Deg2 117 231 90 242, 73), (s45Deg2 52 253 205 160, 113),
      (s45Deg2 148 20 6 46, 110), (s45Deg2 1 243 201 209, 168), (s45Deg2 156 12 235 148, 133),
      (s45Deg2 189 14 192 69, 162), (s45Deg2 34 191 108 42, 253), (s45Deg2 227 144 12 230, 195),
      (s45Deg2 235 186 100 151, 211), (s45Deg2 151 132 40 112, 212), (s45Deg2 13 197 258 107, 114),
      (s45Deg2 39 200 65 98, 210), (s45Deg2 91 125 12 171, 82), (s45Deg2 48 166 36 81, 257),
      (s45Deg2 32 161 176 91, 22), (s45Deg2 3 181 141 120, 173), (s45Deg2 123 148 214 122, 12),
      (s45Deg2 128 53 55 199, 203), (s45Deg2 148 118 205 231, 62), (s45Deg2 169 82 90 117, 138),
      (s45Deg2 209 60 25 237, 47), (s45Deg2 78 61 259 179, 53), (s45Deg2 44 260 33 215, 221),
      (s45Deg2 22 166 194 135, 80), (s45Deg2 244 257 75 80, 104), (s45Deg2 241 249 209 62, 13),
      (s45Deg2 61 196 5 239, 61), (s45Deg2 81 101 220 123, 98), (s45Deg2 2 93 138 220, 139),
      (s45Deg2 247 185 40 202, 158), (s45Deg2 121 33 187 228, 199), (s45Deg2 64 238 143 128, 116),
      (s45Deg2 131 198 21 201, 77), (s45Deg2 130 151 207 99, 230), (s45Deg2 151 141 234 218, 18),
      (s45Deg2 16 105 45 4, 3), (s45Deg2 111 202 235 80, 170), (s45Deg2 7 155 88 192, 253),
      (s45Deg2 188 91 190 187, 4), (s45Deg2 206 203 108 259, 70), (s45Deg2 251 110 167 34, 202),
      (s45Deg2 198 22 100 161, 141), (s45Deg2 176 115 216 211, 131), (s45Deg2 250 149 30 77, 127),
      (s45Deg2 210 39 32 178, 189), (s45Deg2 169 21 188 69, 138), (s45Deg2 29 148 252 186, 167),
      (s45Deg2 103 245 84 165, 158), (s45Deg2 225 86 206 72, 233), (s45Deg2 181 28 191 162, 180),
      (s45Deg2 202 147 27 78, 186), (s45Deg2 80 86 139 56, 91), (s45Deg2 130 51 15 81, 193),
      (s45Deg2 255 144 216 182, 257), (s45Deg2 139 200 239 166, 120), (s45Deg2 115 30 208 217, 78),
      (s45Deg2 75 161 203 52, 83), (s45Deg2 139 142 96 48, 91), (s45Deg2 244 205 134 93, 34),
      (s45Deg2 141 146 252 73, 241), (s45Deg2 18 88 229 226, 122), (s45Deg2 196 220 189 180, 58),
      (s45Deg2 95 239 155 194, 220), (s45Deg2 258 62 188 196, 138), (s45Deg2 47 113 35 133, 222),
      (s45Deg2 244 261 123 86, 215), (s45Deg2 134 24 161 171, 197), (s45Deg2 89 115 252 127, 230),
      (s45Deg2 22 46 50 4, 254), (s45Deg2 25 197 150 206, 73), (s45Deg2 29 70 7 247, 202),
      (s45Deg2 140 84 0 0, 69), (s45Deg2 29 70 256 16, 249), (s45Deg2 25 197 113 57, 247),
      (s45Deg2 22 46 213 259, 228), (s45Deg2 89 115 11 136, 47), (s45Deg2 134 24 102 92, 247),
      (s45Deg2 244 261 140 177, 180), (s45Deg2 47 113 228 130, 115), (s45Deg2 258 62 75 67, 181),
      (s45Deg2 95 239 108 69, 156), (s45Deg2 196 220 74 83, 227), (s45Deg2 18 88 34 37, 65),
      (s45Deg2 141 146 11 190, 133), (s45Deg2 244 205 129 170, 45), (s45Deg2 139 142 167 215, 143),
      (s45Deg2 75 161 60 211, 57), (s45Deg2 115 30 55 46, 205), (s45Deg2 139 200 24 97, 181),
      (s45Deg2 255 144 47 81, 211), (s45Deg2 130 51 248 182, 42), (s45Deg2 80 86 124 207, 40),
      (s45Deg2 202 147 236 185, 125), (s45Deg2 181 28 72 101, 147), (s45Deg2 225 86 57 191, 113),
      (s45Deg2 103 245 179 98, 33), (s45Deg2 29 148 11 77, 42), (s45Deg2 169 21 75 194, 255),
      (s45Deg2 210 39 231 85, 186), (s45Deg2 250 149 233 186, 164), (s45Deg2 176 115 47 52, 19),
      (s45Deg2 198 22 163 102, 199), (s45Deg2 251 110 96 229, 189), (s45Deg2 206 203 155 4, 82),
      (s45Deg2 188 91 73 76, 243), (s45Deg2 7 155 175 71, 36), (s45Deg2 111 202 28 183, 11),
      (s45Deg2 16 105 218 259, 238), (s45Deg2 151 141 29 45, 51), (s45Deg2 130 151 56 164, 243),
      (s45Deg2 131 198 242 62, 154), (s45Deg2 64 238 120 135, 53), (s45Deg2 121 33 76 35, 126),
      (s45Deg2 247 185 223 61, 163), (s45Deg2 2 93 125 43, 126), (s45Deg2 81 101 43 140, 79),
      (s45Deg2 61 196 258 24, 22), (s45Deg2 241 249 54 201, 2), (s45Deg2 244 257 188 183, 200),
      (s45Deg2 22 166 69 128, 244), (s45Deg2 44 260 230 48, 257), (s45Deg2 78 61 4 84, 96),
      (s45Deg2 209 60 238 26, 229), (s45Deg2 169 82 173 146, 7), (s45Deg2 148 118 58 32, 223),
      (s45Deg2 128 53 208 64, 176), (s45Deg2 123 148 49 141, 4), (s45Deg2 3 181 122 143, 192),
      (s45Deg2 32 161 87 172, 136), (s45Deg2 48 166 227 182, 22), (s45Deg2 91 125 251 92, 106),
      (s45Deg2 39 200 198 165, 123), (s45Deg2 13 197 5 156, 222), (s45Deg2 151 132 223 151, 219),
      (s45Deg2 235 186 163 112, 40), (s45Deg2 227 144 251 33, 159), (s45Deg2 34 191 155 221, 213),
      (s45Deg2 189 14 71 194, 169), (s45Deg2 156 12 28 115, 207), (s45Deg2 1 243 62 54, 72),
      (s45Deg2 148 20 257 217, 125), (s45Deg2 52 253 58 103, 167), (s45Deg2 117 231 173 21, 257),
      (s45Deg2 23 123 83 112, 214), (s45Deg2 114 36 147 72, 50), (s45Deg2 21 234 26 117, 68),
      (s45Deg2 158 259 128 171, 57), (s45Deg2 207 221 139 162, 87), (s45Deg2 19 109 47 260, 2),
      (s45Deg2 6 64 191 124, 20), (s45Deg2 19 63 126 177, 17), (s45Deg2 85 211 184 155, 26),
      (s45Deg2 200 119 6 214, 105), (s45Deg2 241 6 256 129, 197), (s45Deg2 33 177 102 183, 184),
      (s45Deg2 191 13 67 261, 173), (s45Deg2 34 201 84 14, 61), (s45Deg2 85 67 167 152, 151),
      (s45Deg2 180 183 257 42, 63), (s45Deg2 224 49 185 186, 212), (s45Deg2 38 27 170 149, 141),
      (s45Deg2 30 163 126 86, 15), (s45Deg2 1 52 16 118, 8), (s45Deg2 151 233 249 176, 8),
      (s45Deg2 116 104 12 56, 229), (s45Deg2 187 236 204 154, 104), (s45Deg2 136 73 157 41, 240),
      (s45Deg2 231 243 186 222, 190), (s45Deg2 218 5 93 62, 128), (s45Deg2 255 54 162 220, 65),
      (s45Deg2 93 252 181 112, 199), (s45Deg2 72 86 55 88, 211), (s45Deg2 21 2 44 48, 139),
      (s45Deg2 10 212 109 246, 223), (s45Deg2 39 151 74 80, 113), (s45Deg2 157 64 28 229, 123),
      (s45Deg2 19 200 228 81, 163), (s45Deg2 235 45 138 23, 140), (s45Deg2 219 247 27 169, 247),
      (s45Deg2 135 118 89 154, 85), (s45Deg2 190 250 76 57, 134), (s45Deg2 7 1 152 156, 198),
      (s45Deg2 17 168 258 250, 41), (s45Deg2 213 145 261 29, 261), (s45Deg2 141 13 252 65, 121),
      (s45Deg2 104 205 65 93, 199), (s45Deg2 24 69 10 30, 192), (s45Deg2 240 231 87 210, 245),
      (s45Deg2 102 53 142 91, 49), (s45Deg2 7 58 65 194, 213), (s45Deg2 83 206 57 65, 18),
      (s45Deg2 173 5 246 103, 117), (s45Deg2 242 199 123 139, 243), (s45Deg2 144 22 207 212, 121),
      (s45Deg2 97 234 119 38, 168), (s45Deg2 189 100 95 159, 156), (s45Deg2 61 0 130 258, 193),
      (s45Deg2 176 21 85 146, 261), (s45Deg2 102 199 116 170, 148), (s45Deg2 245 191 166 1, 182),
      (s45Deg2 124 18 260 74, 154), (s45Deg2 195 176 217 145, 210), (s45Deg2 167 224 116 184, 122),
      (s45Deg2 114 150 249 131, 259), (s45Deg2 170 75 22 187, 42), (s45Deg2 216 132 261 244, 260),
      (s45Deg2 42 86 257 212, 171), (s45Deg2 2 76 247 118, 191), (s45Deg2 178 101 90 149, 244),
      (s45Deg2 177 42 162 128, 16), (s45Deg2 239 153 86 63, 79), (s45Deg2 80 98 137 52, 9),
      (s45Deg2 149 257 45 103, 0), (s45Deg2 177 246 50 247, 0), (s45Deg2 47 92 202 38, 98),
      (s45Deg2 158 159 152 145, 4), (s45Deg2 18 200 5 10, 215), (s45Deg2 125 37 131 115, 117),
      (s45Deg2 69 190 19 6, 43), (s45Deg2 101 60 174 95, 51), (s45Deg2 153 75 10 48, 164),
      (s45Deg2 90 80 262 5, 197), (s45Deg2 57 159 57 245, 118), (s45Deg2 205 181 125 105, 123),
      (s45Deg2 65 213 198 72, 59), (s45Deg2 134 214 218 217, 217), (s45Deg2 6 131 22 108, 166),
      (s45Deg2 246 89 104 132, 85), (s45Deg2 139 183 87 96, 145), (s45Deg2 31 157 59 149, 215),
      (s45Deg2 86 258 167 149, 160), (s45Deg2 235 222 28 211, 213), (s45Deg2 143 31 49 124, 102),
      (s45Deg2 11 137 142 46, 13), (s45Deg2 111 170 25 192, 89), (s45Deg2 21 237 136 167, 238),
      (s45Deg2 95 69 64 140, 28), (s45Deg2 221 205 218 174, 134), (s45Deg2 45 134 2 52, 192),
      (s45Deg2 115 105 177 209, 64), (s45Deg2 152 5 165 1, 51), (s45Deg2 37 76 96 93, 55),
      (s45Deg2 60 155 128 117, 89), (s45Deg2 229 13 214 57, 208), (s45Deg2 36 225 143 63, 94),
      (s45Deg2 189 13 129 180, 182), (s45Deg2 236 99 229 255, 158), (s45Deg2 254 153 33 106, 59),
      (s45Deg2 186 63 191 29, 69), (s45Deg2 31 209 174 179, 238), (s45Deg2 2 107 52 91, 90)]
  have hfc_chk : chkChainIn (s45Deg2 30 21 18 213) fullChain d_off = true := by decide +kernel
  have hfc_len : fullChain.length = 359 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 360 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      ((1 : ℤ) • g0 + (0 : ℤ) • g1) + (k : ℤ) • g2 ∧ sieve45BSTMem bstDgs (sieve45DivPack 263 dc) =
      true := by
    intro k hk; cases k with
    | zero =>
      exact ⟨d_off, hd_off.1, by
          simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ d_off = ((1 : ℤ) • g0 + (0 : ℤ) • g1) + ((0 : ℕ) : ℤ) • g2 := by
        simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero]
      simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 30 21 18 213) g2 hvg2 rfl fullChain d_off
          ((1 : ℤ) • g0 + (0 : ℤ) • g1) 0 hfc_chk hd_off.1 h0z j hj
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
    have ha0_eq : (a0 : ℤ) = (1 : ℤ) := by
      have hnn0 := Int.emod_nonneg (m 1) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a0]; rw [Int.toNat_of_nonneg hnn0]; exact hfix0
    have ha1_eq : (a1 : ℤ) = (0 : ℤ) := by
      have hnn1 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a1]; rw [Int.toNat_of_nonneg hnn1]; exact hfix1
    have hsub : (1 : ℤ) • g0 + (0 : ℤ) • g1 + (a2 : ℤ) • g2 = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 +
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
