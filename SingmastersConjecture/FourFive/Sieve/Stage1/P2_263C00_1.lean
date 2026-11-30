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
# Mordell–Weil Sieve Stage 1 P2_263C00_1 (Pillar 6)

Proves `sieve45_stage1_p2_263_c00_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_263C00_1`). -/
theorem sieve45_stage1_p2_263_c00_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
      BinaryTree.node 2369417432 (BinaryTree.node 1149307844 (BinaryTree.node 625306459
      (BinaryTree.node 258678988 (BinaryTree.node 82016521 (BinaryTree.node 57085 (BinaryTree.node
      12112 (BinaryTree.node 9 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 50734 (BinaryTree.node 18911 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 47974963 (BinaryTree.node 35508886
      (BinaryTree.node 34801376 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 79262234 (BinaryTree.node 53945839 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 127666263 (BinaryTree.node 107775007 (BinaryTree.node
      107488707 (BinaryTree.node 96836809 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 112717534 (BinaryTree.node 111598121 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 160959037 (BinaryTree.node 160746815 (BinaryTree.node
      148755920 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 184945000
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 485667082 (BinaryTree.node 417399651
      (BinaryTree.node 381934936 (BinaryTree.node 356524720 (BinaryTree.node 264313130
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 395188566
      (BinaryTree.node 388757375 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 444662190 (BinaryTree.node 427477447 (BinaryTree.node 420924938
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 478221677
      (BinaryTree.node 450429037 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 599176911 (BinaryTree.node 518444186 (BinaryTree.node 514284559
      (BinaryTree.node 505960561 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 557921096 (BinaryTree.node 522281674 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 614113989 (BinaryTree.node 611006367 (BinaryTree.node
      608751785 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 619358559
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 828686629 (BinaryTree.node 689930803
      (BinaryTree.node 658163347 (BinaryTree.node 637404658 (BinaryTree.node 634309787
      (BinaryTree.node 632241687 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 651405622 (BinaryTree.node 648017333 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 678687346 (BinaryTree.node 668264051 (BinaryTree.node
      663301799 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 683982480
      (BinaryTree.node 680498672 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 753006910 (BinaryTree.node 716591348 (BinaryTree.node 709623709
      (BinaryTree.node 700433152 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 751404474 (BinaryTree.node 717120087 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 786808230 (BinaryTree.node 781030106 (BinaryTree.node
      778603912 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 791626669
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 961015484 (BinaryTree.node 912954652
      (BinaryTree.node 864201842 (BinaryTree.node 856867508 (BinaryTree.node 831727261
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 903465577
      (BinaryTree.node 903068687 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 937651081 (BinaryTree.node 926593478 (BinaryTree.node 916348116
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 942792343
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1056822495 (BinaryTree.node 991289267
      (BinaryTree.node 973189494 (BinaryTree.node 962976936 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1030461396 (BinaryTree.node 1025670066 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1123672384 (BinaryTree.node 1093054009
      (BinaryTree.node 1069018533 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1146959904 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      1833872188 (BinaryTree.node 1493198561 (BinaryTree.node 1305251692 (BinaryTree.node 1258918281
      (BinaryTree.node 1219982377 (BinaryTree.node 1208406258 (BinaryTree.node 1166579870
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1245316898
      (BinaryTree.node 1232202178 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1282285584 (BinaryTree.node 1280596973 (BinaryTree.node 1267775299
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1302845230
      (BinaryTree.node 1295812652 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1441609597 (BinaryTree.node 1381549456 (BinaryTree.node 1321920957
      (BinaryTree.node 1314136797 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1417875387 (BinaryTree.node 1392533556 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1472475798 (BinaryTree.node 1447038409 (BinaryTree.node
      1445553148 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1479451441
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1687351830 (BinaryTree.node 1580846127
      (BinaryTree.node 1516548475 (BinaryTree.node 1515825290 (BinaryTree.node 1510962407
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1547995034
      (BinaryTree.node 1538938102 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1665136198 (BinaryTree.node 1650143840 (BinaryTree.node 1609856682
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1683071899
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1760756750 (BinaryTree.node 1732010224
      (BinaryTree.node 1729244898 (BinaryTree.node 1726725363 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1752190393 (BinaryTree.node 1746821507 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1831360258 (BinaryTree.node 1793135550
      (BinaryTree.node 1770653453 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1833174831 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 2136045979
      (BinaryTree.node 2001423940 (BinaryTree.node 1898895039 (BinaryTree.node 1865454852
      (BinaryTree.node 1857966250 (BinaryTree.node 1837992701 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1879808765 (BinaryTree.node 1866993139 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1939550051 (BinaryTree.node 1914246521
      (BinaryTree.node 1909586103 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1990989407 (BinaryTree.node 1990886529 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 2074549074 (BinaryTree.node 2011357907 (BinaryTree.node
      2004821238 (BinaryTree.node 2003567956 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2029491036 (BinaryTree.node 2013301740 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2118293755 (BinaryTree.node 2091331617 (BinaryTree.node
      2075743814 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2124673200
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2210886485 (BinaryTree.node 2179474582
      (BinaryTree.node 2148018145 (BinaryTree.node 2142553703 (BinaryTree.node 2142508956
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2170422831
      (BinaryTree.node 2162059152 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2196164632 (BinaryTree.node 2190483989 (BinaryTree.node 2186709312
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2197752622
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2290954705 (BinaryTree.node 2277359659
      (BinaryTree.node 2219417338 (BinaryTree.node 2211589895 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2290664053 (BinaryTree.node 2279755555 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2348222376 (BinaryTree.node 2330653667
      (BinaryTree.node 2302171962 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2367499616 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      3557498230 (BinaryTree.node 2922877285 (BinaryTree.node 2640708632 (BinaryTree.node 2522953759
      (BinaryTree.node 2435285236 (BinaryTree.node 2421867100 (BinaryTree.node 2380919052
      (BinaryTree.node 2378333453 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2433329588 (BinaryTree.node 2424400007 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2500548654 (BinaryTree.node 2472035103 (BinaryTree.node
      2454465960 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2512143191
      (BinaryTree.node 2511742153 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 2606613478 (BinaryTree.node 2591189367 (BinaryTree.node 2583384616
      (BinaryTree.node 2525399693 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2605019694 (BinaryTree.node 2591869337 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2623262886 (BinaryTree.node 2615972126 (BinaryTree.node
      2612276551 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2632333413
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2789516258 (BinaryTree.node 2684511189
      (BinaryTree.node 2660308090 (BinaryTree.node 2660214499 (BinaryTree.node 2654750239
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2678025200
      (BinaryTree.node 2666710547 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2728196124 (BinaryTree.node 2727039118 (BinaryTree.node 2711362533
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2773196124
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2811922559 (BinaryTree.node 2799149794
      (BinaryTree.node 2797912992 (BinaryTree.node 2791445889 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2811748761 (BinaryTree.node 2801294256 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2893169283 (BinaryTree.node 2888561055
      (BinaryTree.node 2863232877 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2903920609 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 3263874624
      (BinaryTree.node 3055914001 (BinaryTree.node 2969621501 (BinaryTree.node 2944749578
      (BinaryTree.node 2937297676 (BinaryTree.node 2935792527 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2968935478 (BinaryTree.node 2964755711 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3032157675 (BinaryTree.node 3009679922
      (BinaryTree.node 2971403716 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3050492523 (BinaryTree.node 3042043306 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 3137605870 (BinaryTree.node 3076074215 (BinaryTree.node
      3073475244 (BinaryTree.node 3070707050 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3119712029 (BinaryTree.node 3115415004 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3221949821 (BinaryTree.node 3192858416 (BinaryTree.node
      3152632858 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3254809278
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3410193286 (BinaryTree.node 3330216800
      (BinaryTree.node 3291787481 (BinaryTree.node 3286966704 (BinaryTree.node 3286168171
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3323358643
      (BinaryTree.node 3309576501 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3361187685 (BinaryTree.node 3357245970 (BinaryTree.node 3355687795
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3384903409
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3506868906 (BinaryTree.node 3488671819
      (BinaryTree.node 3480823785 (BinaryTree.node 3421204928 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3499929346 (BinaryTree.node 3497493978 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3534996781 (BinaryTree.node 3522087587
      (BinaryTree.node 3520456086 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3543847027 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      4151357022 (BinaryTree.node 3899746443 (BinaryTree.node 3777074548 (BinaryTree.node 3655857872
      (BinaryTree.node 3594321744 (BinaryTree.node 3582795417 (BinaryTree.node 3570529392
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3653502320
      (BinaryTree.node 3636189846 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3733685089 (BinaryTree.node 3709717279 (BinaryTree.node 3679051920
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3772320556
      (BinaryTree.node 3745974877 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 3865159837 (BinaryTree.node 3839715646 (BinaryTree.node 3829592518
      (BinaryTree.node 3811447735 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3859925749 (BinaryTree.node 3841765996 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3889850074 (BinaryTree.node 3886464976 (BinaryTree.node
      3876097976 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3899313305
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4085650387 (BinaryTree.node 4015893826
      (BinaryTree.node 3971031495 (BinaryTree.node 3945816710 (BinaryTree.node 3938487216
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4011166943
      (BinaryTree.node 3974077735 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4049739788 (BinaryTree.node 4024151730 (BinaryTree.node 4021736094
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4051319126
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4122209774 (BinaryTree.node 4102302910
      (BinaryTree.node 4093094513 (BinaryTree.node 4086090014 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4118776682 (BinaryTree.node 4112827937 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4139459063 (BinaryTree.node 4134460979
      (BinaryTree.node 4123995236 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4144557623 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 4407543918
      (BinaryTree.node 4280510120 (BinaryTree.node 4183360453 (BinaryTree.node 4168430673
      (BinaryTree.node 4165300334 (BinaryTree.node 4154747295 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4177411285 (BinaryTree.node 4170512713 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4194057731 (BinaryTree.node 4191747159
      (BinaryTree.node 4188629571 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4244767134 (BinaryTree.node 4203573501 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 4352252327 (BinaryTree.node 4296836775 (BinaryTree.node
      4288421875 (BinaryTree.node 4284281222 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4324571429 (BinaryTree.node 4317076330 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4381818554 (BinaryTree.node 4375228953 (BinaryTree.node
      4358105872 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4385348505
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4690045278 (BinaryTree.node 4617847872
      (BinaryTree.node 4446211014 (BinaryTree.node 4420851184 (BinaryTree.node 4413978161
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4544113552
      (BinaryTree.node 4538403978 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4654009566 (BinaryTree.node 4642067987 (BinaryTree.node 4641726857
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4675112999
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4723545570 (BinaryTree.node 4695191801
      (BinaryTree.node 4694924749 (BinaryTree.node 4691139273 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4720766337 (BinaryTree.node 4705843955 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4767221838 (BinaryTree.node 4754787075
      (BinaryTree.node 4748860883 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4767897708 (BinaryTree.nil) (BinaryTree.nil))))))))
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
  let d_off : Sieve45Div := s45Zero
  have hd_off : valid d_off ∧ toJ d_off = (0 : ℤ) • g0 + (0 : ℤ) • g1 := ⟨hM.1, by
      simp only [d_off, hM.2.1, zero_zsmul, add_zero]⟩
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 263 d_off) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 30 21 18 213, 0), (s45Deg2 76 123 9 114, 0),
      (s45Deg2 65 4 80 37, 6), (s45Deg2 60 160 162 35, 85), (s45Deg2 198 140 16 188, 221),
      (s45Deg2 5 195 102 157, 58), (s45Deg2 60 82 79 41, 9), (s45Deg2 149 245 120 33, 140),
      (s45Deg2 206 140 66 229, 240), (s45Deg2 156 108 211 119, 53), (s45Deg2 173 142 9 159, 236),
      (s45Deg2 18 55 83 125, 3), (s45Deg2 84 34 55 147, 108), (s45Deg2 191 159 119 218, 23),
      (s45Deg2 38 143 54 221, 102), (s45Deg2 28 71 35 110, 256), (s45Deg2 3 16 233 135, 122),
      (s45Deg2 226 185 189 120, 85), (s45Deg2 76 23 247 80, 258), (s45Deg2 80 155 97 261, 48),
      (s45Deg2 70 192 47 211, 22), (s45Deg2 37 179 161 71, 95), (s45Deg2 259 14 88 233, 102),
      (s45Deg2 52 150 215 138, 105), (s45Deg2 61 248 141 51, 24), (s45Deg2 59 200 99 161, 152),
      (s45Deg2 172 75 249 168, 65), (s45Deg2 67 212 84 83, 258), (s45Deg2 57 163 244 42, 139),
      (s45Deg2 89 117 124 172, 73), (s45Deg2 128 143 124 142, 181), (s45Deg2 31 99 74 242, 231),
      (s45Deg2 18 153 143 227, 225), (s45Deg2 235 119 182 26, 183), (s45Deg2 186 107 128 54, 99),
      (s45Deg2 76 144 183 144, 242), (s45Deg2 120 152 156 143, 161), (s45Deg2 79 2 60 71, 191),
      (s45Deg2 175 85 130 28, 237), (s45Deg2 102 31 18 138, 112), (s45Deg2 242 196 128 171, 185),
      (s45Deg2 65 241 23 138, 193), (s45Deg2 153 116 136 193, 123), (s45Deg2 234 172 21 60, 133),
      (s45Deg2 199 71 216 51, 178), (s45Deg2 110 53 157 226, 17), (s45Deg2 250 12 147 111, 241),
      (s45Deg2 176 251 155 84, 106), (s45Deg2 119 67 229 161, 56), (s45Deg2 62 256 145 195, 202),
      (s45Deg2 2 69 95 83, 253), (s45Deg2 60 77 46 36, 162), (s45Deg2 13 242 211 100, 251),
      (s45Deg2 50 231 1 142, 6), (s45Deg2 81 222 200 184, 150), (s45Deg2 111 164 197 92, 255),
      (s45Deg2 1 72 1 39, 19), (s45Deg2 156 49 193 235, 147), (s45Deg2 233 69 138 14, 136),
      (s45Deg2 163 35 24 262, 63), (s45Deg2 73 193 129 53, 244), (s45Deg2 234 256 148 98, 216),
      (s45Deg2 100 97 192 67, 67), (s45Deg2 97 167 19 118, 155), (s45Deg2 32 139 153 33, 187),
      (s45Deg2 25 71 97 34, 101), (s45Deg2 13 188 3 7, 25), (s45Deg2 17 149 75 218, 226),
      (s45Deg2 230 211 78 235, 177), (s45Deg2 17 66 134 175, 51), (s45Deg2 236 36 242 5, 143),
      (s45Deg2 103 88 120 187, 153), (s45Deg2 210 225 143 184, 62), (s45Deg2 226 161 218 255, 160),
      (s45Deg2 177 226 240 94, 163), (s45Deg2 170 246 84 81, 13), (s45Deg2 78 105 107 244, 47),
      (s45Deg2 233 194 131 259, 237), (s45Deg2 242 104 167 242, 35), (s45Deg2 199 166 115 24, 216),
      (s45Deg2 240 128 247 22, 59), (s45Deg2 90 171 154 224, 114), (s45Deg2 111 122 89 191, 137),
      (s45Deg2 243 213 42 10, 206), (s45Deg2 132 220 201 100, 79), (s45Deg2 53 70 209 168, 165),
      (s45Deg2 232 4 180 167, 162), (s45Deg2 242 105 131 38, 102), (s45Deg2 244 1 102 39, 234),
      (s45Deg2 147 16 132 47, 17), (s45Deg2 13 188 114 142, 2), (s45Deg2 166 248 177 166, 228),
      (s45Deg2 177 235 240 178, 8), (s45Deg2 17 180 243 181, 48), (s45Deg2 243 109 147 154, 45),
      (s45Deg2 96 252 167 213, 48), (s45Deg2 19 2 210 143, 134), (s45Deg2 153 227 57 167, 18),
      (s45Deg2 203 95 14 262, 145), (s45Deg2 133 73 252 229, 165), (s45Deg1 13 217, 0),
      (s45Deg2 49 15 242 134, 0), (s45Deg2 59 137 142 102, 51), (s45Deg2 43 193 168 56, 120),
      (s45Deg2 53 133 245 32, 102), (s45Deg2 228 104 258 167, 221), (s45Deg2 157 90 152 197, 186),
      (s45Deg2 217 144 109 117, 44), (s45Deg2 68 185 15 67, 40), (s45Deg2 198 126 64 130, 76),
      (s45Deg2 222 174 51 143, 196), (s45Deg2 63 26 11 149, 232), (s45Deg2 182 234 147 110, 119),
      (s45Deg2 7 195 26 114, 194), (s45Deg2 225 243 61 72, 87), (s45Deg2 9 149 21 226, 204),
      (s45Deg2 94 7 237 216, 16), (s45Deg2 23 201 260 20, 156), (s45Deg2 119 108 229 257, 208),
      (s45Deg2 87 215 134 43, 221), (s45Deg2 149 83 62 202, 89), (s45Deg2 86 187 173 49, 247),
      (s45Deg2 46 120 65 230, 91), (s45Deg2 259 158 175 100, 94), (s45Deg2 65 44 63 205, 0),
      (s45Deg2 60 166 41 145, 0), (s45Deg2 59 257 164 159, 79), (s45Deg2 120 156 52 228, 77),
      (s45Deg2 74 114 227 34, 235), (s45Deg2 39 201 33 133, 30), (s45Deg2 97 214 189 237, 147),
      (s45Deg2 54 132 249 180, 77), (s45Deg2 126 222 23 58, 228), (s45Deg2 104 174 180 69, 149),
      (s45Deg2 105 129 8 101, 212), (s45Deg2 71 41 198 220, 226), (s45Deg2 80 0 25 258, 6),
      (s45Deg2 71 261 252 200, 94), (s45Deg2 232 259 61 146, 61), (s45Deg2 63 256 96 214, 50),
      (s45Deg2 6 167 60 146, 142), (s45Deg2 115 102 53 110, 21), (s45Deg2 220 149 107 226, 167),
      (s45Deg2 198 244 114 109, 69), (s45Deg2 12 120 228 240, 24), (s45Deg2 37 126 161 222, 197),
      (s45Deg2 137 161 211 194, 118), (s45Deg2 182 261 175 110, 90), (s45Deg2 146 76 144 126, 144),
      (s45Deg2 47 122 99 56, 22), (s45Deg2 49 124 196 71, 210), (s45Deg2 162 255 218 8, 42),
      (s45Deg2 143 10 41 255, 69), (s45Deg2 256 100 70 133, 20), (s45Deg2 139 49 133 240, 201),
      (s45Deg2 230 236 148 147, 96), (s45Deg2 208 0 84 5, 70), (s45Deg2 237 169 231 199, 78),
      (s45Deg2 67 240 11 261, 218), (s45Deg2 224 46 254 228, 204), (s45Deg2 245 1 199 24, 168),
      (s45Deg2 68 23 18 211, 146), (s45Deg2 249 84 192 36, 255), (s45Deg2 251 71 4 110, 205),
      (s45Deg2 203 219 235 86, 248), (s45Deg2 204 156 213 257, 156), (s45Deg2 210 246 218 200, 60),
      (s45Deg1 237 192, 0), (s45Deg2 231 241 205 158, 0), (s45Deg2 121 236 47 50, 44),
      (s45Deg2 82 242 92 4, 176), (s45Deg2 2 8 103 70, 49), (s45Deg2 43 187 246 77, 80),
      (s45Deg2 77 213 207 249, 23), (s45Deg2 178 198 36 130, 84), (s45Deg2 46 183 78 173, 259),
      (s45Deg2 47 87 121 184, 79), (s45Deg2 108 222 212 27, 58), (s45Deg2 221 10 87 103, 186),
      (s45Deg1 8 0, 0), (s45Deg2 221 10 176 160, 0), (s45Deg2 108 222 51 236, 62),
      (s45Deg2 47 87 142 79, 110), (s45Deg2 46 183 185 90, 73), (s45Deg2 178 198 227 133, 57),
      (s45Deg2 77 213 56 14, 202), (s45Deg2 43 187 17 186, 137), (s45Deg2 2 8 160 193, 5),
      (s45Deg2 82 242 171 259, 223), (s45Deg2 121 236 216 213, 148), (s45Deg2 231 241 58 105, 243),
      (s45Deg1 237 71, 0), (s45Deg2 210 246 45 63, 0), (s45Deg2 204 156 50 6, 40),
      (s45Deg2 203 219 28 177, 149), (s45Deg2 251 71 259 153, 18), (s45Deg2 249 84 71 227, 147),
      (s45Deg2 68 23 245 52, 106), (s45Deg2 245 1 64 239, 115), (s45Deg2 224 46 9 35, 175),
      (s45Deg2 67 240 252 2, 173), (s45Deg2 237 169 32 64, 92), (s45Deg2 208 0 179 258, 2),
      (s45Deg2 230 236 115 116, 98), (s45Deg2 139 49 130 23, 205), (s45Deg2 256 100 193 130, 175),
      (s45Deg2 143 10 222 8, 42), (s45Deg2 162 255 45 255, 102), (s45Deg2 49 124 67 192, 40),
      (s45Deg2 47 122 164 207, 100), (s45Deg2 146 76 119 137, 183), (s45Deg2 182 261 88 153, 129),
      (s45Deg2 137 161 52 69, 45), (s45Deg2 37 126 102 41, 193), (s45Deg2 12 120 35 23, 57),
      (s45Deg2 198 244 149 154, 93), (s45Deg2 220 149 156 37, 34), (s45Deg2 115 102 210 153, 259),
      (s45Deg2 6 167 203 117, 159), (s45Deg2 63 256 167 49, 177), (s45Deg2 232 259 202 117, 242),
      (s45Deg2 71 261 11 63, 93), (s45Deg2 80 0 238 5, 177), (s45Deg2 71 41 65 43, 207),
      (s45Deg2 105 129 255 162, 126), (s45Deg2 104 174 83 194, 224), (s45Deg2 126 222 240 205,
      208), (s45Deg2 54 132 14 83, 257), (s45Deg2 97 214 74 26, 259), (s45Deg2 39 201 230 130, 50),
      (s45Deg2 74 114 36 229, 177), (s45Deg2 120 156 211 35, 72), (s45Deg2 59 257 99 104, 260),
      (s45Deg2 60 166 222 118, 19), (s45Deg2 65 44 200 58, 18), (s45Deg2 259 158 88 163, 0),
      (s45Deg2 46 120 198 33, 0), (s45Deg2 86 187 90 214, 226), (s45Deg2 149 83 201 61, 41),
      (s45Deg2 87 215 129 220, 43), (s45Deg2 119 108 34 6, 187), (s45Deg2 23 201 3 243, 169),
      (s45Deg2 94 7 26 47, 109), (s45Deg2 9 149 242 37, 148), (s45Deg2 225 243 202 191, 147),
      (s45Deg2 7 195 237 149, 125), (s45Deg2 182 234 116 153, 257), (s45Deg2 63 26 252 114, 60),
      (s45Deg2 222 174 212 120, 226), (s45Deg2 198 126 199 133, 66), (s45Deg2 68 185 248 196, 261),
      (s45Deg2 217 144 154 146, 90), (s45Deg2 157 90 111 66, 233), (s45Deg2 228 104 5 96, 187),
      (s45Deg2 53 133 18 231, 89), (s45Deg2 43 193 95 207, 181), (s45Deg2 59 137 121 161, 238),
      (s45Deg2 49 15 21 129, 225), (s45Deg1 13 46, 0), (s45Deg2 133 73 11 34, 0),
      (s45Deg2 203 95 249 1, 14), (s45Deg2 153 227 206 96, 243), (s45Deg2 19 2 53 120, 157),
      (s45Deg2 96 252 96 50, 130), (s45Deg2 243 109 116 109, 33), (s45Deg2 17 180 20 82, 76),
      (s45Deg2 177 235 23 85, 169), (s45Deg2 166 248 86 97, 6), (s45Deg2 13 188 149 121, 163),
      (s45Deg2 147 16 131 216, 204), (s45Deg2 244 1 161 224, 138), (s45Deg2 242 105 132 225, 36),
      (s45Deg2 232 4 83 96, 204), (s45Deg2 53 70 54 95, 69), (s45Deg2 132 220 62 163, 240),
      (s45Deg2 243 213 221 253, 224), (s45Deg2 111 122 174 72, 216), (s45Deg2 90 171 109 39, 223),
      (s45Deg2 240 128 16 241, 127), (s45Deg2 199 166 148 239, 40), (s45Deg2 242 104 96 21, 183),
      (s45Deg2 233 194 132 4, 124), (s45Deg2 78 105 156 19, 110), (s45Deg2 170 246 179 182, 232),
      (s45Deg2 177 226 23 169, 18), (s45Deg2 226 161 45 8, 135), (s45Deg2 210 225 120 79, 146),
      (s45Deg2 103 88 143 76, 6), (s45Deg2 236 36 21 258, 89), (s45Deg2 17 66 129 88, 86),
      (s45Deg2 230 211 185 28, 179), (s45Deg2 17 149 188 45, 231), (s45Deg2 13 188 260 256, 113),
      (s45Deg2 25 71 166 229, 216), (s45Deg2 32 139 110 230, 112), (s45Deg2 97 167 244 145, 26),
      (s45Deg2 100 97 71 196, 90), (s45Deg2 234 256 115 165, 20), (s45Deg2 73 193 134 210, 61),
      (s45Deg2 163 35 239 1, 129), (s45Deg2 233 69 125 249, 160), (s45Deg2 156 49 70 28, 249),
      (s45Deg2 1 72 262 224, 122), (s45Deg2 111 164 66 171, 246), (s45Deg2 81 222 63 79, 154),
      (s45Deg2 50 231 262 121, 176), (s45Deg2 13 242 52 163, 150), (s45Deg2 60 77 217 227, 246),
      (s45Deg2 2 69 168 180, 75), (s45Deg2 62 256 118 68, 11), (s45Deg2 119 67 34 102, 182),
      (s45Deg2 176 251 108 179, 217), (s45Deg2 250 12 116 152, 20), (s45Deg2 110 53 106 37, 262),
      (s45Deg2 199 71 47 212, 12), (s45Deg2 234 172 242 203, 145), (s45Deg2 153 116 127 70, 244),
      (s45Deg2 65 241 240 125, 227), (s45Deg2 242 196 135 92, 63), (s45Deg2 102 31 245 125, 120),
      (s45Deg2 175 85 133 235, 164), (s45Deg2 79 2 203 192, 110), (s45Deg2 120 152 107 120, 232),
      (s45Deg2 76 144 80 119, 123), (s45Deg2 186 107 135 209, 192), (s45Deg2 235 119 81 237, 35),
      (s45Deg2 18 153 120 36, 25), (s45Deg2 31 99 189 21, 16), (s45Deg2 128 143 139 121, 171),
      (s45Deg2 89 117 139 91, 68), (s45Deg2 57 163 19 221, 15), (s45Deg2 67 212 179 180, 241),
      (s45Deg2 172 75 14 95, 100), (s45Deg2 59 200 164 102, 42), (s45Deg2 61 248 122 212, 84),
      (s45Deg2 52 150 48 125, 235), (s45Deg2 259 14 175 30, 74), (s45Deg2 37 179 102 192, 256),
      (s45Deg2 70 192 216 52, 184), (s45Deg2 80 155 166 2, 81), (s45Deg2 76 23 16 183, 132),
      (s45Deg2 226 185 74 143, 156), (s45Deg2 3 16 30 128, 175), (s45Deg2 28 71 228 153, 64),
      (s45Deg2 38 143 209 42, 70), (s45Deg2 191 159 144 45, 178), (s45Deg2 84 34 208 116, 62),
      (s45Deg2 18 55 180 138, 181), (s45Deg2 173 142 254 104, 138), (s45Deg2 156 108 52 144, 15),
      (s45Deg2 206 140 197 34, 116), (s45Deg2 149 245 143 230, 29), (s45Deg2 60 82 184 222, 190),
      (s45Deg2 5 195 161 106, 100), (s45Deg2 198 140 247 75, 227), (s45Deg2 60 160 101 228, 83),
      (s45Deg2 65 4 183 226, 255), (s45Deg2 76 123 254 149, 50), (s45Deg2 30 21 245 50, 29)]
  have hfc_chk : chkChainIn (s45Deg2 30 21 18 213) fullChain d_off = true := by decide +kernel
  have hfc_len : fullChain.length = 359 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 360 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      ((0 : ℤ) • g0 + (0 : ℤ) • g1) + (k : ℤ) • g2 ∧ sieve45BSTMem bstDgs (sieve45DivPack 263 dc) =
      true := by
    intro k hk; cases k with
    | zero =>
      exact ⟨d_off, hd_off.1, by
          simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ d_off = ((0 : ℤ) • g0 + (0 : ℤ) • g1) + ((0 : ℕ) : ℤ) • g2 := by
        simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero]
      simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 30 21 18 213) g2 hvg2 rfl fullChain d_off
          ((0 : ℤ) • g0 + (0 : ℤ) • g1) 0 hfc_chk hd_off.1 h0z j hj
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
    have ha1_eq : (a1 : ℤ) = (0 : ℤ) := by
      have hnn1 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a1]; rw [Int.toNat_of_nonneg hnn1]; exact hfix1
    have hsub : (0 : ℤ) • g0 + (0 : ℤ) • g1 + (a2 : ℤ) • g2 = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 +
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
