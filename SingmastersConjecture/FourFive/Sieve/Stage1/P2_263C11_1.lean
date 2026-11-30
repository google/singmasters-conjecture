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
# Mordell–Weil Sieve Stage 1 P2_263C11_1 (Pillar 6)

Proves `sieve45_stage1_p2_263_c11_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_263C11_1`). -/
theorem sieve45_stage1_p2_263_c11_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
      BinaryTree.node 2349032978 (BinaryTree.node 1109640235 (BinaryTree.node 477050421
      (BinaryTree.node 275208653 (BinaryTree.node 46501700 (BinaryTree.node 17983678
      (BinaryTree.node 54522 (BinaryTree.node 14809 (BinaryTree.node 108 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 483921 (BinaryTree.node 86939
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 28602086
      (BinaryTree.node 24615170 (BinaryTree.node 21080831 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 32328503 (BinaryTree.node 28955923 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 133249090 (BinaryTree.node 102703015
      (BinaryTree.node 54502269 (BinaryTree.node 53953726 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 116649649 (BinaryTree.node 107688102 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 231748869 (BinaryTree.node 177988454
      (BinaryTree.node 148349085 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 252272404 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 391912004
      (BinaryTree.node 359959176 (BinaryTree.node 327116213 (BinaryTree.node 310414725
      (BinaryTree.node 283061388 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 357222488 (BinaryTree.node 345707342 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 375663361 (BinaryTree.node 373265300 (BinaryTree.node
      369100428 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 387418011
      (BinaryTree.node 379525761 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 430017944 (BinaryTree.node 419003229 (BinaryTree.node 415228029
      (BinaryTree.node 413176503 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 420577678 (BinaryTree.node 419198093 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 463009795 (BinaryTree.node 453618080 (BinaryTree.node
      435939667 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 468053431
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 725509021 (BinaryTree.node 649750117
      (BinaryTree.node 536969212 (BinaryTree.node 511079147 (BinaryTree.node 497108780
      (BinaryTree.node 491730093 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 531183646 (BinaryTree.node 529174127 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 616388248 (BinaryTree.node 608134529 (BinaryTree.node
      599023277 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 639164258
      (BinaryTree.node 623921518 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 689662337 (BinaryTree.node 677645987 (BinaryTree.node 666743824
      (BinaryTree.node 661844988 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 684689052 (BinaryTree.node 684675654 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 717722419 (BinaryTree.node 708805709 (BinaryTree.node
      697709590 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 725371073
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1002490417 (BinaryTree.node 908319331
      (BinaryTree.node 863565294 (BinaryTree.node 833753689 (BinaryTree.node 812440254
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 883258666
      (BinaryTree.node 867154322 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 971758087 (BinaryTree.node 961138665 (BinaryTree.node 947680187
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 973303855
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1076609456 (BinaryTree.node 1037700600
      (BinaryTree.node 1035746201 (BinaryTree.node 1013803092 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1072877374 (BinaryTree.node 1061445944 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1095814293 (BinaryTree.node 1093384369
      (BinaryTree.node 1079727030 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1106567542 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      1800642317 (BinaryTree.node 1482595832 (BinaryTree.node 1302594106 (BinaryTree.node 1212658639
      (BinaryTree.node 1115274149 (BinaryTree.node 1110321770 (BinaryTree.node 1110281977
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1193190891
      (BinaryTree.node 1156728766 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1283691420 (BinaryTree.node 1279976352 (BinaryTree.node 1232408753
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1293953579
      (BinaryTree.node 1290877375 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 1411147674 (BinaryTree.node 1380074732 (BinaryTree.node 1375575082
      (BinaryTree.node 1347973493 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1402386644 (BinaryTree.node 1380482123 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 1455933455 (BinaryTree.node 1440404205 (BinaryTree.node
      1413028099 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1465464811
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 1668833311 (BinaryTree.node 1528041812
      (BinaryTree.node 1516562227 (BinaryTree.node 1494318715 (BinaryTree.node 1486487009
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1519483064
      (BinaryTree.node 1518999094 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1613908023 (BinaryTree.node 1598793459 (BinaryTree.node 1548530411
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1632089902
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1756581414 (BinaryTree.node 1716393485
      (BinaryTree.node 1679297548 (BinaryTree.node 1670562868 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1732033868 (BinaryTree.node 1726718804 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1784962450 (BinaryTree.node 1782640403
      (BinaryTree.node 1766346651 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1786092168 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 2047482266
      (BinaryTree.node 1929069214 (BinaryTree.node 1875860295 (BinaryTree.node 1828978120
      (BinaryTree.node 1828240122 (BinaryTree.node 1812478760 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1872826783 (BinaryTree.node 1863633425 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1915997316 (BinaryTree.node 1901884069
      (BinaryTree.node 1883681631 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1926139779 (BinaryTree.node 1919887688 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 2021425921 (BinaryTree.node 1952677018 (BinaryTree.node
      1948278711 (BinaryTree.node 1930453894 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2017458002 (BinaryTree.node 2004427868 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2029662109 (BinaryTree.node 2028712878 (BinaryTree.node
      2025510476 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2030509927
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2213805764 (BinaryTree.node 2130439987
      (BinaryTree.node 2064118372 (BinaryTree.node 2062916123 (BinaryTree.node 2050674726
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2091226711
      (BinaryTree.node 2075854476 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2157616068 (BinaryTree.node 2139817970 (BinaryTree.node 2134733774
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2187427746
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2308260419 (BinaryTree.node 2254263165
      (BinaryTree.node 2224973607 (BinaryTree.node 2218098031 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2301271376 (BinaryTree.node 2293667365 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2327569521 (BinaryTree.node 2326333103
      (BinaryTree.node 2325204953 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2333324649 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      3609540737 (BinaryTree.node 2929867441 (BinaryTree.node 2726873104 (BinaryTree.node 2509059631
      (BinaryTree.node 2469449241 (BinaryTree.node 2433769702 (BinaryTree.node 2369027518
      (BinaryTree.node 2356502087 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2453754844 (BinaryTree.node 2446283449 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2477515091 (BinaryTree.node 2476429833 (BinaryTree.node
      2475176167 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2501446462
      (BinaryTree.node 2494463367 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 2645119180 (BinaryTree.node 2584693731 (BinaryTree.node 2577735507
      (BinaryTree.node 2548508091 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2615307180 (BinaryTree.node 2588978420 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2672309933 (BinaryTree.node 2668026764 (BinaryTree.node
      2662873948 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2711534303
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2798349650 (BinaryTree.node 2773090521
      (BinaryTree.node 2752048386 (BinaryTree.node 2739803957 (BinaryTree.node 2738654460
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2772278283
      (BinaryTree.node 2755219474 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 2781316555 (BinaryTree.node 2777239168 (BinaryTree.node 2774078022
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2785233902
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2882858506 (BinaryTree.node 2872258998
      (BinaryTree.node 2854530949 (BinaryTree.node 2850075624 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2876660177 (BinaryTree.node 2873641078 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2919003223 (BinaryTree.node 2900822767
      (BinaryTree.node 2886715062 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2926952419 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 3283776960
      (BinaryTree.node 3076067656 (BinaryTree.node 3016608678 (BinaryTree.node 2974508790
      (BinaryTree.node 2973725070 (BinaryTree.node 2939073037 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3002107847 (BinaryTree.node 2990288492 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3036427829 (BinaryTree.node 3020073813
      (BinaryTree.node 3017830706 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3070730694 (BinaryTree.node 3046168250 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 3188886153 (BinaryTree.node 3132242176 (BinaryTree.node
      3123407930 (BinaryTree.node 3086354699 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3170685138 (BinaryTree.node 3133971069 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3274697400 (BinaryTree.node 3254237951 (BinaryTree.node
      3203929273 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3283292564
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3422212665 (BinaryTree.node 3346875577
      (BinaryTree.node 3316283735 (BinaryTree.node 3308483247 (BinaryTree.node 3286181923
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3337316289
      (BinaryTree.node 3320139486 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3391594482 (BinaryTree.node 3389739781 (BinaryTree.node 3362334039
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3400402378
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3511893965 (BinaryTree.node 3454722895
      (BinaryTree.node 3427127622 (BinaryTree.node 3422635302 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3508744959 (BinaryTree.node 3500093236 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3570320953 (BinaryTree.node 3522712008
      (BinaryTree.node 3519095162 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3590135507 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      4271566490 (BinaryTree.node 3935629500 (BinaryTree.node 3741329680 (BinaryTree.node 3696116564
      (BinaryTree.node 3692400540 (BinaryTree.node 3687530921 (BinaryTree.node 3645982738
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3693102385
      (BinaryTree.node 3692499085 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3723089534 (BinaryTree.node 3709355949 (BinaryTree.node 3706944043
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3729935340
      (BinaryTree.node 3726197170 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 3830927871 (BinaryTree.node 3789001710 (BinaryTree.node 3766953335
      (BinaryTree.node 3765034270 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3829430203 (BinaryTree.node 3800238129 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 3894483399 (BinaryTree.node 3855129933 (BinaryTree.node
      3841612501 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3919501090
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4118099874 (BinaryTree.node 4085007677
      (BinaryTree.node 3990340790 (BinaryTree.node 3969046121 (BinaryTree.node 3939234048
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4077439151
      (BinaryTree.node 4077300423 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4113112823 (BinaryTree.node 4104974530 (BinaryTree.node 4093936569
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4118086476
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4178793104 (BinaryTree.node 4140907350
      (BinaryTree.node 4135984188 (BinaryTree.node 4125167285 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4163601484 (BinaryTree.node 4153021629 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4203696543 (BinaryTree.node 4194547179
      (BinaryTree.node 4186338676 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4265731664 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 4442728570
      (BinaryTree.node 4383550159 (BinaryTree.node 4334738869 (BinaryTree.node 4305692258
      (BinaryTree.node 4291718349 (BinaryTree.node 4273568773 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4325751919 (BinaryTree.node 4310965597 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4366813937 (BinaryTree.node 4349077822
      (BinaryTree.node 4339793907 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4382162984 (BinaryTree.node 4372789282 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 4423283839 (BinaryTree.node 4389563975 (BinaryTree.node
      4387465361 (BinaryTree.node 4383770309 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4415267219 (BinaryTree.node 4410769242 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4433609206 (BinaryTree.node 4429473798 (BinaryTree.node
      4427030029 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4438782917
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4686092127 (BinaryTree.node 4550434064
      (BinaryTree.node 4492372465 (BinaryTree.node 4475596157 (BinaryTree.node 4445525402
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4527580435
      (BinaryTree.node 4519662638 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4654432759 (BinaryTree.node 4624725126 (BinaryTree.node 4570996915
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4669490448
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4770405003 (BinaryTree.node 4748310609
      (BinaryTree.node 4700089769 (BinaryTree.node 4695114520 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4756218910 (BinaryTree.node 4748730432 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4778185526 (BinaryTree.node 4774148838
      (BinaryTree.node 4773810985 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4781706425 (BinaryTree.nil) (BinaryTree.nil))))))))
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
  let d_off : Sieve45Div := s45Deg1 107 0
  have hcan_off : sieve45DivCanonical 263 d_off = true := by decide +kernel
  have heq_off : stepAdd (s45Deg2 131 45 0 0) (s45Deg1 25 0) 0 = d_off := hComb.1 _ _
      (by decide +kernel)
  have hd_off : valid d_off ∧ toJ d_off = (1 : ℤ) • g0 + (1 : ℤ) • g1 := by
    rcases hstepAdd _ _ 0 hvg0 hvg1
        (by rw [heq_off]; exact hComb.2.1 263 _ hcan_off) with ⟨hv_off, hj_off⟩
    rw [heq_off] at hv_off hj_off; exact ⟨hv_off, by rw [hj_off, one_zsmul, one_zsmul]⟩
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 263 d_off) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 227 136 164 227, 0), (s45Deg2 17 237 46 172,
      184), (s45Deg2 74 9 77 21, 208), (s45Deg2 252 251 3 261, 137), (s45Deg2 205 131 117 167,
      238), (s45Deg2 17 14 206 19, 116), (s45Deg2 32 203 248 246, 199), (s45Deg2 257 199 140 129,
      64), (s45Deg2 175 10 154 210, 165), (s45Deg2 91 216 172 66, 161), (s45Deg2 30 237 184 202,
      40), (s45Deg2 102 64 3 166, 15), (s45Deg2 167 134 218 52, 95), (s45Deg2 121 232 240 5, 147),
      (s45Deg2 113 245 230 39, 162), (s45Deg2 153 82 232 126, 17), (s45Deg2 200 103 200 143, 261),
      (s45Deg2 64 7 253 2, 114), (s45Deg2 103 227 230 105, 47), (s45Deg2 122 214 233 165, 197),
      (s45Deg2 229 61 30 106, 141), (s45Deg2 72 71 132 137, 100), (s45Deg2 199 213 168 5, 19),
      (s45Deg2 66 180 25 226, 38), (s45Deg2 107 197 82 142, 132), (s45Deg2 204 79 255 202, 16),
      (s45Deg2 116 137 88 107, 87), (s45Deg2 149 8 120 160, 6), (s45Deg2 254 258 172 204, 164),
      (s45Deg2 204 47 81 92, 105), (s45Deg2 10 83 117 248, 0), (s45Deg2 220 93 68 196, 0),
      (s45Deg2 48 125 140 105, 114), (s45Deg2 166 91 27 55, 6), (s45Deg2 188 246 23 52, 163),
      (s45Deg1 80 56, 0), (s45Deg2 231 60 257 17, 0), (s45Deg2 133 117 149 77, 96),
      (s45Deg2 111 206 166 37, 230), (s45Deg2 6 180 187 89, 122), (s45Deg2 194 117 252 38, 244),
      (s45Deg2 112 43 141 100, 106), (s45Deg2 0 262 258 0, 100), (s45Deg2 115 191 172 44, 175),
      (s45Deg2 254 150 119 215, 208), (s45Deg2 180 88 21 126, 257), (s45Deg2 192 206 231 248, 149),
      (s45Deg2 154 2 112 33, 144), (s45Deg2 254 201 147 70, 161), (s45Deg2 214 211 20 142, 248),
      (s45Deg2 106 216 187 88, 209), (s45Deg2 200 173 76 228, 63), (s45Deg2 250 181 130 83, 2),
      (s45Deg2 262 21 99 146, 142), (s45Deg2 38 7 217 60, 102), (s45Deg2 70 148 61 60, 91),
      (s45Deg2 235 60 84 105, 160), (s45Deg2 124 191 7 61, 244), (s45Deg2 170 244 7 80, 164),
      (s45Deg2 150 29 245 24, 90), (s45Deg2 217 175 121 113, 58), (s45Deg2 30 118 233 152, 89),
      (s45Deg2 61 15 169 193, 261), (s45Deg2 153 2 0 244, 88), (s45Deg2 170 251 255 58, 55),
      (s45Deg2 119 27 232 75, 181), (s45Deg2 242 118 22 29, 239), (s45Deg2 186 252 199 226, 199),
      (s45Deg2 110 137 149 111, 15), (s45Deg2 35 181 90 58, 125), (s45Deg2 16 101 203 1, 163),
      (s45Deg2 225 171 77 182, 107), (s45Deg2 178 55 188 243, 78), (s45Deg2 25 129 253 240, 110),
      (s45Deg2 193 201 23 169, 57), (s45Deg2 252 192 224 255, 10), (s45Deg2 133 104 133 182, 131),
      (s45Deg2 18 110 217 184, 61), (s45Deg2 65 203 223 262, 112), (s45Deg2 56 241 97 240, 262),
      (s45Deg2 139 112 84 7, 16), (s45Deg2 195 131 174 152, 230), (s45Deg2 94 153 13 149, 227),
      (s45Deg2 193 184 47 110, 126), (s45Deg2 29 102 132 210, 255), (s45Deg2 44 29 7 27, 238),
      (s45Deg2 78 121 168 180, 247), (s45Deg2 46 210 128 152, 24), (s45Deg2 153 34 33 71, 74),
      (s45Deg2 152 94 145 224, 181), (s45Deg2 143 191 118 183, 235), (s45Deg2 107 128 166 19, 73),
      (s45Deg2 130 30 238 189, 154), (s45Deg2 239 111 2 180, 55), (s45Deg2 45 7 171 225, 2),
      (s45Deg2 115 56 37 188, 228), (s45Deg2 58 124 15 136, 27), (s45Deg2 220 212 190 25, 151),
      (s45Deg2 260 172 12 193, 94), (s45Deg2 57 165 98 164, 36), (s45Deg2 143 76 118 261, 209),
      (s45Deg2 71 139 11 240, 158), (s45Deg2 240 246 35 224, 197), (s45Deg2 162 90 170 36, 114),
      (s45Deg2 211 235 71 172, 112), (s45Deg2 16 205 161 111, 117), (s45Deg2 129 97 109 198, 179),
      (s45Deg2 98 104 105 145, 176), (s45Deg2 70 132 235 146, 251), (s45Deg2 54 231 36 82, 10),
      (s45Deg2 209 89 235 149, 169), (s45Deg2 47 63 205 9, 137), (s45Deg2 178 132 212 234, 5),
      (s45Deg2 132 42 102 188, 245), (s45Deg2 135 234 146 238, 97), (s45Deg2 206 116 156 257, 74),
      (s45Deg2 46 134 149 1, 69), (s45Deg2 159 206 241 186, 72), (s45Deg2 86 167 232 178, 114),
      (s45Deg2 152 80 232 87, 41), (s45Deg2 144 88 32 230, 7), (s45Deg2 27 160 54 95, 127),
      (s45Deg2 189 196 89 216, 25), (s45Deg2 173 49 36 250, 235), (s45Deg2 123 75 49 136, 107),
      (s45Deg2 78 13 105 192, 80), (s45Deg2 172 103 253 206, 106), (s45Deg2 119 152 173 146, 218),
      (s45Deg2 50 222 58 130, 211), (s45Deg2 244 56 10 106, 0), (s45Deg2 42 65 186 229, 0),
      (s45Deg2 209 24 216 22, 113), (s45Deg2 92 130 133 163, 234), (s45Deg2 108 166 87 186, 137),
      (s45Deg2 126 36 245 56, 216), (s45Deg2 100 26 249 102, 77), (s45Deg2 170 251 29 103, 167),
      (s45Deg2 181 54 183 141, 187), (s45Deg2 83 114 186 22, 217), (s45Deg2 106 124 193 12, 106),
      (s45Deg2 102 118 261 60, 60), (s45Deg2 3 114 26 60, 15), (s45Deg2 218 172 240 123, 130),
      (s45Deg2 175 114 233 240, 73), (s45Deg2 188 222 23 28, 111), (s45Deg2 243 231 206 237, 97),
      (s45Deg2 170 49 147 161, 138), (s45Deg2 220 177 68 128, 104), (s45Deg2 7 39 128 234, 242),
      (s45Deg2 159 236 190 55, 134), (s45Deg2 186 1 142 21, 1), (s45Deg2 221 245 24 107, 235),
      (s45Deg2 126 155 166 37, 90), (s45Deg2 37 181 126 180, 36), (s45Deg2 30 227 217 45, 51),
      (s45Deg2 209 24 170 20, 44), (s45Deg2 255 21 236 110, 193), (s45Deg2 141 75 159 150, 93),
      (s45Deg2 191 245 225 20, 37), (s45Deg2 19 240 46 59, 239), (s45Deg2 148 164 154 1, 236),
      (s45Deg2 255 38 47 98, 132), (s45Deg2 254 128 172 169, 94), (s45Deg2 3 157 230 127, 49),
      (s45Deg2 175 232 243 49, 239), (s45Deg2 59 226 141 216, 255), (s45Deg2 252 178 24 97, 100),
      (s45Deg2 182 111 135 20, 39), (s45Deg2 176 40 119 151, 170), (s45Deg2 192 132 6 165, 199),
      (s45Deg2 11 75 243 32, 91), (s45Deg2 118 229 179 236, 118), (s45Deg2 44 177 7 23, 112),
      (s45Deg2 79 81 190 112, 119), (s45Deg2 91 162 34 35, 51), (s45Deg2 85 204 32 129, 123),
      (s45Deg2 210 228 91 1, 76), (s45Deg2 61 59 110 200, 17), (s45Deg2 94 50 120 159, 28),
      (s45Deg2 148 67 0 0, 213), (s45Deg2 94 50 143 104, 7), (s45Deg2 61 59 153 63, 239),
      (s45Deg2 210 228 172 262, 124), (s45Deg2 85 204 231 134, 164), (s45Deg2 91 162 229 228, 180),
      (s45Deg2 79 81 73 151, 187), (s45Deg2 44 177 256 240, 80), (s45Deg2 118 229 84 27, 131),
      (s45Deg2 11 75 20 231, 141), (s45Deg2 192 132 257 98, 241), (s45Deg2 176 40 144 112, 107),
      (s45Deg2 182 111 128 243, 19), (s45Deg2 252 178 239 166, 95), (s45Deg2 59 226 122 47, 34),
      (s45Deg2 175 232 20 214, 142), (s45Deg2 3 157 33 136, 123), (s45Deg2 254 128 91 94, 109),
      (s45Deg2 255 38 216 165, 119), (s45Deg2 148 164 109 262, 27), (s45Deg2 19 240 217 204, 82),
      (s45Deg2 191 245 38 243, 110), (s45Deg2 141 75 104 113, 187), (s45Deg2 255 21 27 153, 44),
      (s45Deg2 209 24 93 243, 15), (s45Deg2 30 227 46 218, 54), (s45Deg2 37 181 137 83, 200),
      (s45Deg2 126 155 97 226, 203), (s45Deg2 221 245 239 156, 159), (s45Deg2 186 1 121 242, 26),
      (s45Deg2 159 236 73 208, 198), (s45Deg2 7 39 135 29, 215), (s45Deg2 220 177 195 135, 13),
      (s45Deg2 170 49 116 102, 61), (s45Deg2 243 231 57 26, 244), (s45Deg2 188 222 240 235, 94),
      (s45Deg2 175 114 30 23, 179), (s45Deg2 218 172 23 140, 101), (s45Deg2 3 114 237 203, 19),
      (s45Deg2 102 118 2 203, 195), (s45Deg2 106 124 70 251, 45), (s45Deg2 83 114 77 241, 76),
      (s45Deg2 181 54 80 122, 259), (s45Deg2 170 251 234 160, 78), (s45Deg2 100 26 14 161, 215),
      (s45Deg2 126 36 18 207, 67), (s45Deg2 108 166 176 77, 140), (s45Deg2 92 130 130 100, 24),
      (s45Deg2 209 24 47 241, 166), (s45Deg2 42 65 77 34, 152), (s45Deg2 244 56 253 157, 93),
      (s45Deg2 50 222 205 133, 0), (s45Deg2 119 152 90 117, 0), (s45Deg2 172 103 10 57, 121),
      (s45Deg2 78 13 158 71, 215), (s45Deg2 123 75 214 127, 141), (s45Deg2 173 49 227 13, 201),
      (s45Deg2 189 196 174 47, 148), (s45Deg2 27 160 209 168, 100), (s45Deg2 144 88 231 33, 120),
      (s45Deg2 152 80 31 176, 60), (s45Deg2 86 167 31 85, 40), (s45Deg2 159 206 22 77, 60),
      (s45Deg2 46 134 114 262, 150), (s45Deg2 206 116 107 6, 117), (s45Deg2 135 234 117 25, 233),
      (s45Deg2 132 42 161 75, 130), (s45Deg2 178 132 51 29, 245), (s45Deg2 47 63 58 254, 91),
      (s45Deg2 209 89 28 114, 243), (s45Deg2 54 231 227 181, 83), (s45Deg2 70 132 28 117, 115),
      (s45Deg2 98 104 158 118, 214), (s45Deg2 129 97 154 65, 96), (s45Deg2 16 205 102 152, 172),
      (s45Deg2 211 235 192 91, 108), (s45Deg2 162 90 93 227, 241), (s45Deg2 240 246 228 39, 57),
      (s45Deg2 71 139 252 23, 45), (s45Deg2 143 76 145 2, 130), (s45Deg2 57 165 165 99, 123),
      (s45Deg2 260 172 251 70, 37), (s45Deg2 220 212 73 238, 38), (s45Deg2 58 124 248 127, 105),
      (s45Deg2 115 56 226 75, 183), (s45Deg2 45 7 92 38, 165), (s45Deg2 239 111 261 83, 72),
      (s45Deg2 130 30 25 74, 180), (s45Deg2 107 128 97 244, 175), (s45Deg2 143 191 145 80, 120),
      (s45Deg2 152 94 118 39, 117), (s45Deg2 153 34 230 192, 93), (s45Deg2 46 210 135 111, 75),
      (s45Deg2 78 121 95 83, 22), (s45Deg2 44 29 256 236, 97), (s45Deg2 29 102 131 53, 193),
      (s45Deg2 193 184 216 153, 209), (s45Deg2 94 153 250 114, 106), (s45Deg2 195 131 89 111, 252),
      (s45Deg2 139 112 179 256, 188), (s45Deg2 56 241 166 23, 9), (s45Deg2 65 203 40 1, 247),
      (s45Deg2 18 110 46 79, 125), (s45Deg2 133 104 130 81, 172), (s45Deg2 252 192 39 8, 154),
      (s45Deg2 193 201 240 94, 106), (s45Deg2 25 129 10 23, 10), (s45Deg2 178 55 75 20, 213),
      (s45Deg2 225 171 186 81, 243), (s45Deg2 16 101 60 262, 40), (s45Deg2 35 181 173 205, 114),
      (s45Deg2 110 137 114 152, 154), (s45Deg2 186 252 64 37, 90), (s45Deg2 242 118 241 234, 5),
      (s45Deg2 119 27 31 188, 229), (s45Deg2 170 251 8 205, 156), (s45Deg2 153 2 0 19, 241),
      (s45Deg2 61 15 94 70, 37), (s45Deg2 30 118 30 111, 134), (s45Deg2 217 175 142 150, 8),
      (s45Deg2 150 29 18 239, 94), (s45Deg2 170 244 256 183, 45), (s45Deg2 124 191 256 202, 77),
      (s45Deg2 235 60 179 158, 2), (s45Deg2 70 148 202 203, 194), (s45Deg2 38 7 46 203, 63),
      (s45Deg2 262 21 164 117, 83), (s45Deg2 250 181 133 180, 252), (s45Deg2 200 173 187 35, 34),
      (s45Deg2 106 216 76 175, 5), (s45Deg2 214 211 243 121, 77), (s45Deg2 254 201 116 193, 210),
      (s45Deg2 154 2 151 230, 7), (s45Deg2 192 206 32 15, 83), (s45Deg2 180 88 242 137, 48),
      (s45Deg2 254 150 144 48, 171), (s45Deg2 115 191 91 219, 248), (s45Deg2 0 262 5 0, 85),
      (s45Deg2 112 43 122 163, 1), (s45Deg2 194 117 11 225, 28), (s45Deg2 6 180 76 174, 178),
      (s45Deg2 111 206 97 226, 43), (s45Deg2 133 117 114 186, 226), (s45Deg2 231 60 6 246, 98),
      (s45Deg1 80 207, 0), (s45Deg2 188 246 240 211, 0), (s45Deg2 166 91 236 208, 213),
      (s45Deg2 48 125 123 158, 181), (s45Deg2 220 93 195 67, 87), (s45Deg2 10 83 146 15, 226),
      (s45Deg2 204 47 182 171, 0), (s45Deg2 254 258 91 59, 0), (s45Deg2 149 8 143 103, 182),
      (s45Deg2 116 137 175 156, 172), (s45Deg2 204 79 8 61, 77), (s45Deg2 107 197 181 121, 68),
      (s45Deg2 66 180 238 37, 122), (s45Deg2 199 213 95 258, 197), (s45Deg2 72 71 131 126, 230),
      (s45Deg2 229 61 233 157, 9), (s45Deg2 122 214 30 98, 79), (s45Deg2 103 227 33 158, 55),
      (s45Deg2 64 7 10 261, 131), (s45Deg2 200 103 63 120, 73), (s45Deg2 153 82 31 137, 257),
      (s45Deg2 113 245 33 224, 6), (s45Deg2 121 232 23 258, 43), (s45Deg2 167 134 45 211, 37),
      (s45Deg2 102 64 260 97, 192), (s45Deg2 30 237 79 61, 29), (s45Deg2 91 216 91 197, 71),
      (s45Deg2 175 10 109 53, 85), (s45Deg2 257 199 123 134, 247), (s45Deg2 32 203 15 17, 179),
      (s45Deg2 17 14 57 244, 194), (s45Deg2 205 131 146 96, 182), (s45Deg2 252 251 260 2, 118),
      (s45Deg2 74 9 186 242, 190), (s45Deg2 17 237 217 91, 8), (s45Deg2 227 136 99 36, 186)]
  have hfc_chk : chkChainIn (s45Deg2 30 21 18 213) fullChain d_off = true := by decide +kernel
  have hfc_len : fullChain.length = 359 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 360 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      ((1 : ℤ) • g0 + (1 : ℤ) • g1) + (k : ℤ) • g2 ∧ sieve45BSTMem bstDgs (sieve45DivPack 263 dc) =
      true := by
    intro k hk; cases k with
    | zero =>
      exact ⟨d_off, hd_off.1, by
          simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ d_off = ((1 : ℤ) • g0 + (1 : ℤ) • g1) + ((0 : ℕ) : ℤ) • g2 := by
        simp only [hd_off.2, Nat.cast_zero, zero_zsmul, add_zero]
      simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 30 21 18 213) g2 hvg2 rfl fullChain d_off
          ((1 : ℤ) • g0 + (1 : ℤ) • g1) 0 hfc_chk hd_off.1 h0z j hj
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
    have ha1_eq : (a1 : ℤ) = (1 : ℤ) := by
      have hnn1 := Int.emod_nonneg (m 0 + m 3) (by omega : (2 : ℤ) ≠ 0)
      dsimp only [a1]; rw [Int.toNat_of_nonneg hnn1]; exact hfix1
    have hsub : (1 : ℤ) • g0 + (1 : ℤ) • g1 + (a2 : ℤ) • g2 = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 +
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
