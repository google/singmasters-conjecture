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
# Mordell–Weil Sieve Stage 1 Batch18 (Pillar 6)

Proves `sieve45_stage1_batch_18` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch18`). -/
theorem sieve45_stage1_batch_18 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 461) [Fact (Nat.Prime 461)] [Fact ((5 : ZMod 461) ≠ 0)]
    (h2 : (2 : ZMod 461) ≠ 0)
    (x y W : ZMod 461)
    (hy : y ^ 2 = (curvePoly45 (ZMod 461)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 461)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 461 h2 0 + m 1 • sieve45BasisModP 461 h2 1 +
      m 2 • sieve45BasisModP 461 h2 2 + m 3 • sieve45BasisModP 461 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 461)⁻¹ * y + 5)
    (hlo : 231 ≤ x.val) (hhi : x.val < 461) :
    Nat.testBit 0xfffffffffff7fffefff7 ((((m 1 + m 2) % (2 : ℤ)) * (40 : ℤ) + (((26 : ℤ) * m 0 +
      (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ))).toNat) = true :=
  by
  rcases hArith 461 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 461 h2 0
  set P1 := sieve45BasisModP 461 h2 1
  set P2 := sieve45BasisModP 461 h2 2
  set P3 := sieve45BasisModP 461 h2 3
  have hkr_0 : sieve45LinComb 461 (2663) (0) (0) (37282) = s45Zero := by decide +kernel
  have hk0 : (2663 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (37282 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 461 h2 valid toJ hM (2663) (0) (0) (37282)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 461 (0) (2663) (2663) (37282) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (2663 : ℤ) • P1 + (2663 : ℤ) • P2 + (37282 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 461 h2 valid toJ hM (0) (2663) (2663) (37282)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 461 (0) (0) (5326) (37282) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (5326 : ℤ) • P2 + (37282 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 461 h2 valid toJ hM (0) (0) (5326) (37282)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 461 (0) (0) (0) (106520) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (106520 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 461 h2 valid toJ hM (0) (0) (0) (106520)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 461 (0) (0) (2663) (18641) = s45Deg2 174 369 0 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 461 h2 valid toJ hM (0) (0) (2663) (18641)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 174 369 0 0) := hdg_0.1
  set g0 : J45 (ZMod 461) := toJ (s45Deg2 174 369 0 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (2663 : ℤ) • P2 + (18641 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((2663 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (2663 : ℤ) • P1 + (2663 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5326 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (106520 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 461 (0) (0) (0) (2663) = s45Deg2 344 94 268 245 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 461 h2 valid toJ hM (0) (0) (0) (2663)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 344 94 268 245) := hdg_1.1
  set g1 : J45 (ZMod 461) := toJ (s45Deg2 344 94 268 245)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2663 : ℤ) • P3 := hdg_1.2
  have hord1 : (40 : ℤ) • g1 = 0 := by
    have hlin : (40 : ℤ) • g1 = (0 : ℤ) • ((2663 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (2663 : ℤ) • P1 + (2663 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5326 : ℤ) • P2 +
        (37282 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (106520 : ℤ) • P3) := by rw [hg1_eq]; module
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
  set a1 : ℕ := (((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ)).toNat
  have ha1_lt : a1 < 40 := by
    have hnn : 0 ≤ ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ) < (40 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) • g1 = (a1 : ℤ) • g1 :=
      by
    have hnn : 0 ≤ ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 +
        m 3) (40 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (40 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (2663 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (2663 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) • g1) +
        ((m 0) • ((2663 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (37282 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (2663 : ℤ) • P1 + (2663 : ℤ) • P2 + (37282 : ℤ) • P3) +
        (-m 1) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5326 : ℤ) • P2 + (37282 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (106520 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 461 (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) &&
      !(sieve45DivEq (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (20 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 461 (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 461 h2 valid toJ hM 20
        (by decide) (s45Deg2 344 94 268 245) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 461 (s45Deg2 174 369 0 0) && !(sieve45DivEq (s45Deg2
      174 369 0 0) s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 174 369 0 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg2 174 369 0 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg2 174 369 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 461 (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 461 h2 valid toJ hM 20
      (by decide) (s45Deg2 344 94 268 245) hvg1 (hComb.2.1 461 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 461 20 (s45Deg2 344 94 268 245)) = (20 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 20).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 461 (sieve45Add 461 (s45Deg2 174 369 0 0) (sieve45Nsmul
      461 20 (s45Deg2 344 94 268 245))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 461 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 461 (s45Deg2 174 369 0 0) (sieve45Nsmul 461 20 (s45Deg2 344 94
      268 245))) = (1 : ℤ) • g0 + (20 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 461 (s45Deg2 174 369 0 0) (sieve45Nsmul 461 20
      (s45Deg2 344 94 268 245))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (20 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 461 (s45Deg2 174 369 0 0) (sieve45Nsmul 461 20 (s45Deg2 344
        94 268 245))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q5_chk : (sieve45DivCanonical 461 (sieve45Nsmul 461 8 (s45Deg2 344 94 268 245)) &&
      !(sieve45DivEq (sieve45Nsmul 461 8 (s45Deg2 344 94 268 245)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (8 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 461 (sieve45Nsmul 461 8 (s45Deg2 344 94 268 245)) hnz_q5_chk.1
    rcases hComb.2.2.1 461 h2 valid toJ hM 8
        (by decide) (s45Deg2 344 94 268 245) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 461 8 (s45Deg2 344 94 268 245)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 461 8 (s45Deg2 344 94 268 245)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 40 → q = 2 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 40 := Nat.le_of_dvd (by omega) hqd
    have hprod : 40 = 2 * 2 * 2 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 40 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 40 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 40)
    set o1 := 40 / Nat.gcd d1 40
    have ho1_mul : o1 * Nat.gcd d1 40 = 40 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 40)
    have ho1_dvd_s : o1 ∣ 40 := dvd_trans ⟨Nat.gcd d1 40, ho1_mul.symm⟩ (by decide : 40 ∣ 40)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 40 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
        have hgeq : Nat.gcd d1 40 = 40 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 40) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 40 := dvd_trans hqd hL_dvd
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
    set r1 := (t * d1) % 40
    have hr1_lt : r1 < 40 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 40 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 40 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 40 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 40) * (u * k) := by rw [hu]; ring
        _ = 40 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 40 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 40
      have h1 : q * (t * d1) = 40 * (q * ((t * d1) / 40)) + q * r1 := by
        calc q * (t * d1) = q * (40 * ((t * d1) / 40) + r1) := by conv_lhs => rw [← hdiv]
          _ = 40 * (q * ((t * d1) / 40)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 40), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 40
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((40 * ((t * d1) / 40) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (40 : ℤ), mul_zsmul, hord1, smul_zero,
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
        have hpos : 0 < Nat.gcd d1 40 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 40) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 40) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 40 * (t * (d1 / Nat.gcd d1 40)) = t * (Nat.gcd d1 40 *
              (d1 / Nat.gcd d1 40)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 40)]
            _ = 40 * k := hk
            _ = (o1 * Nat.gcd d1 40) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 40 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 20 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 20 = 40 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 20 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 20 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 8 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 8 = 40 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (8 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((40 : ℤ) • g1) +
            (8 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (8 : ℤ) := by exact_mod_cast (by linarith : r1 = c1 * 8)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (8 : ℤ) = (40 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (40 : ℤ) + (8 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (8 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (8 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (8 : ℤ)) + (8 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (40 : ℤ) + (8 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 40 → v0 < 2 → v1 < 40 →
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
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (40 : ℤ)).toNat
    have hd1_lt : d1 < 40 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (40 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 40); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (40 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (40 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (40 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (40 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (40 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (40 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 461 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 461 a2 b2 w
        match Nat.beq r.1 461 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 461 a2 b2 w).1 461 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 461 a2 b2 w).1 ≠ 461 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 461 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 461)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 461 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 344 94 268 245, 0), (s45Deg2 104 60 182 30,
      0), (s45Deg2 221 88 215 261, 265), (s45Deg2 420 364 402 454, 178), (s45Deg2 108 173 226 33,
      330), (s45Deg2 233 455 59 164, 105)]
  have hbaby_chk : chkChain (s45Deg2 344 94 268 245) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 344 94 268 245) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 461 (s45Deg2 21 81 261 339) && sieve45DivEq (stepAdd
      (getBaby 6) (s45Deg2 344 94 268 245) 44) (s45Deg2 21 81 261 339)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 21 81 261 339) ∧ toJ (s45Deg2 21 81 261 339) = (7 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 6) (s45Deg2 344 94 268 245) 44 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 461 _ hstepB_chk.1
    rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 6) (s45Deg2 344 94 268 245) 44 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 21 81 261 339, 0), (s45Deg2 337 166 286 238,
      0), (s45Deg2 127 307 335 49, 385), (s45Deg2 110 94 128 289, 161), (s45Deg2 108 173 235 428,
      302)]
  have hgiant_chk : chkChain (s45Deg2 21 81 261 339) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 6 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((7 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((7 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 21 81 261 339) ((7 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
          0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 174 369 0 0, 0)]
  have hext_chk0 : chkChain (s45Deg2 174 369 0 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 174 369 0 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 19776262657 (BinaryTree.node 11995360166 (BinaryTree.node 3659659694
      (BinaryTree.node 1829993331 (BinaryTree.node 271806 (BinaryTree.node 451 (BinaryTree.node 0
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 382805 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2423231725 (BinaryTree.node 2273024099 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 3281404102 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 7198623229 (BinaryTree.node 4872185580 (BinaryTree.node 4121463034
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 5177638101 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 9243674348 (BinaryTree.node 8106246340 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 9298669060 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 16080398933 (BinaryTree.node 12995029897 (BinaryTree.node 12433540011
      (BinaryTree.node 12261079550 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 12691259006
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 14221280918 (BinaryTree.node 14142590778
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 14802622714 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 17701731720 (BinaryTree.node 16908927435 (BinaryTree.node
      16252015501 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 16922240591 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 19197974592 (BinaryTree.node 18490032051 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 19646969677 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 31042318068 (BinaryTree.node 26065803228 (BinaryTree.node 23368312308
      (BinaryTree.node 21885276923 (BinaryTree.node 19800038697 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 21895541778 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 25463723347
      (BinaryTree.node 23378449469 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 25487552011
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 28354883453 (BinaryTree.node 27561856036
      (BinaryTree.node 26773675589 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 28341418963
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 29183593709 (BinaryTree.node 29011776341
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 30461169994 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 38065173269 (BinaryTree.node 33268287224
      (BinaryTree.node 32572598556 (BinaryTree.node 31121318510 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 32830455507 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 36020045222
      (BinaryTree.node 35964954056 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 37157441998
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 41604009118 (BinaryTree.node 40391670394
      (BinaryTree.node 40086337561 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 41142196192
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 42840475505 (BinaryTree.node 42285543656
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 42990772573 (BinaryTree.nil)
      (BinaryTree.nil))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (19776262657, 1, 3, 46,
      0) (BinaryTree.node (11995360166, 0, 33, 0, 279) (BinaryTree.node (3659659694, 1, 28, 453,
      0) (BinaryTree.node (1829993331, 1, 13, 65, 378) (BinaryTree.node (271806, 1, 20, 0,
      0) (BinaryTree.node (451, 0, 20, 0, 0) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (382805, 1, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2423231725, 1, 19, 380,
      148) (BinaryTree.node (2273024099, 1, 31, 402,
      311) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3281404102, 0, 5, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7198623229, 1, 2, 454,
      0) (BinaryTree.node (4872185580, 0, 21, 0, 0) (BinaryTree.node (4121463034, 1, 26, 328,
      355) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (5177638101, 1, 8, 444,
      347) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (9243674348, 1, 10, 320,
      371) (BinaryTree.node (8106246340, 1, 11, 19,
      287) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9298669060, 1, 5, 409,
      0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (16080398933, 0, 6, 0,
      0) (BinaryTree.node (12995029897, 0, 13, 0, 378) (BinaryTree.node (12433540011, 0, 23, 0,
      459) (BinaryTree.node (12261079550, 0, 31, 0,
      311) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (12691259006, 0, 22, 0,
      362) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (14221280918, 1, 16, 186,
      195) (BinaryTree.node (14142590778, 0, 30, 0,
      342) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (14802622714, 1, 1, 192,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (17701731720, 0, 29, 0,
      3) (BinaryTree.node (16908927435, 1, 6, 274, 0) (BinaryTree.node (16252015501, 0, 8, 0,
      347) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (16922240591, 0, 12, 0,
      37) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19197974592, 1, 7, 212,
      0) (BinaryTree.node (18490032051, 1, 18, 365,
      281) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (19646969677, 0, 37, 0,
      385) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (31042318068, 1, 24, 275,
      272) (BinaryTree.node (26065803228, 1, 33, 249, 279) (BinaryTree.node (23368312308, 1, 4,
      261, 0) (BinaryTree.node (21885276923, 0, 26, 0, 355) (BinaryTree.node (19800038697, 0, 25,
      0, 190) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (21895541778, 1, 36, 200,
      273) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (25463723347, 0, 15, 0,
      23) (BinaryTree.node (23378449469, 0, 14, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (25487552011, 1, 37, 415,
      385) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (28354883453, 1, 34, 187,
      264) (BinaryTree.node (27561856036, 0, 11, 0, 287) (BinaryTree.node (26773675589, 1, 22, 96,
      362) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (28341418963, 0, 28, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (29183593709, 0, 34, 0,
      264) (BinaryTree.node (29011776341, 0, 32, 0,
      233) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (30461169994, 1, 39, 269,
      371) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (38065173269, 1, 38, 7,
      232) (BinaryTree.node (33268287224, 0, 7, 0, 0) (BinaryTree.node (32572598556, 0, 18, 0,
      281) (BinaryTree.node (31121318510, 0, 10, 0,
      371) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (32830455507, 0, 17, 0,
      96) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (36020045222, 1, 30, 141,
      342) (BinaryTree.node (35964954056, 1, 35, 52,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (37157441998, 1, 29, 442,
      3) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (41604009118, 1, 12, 8,
      37) (BinaryTree.node (40391670394, 0, 19, 0, 148) (BinaryTree.node (40086337561, 1, 32, 17,
      233) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (41142196192, 1, 14, 133,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (42840475505, 1, 21, 81,
      0) (BinaryTree.node (42285543656, 0, 38, 0,
      232) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (42990772573, 1, 9, 59,
      197) (BinaryTree.nil) (BinaryTree.nil))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 7)) (getBaby (c1 % 7)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 40 && Nat.testBit 0xfffffffffff7fffefff7 (c0
            * 40 + c1) &&
            sieve45DivCanonical 461 d1 && sieve45DivCanonical 461 dc && Nat.beq (sieve45DivPack 461
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 < 40 ∧ Nat.testBit 0xfffffffffff7fffefff7 (c0 * 40 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 461 dc = pk := by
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
          have hc1_lt : c1 < 40 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 7) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 7) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 461 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 461 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((7 * (c1 / 7) : ℕ) : ℤ) + ((c1 % 7 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 7
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 461 2663 369 true bst 231 ([(true,
      0x57000000df00000030007600000000004f000000c9006900c3003500160000), (true,
      0xc800000000007400d6000000280000000e000000000000007b0000), (true,
      0xc000420097000000de002b000000a8002f0000000000ba0000000000a800a1), (true,
      0xa10000000000940087003900b500af004c00000000000000000000006a)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x57000000df00000030007600000000004f000000c9006900c3003500160000), (true,
      0xc800000000007400d6000000280000000e000000000000007b0000), (true,
      0xc000420097000000de002b000000a8002f0000000000ba0000000000a800a1), (true,
      0xa10000000000940087003900b500af004c00000000000000000000006a)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 461 2663 369 true bst 295 ([(true,
      0xc4002400800000000000030082000000a20000007800a3000000bf), (true,
      0x17000000000000000000000000000000000000000000260040000000220000), (true,
      0x2e006b00c10068000c0000000000c400a300e3000300000000007600000000), (true,
      0x5000000000004b006e000000000000002e005d0000002600000000000000de)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0xc4002400800000000000030082000000a20000007800a3000000bf), (true,
      0x17000000000000000000000000000000000000000000260040000000220000), (true,
      0x2e006b00c10068000c0000000000c400a300e3000300000000007600000000), (true,
      0x5000000000004b006e000000000000002e005d0000002600000000000000de)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 461 2663 369 true bst 359 ([(true,
      0x83000000db00000000003b00000000003f0000003800520000), (true,
      0x640043009e0087000000000000009a009500000000004a0014000000a7), (true,
      0x2d0000000d00bd000000c9001f00000000000000000063005e000900000049), (true,
      0x8e000000020000007400420000002a000000d0009e0075009b000000280000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true, 0x83000000db00000000003b00000000003f0000003800520000),
      (true, 0x640043009e0087000000000000009a009500000000004a0014000000a7), (true,
      0x2d0000000d00bd000000c9001f00000000000000000063005e000900000049), (true,
      0x8e000000020000007400420000002a000000d0009e0075009b000000280000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 461 2663 369 true bst 423 ([(true,
      0x2800000051001400e500000093008e00000000003d007a00120000), (true,
      0x3d00d10000000000d500000000000000b70030000c0000001400630000), (false, 0), (false, 0),
      (false, 72), (false, 209), (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x2800000051001400e500000093008e00000000003d007a00120000), (true,
      0x3d00d10000000000d500000000000000b70030000c0000001400630000), (false, 0), (false, 0),
      (false, 72), (false, 209), (false, 5), (false, 5)]) = 38 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (2663 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 461 d) = true := by
    by_cases hxc_0 : x.val < 295
    · exact hComb.2.2.2.2.2.2.2.2.2 461 2663 369 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 231 ([(true,
                    0x57000000df00000030007600000000004f000000c9006900c3003500160000), (true,
                    0xc800000000007400d6000000280000000e000000000000007b0000), (true,
                    0xc000420097000000de002b000000a8002f0000000000ba0000000000a800a1), (true,
                    0xa10000000000940087003900b500af004c00000000000000000000006a)]) hyt_0 x y W hy
                    hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 359
    · exact hComb.2.2.2.2.2.2.2.2.2 461 2663 369 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 295 ([(true,
                    0xc4002400800000000000030082000000a20000007800a3000000bf), (true,
                    0x17000000000000000000000000000000000000000000260040000000220000), (true,
                    0x2e006b00c10068000c0000000000c400a300e3000300000000007600000000), (true,
                    0x5000000000004b006e000000000000002e005d0000002600000000000000de)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 423
    · exact hComb.2.2.2.2.2.2.2.2.2 461 2663 369 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 359 ([(true,
                    0x83000000db00000000003b00000000003f0000003800520000), (true,
                    0x640043009e0087000000000000009a009500000000004a0014000000a7), (true,
                    0x2d0000000d00bd000000c9001f00000000000000000063005e000900000049), (true,
                    0x8e000000020000007400420000002a000000d0009e0075009b000000280000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 461 2663 369 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 423 ([(true,
                    0x2800000051001400e500000093008e00000000003d007a00120000), (true,
                    0x3d00d10000000000d500000000000000b70030000c0000001400630000), (false, 0),
                    (false, 0), (false, 72), (false, 209), (false, 5), (false,
                    5)]) hyt_3 x y W hy hs (by omega) (by rw [hytlen_3]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 461 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 461 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 1 + m 2) % (2 : ℤ)) * (40 : ℤ) + (((26 : ℤ) * m 0 + (33 : ℤ) * m 1 +
      (33 : ℤ) * m 2 + m 3) % (40 : ℤ))).toNat) = c0 * 40 + c1 := by
    have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3)
        (by omega : (40 : ℤ) ≠ 0)
    have h0 : (m 1 + m 2) % (2 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ) = (c1 : ℤ) := by
      rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 40 + c1 : ℕ) : ℤ).toNat = c0 * 40 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
