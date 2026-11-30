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
# Mordell–Weil Sieve Stage 1 P2_131 (Pillar 6)

Proves `sieve45_stage1_p2_131` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_131`). -/
theorem sieve45_stage1_p2_131 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x87aec7968a5f ((((m 1 + m 2) % (2 : ℤ)) * (24 : ℤ) + (((18 : ℤ) * m 0 +
      (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 131 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 131) ≠ 0 := by decide
  have h2 : (2 : ZMod 131) ≠ 0 := by decide
  have : Fact (Nat.Prime 131) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 131) ≠ 0) := ⟨h5⟩
  rcases hgp 131 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 131 := x.val_lt
  rcases hArith 131 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 131 h2 0
  set P1 := sieve45BasisModP 131 h2 1
  set P2 := sieve45BasisModP 131 h2 2
  set P3 := sieve45BasisModP 131 h2 3
  have hkr_0 : sieve45LinComb 131 (169) (0) (0) (1014) = s45Zero := by decide +kernel
  have hk0 : (169 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1014 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 131 h2 valid toJ hM (169) (0) (0) (1014)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 131 (0) (169) (169) (3042) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (169 : ℤ) • P1 + (169 : ℤ) • P2 + (3042 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 131 h2 valid toJ hM (0) (169) (169) (3042)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 131 (0) (0) (338) (338) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (338 : ℤ) • P2 + (338 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 131 h2 valid toJ hM (0) (0) (338) (338)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 131 (0) (0) (0) (4056) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4056 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 131 h2 valid toJ hM (0) (0) (0) (4056)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 131 (0) (0) (169) (169) = s45Deg2 51 3 0 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 131 h2 valid toJ hM (0) (0) (169) (169)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 51 3 0 0) := hdg_0.1
  set g0 : J45 (ZMod 131) := toJ (s45Deg2 51 3 0 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (169 : ℤ) • P2 + (169 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((169 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1014 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (169 : ℤ) • P1 + (169 : ℤ) • P2 +
        (3042 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (338 : ℤ) • P2 +
        (338 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4056 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 131 (0) (0) (0) (169) = s45Deg2 111 53 76 73 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 131 h2 valid toJ hM (0) (0) (0) (169)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 111 53 76 73) := hdg_1.1
  set g1 : J45 (ZMod 131) := toJ (s45Deg2 111 53 76 73)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (169 : ℤ) • P3 := hdg_1.2
  have hord1 : (24 : ℤ) • g1 = 0 := by
    have hlin : (24 : ℤ) • g1 = (0 : ℤ) • ((169 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1014 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (169 : ℤ) • P1 + (169 : ℤ) • P2 +
        (3042 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (338 : ℤ) • P2 +
        (338 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (4056 : ℤ) • P3) := by rw [hg1_eq]; module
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
  set a1 : ℕ := (((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ)).toNat
  have ha1_lt : a1 < 24 := by
    have hnn : 0 ≤ ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ) < (24 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) • g1 = (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 +
        m 3) (24 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (24 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (169 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (169 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) • g1) +
        ((m 0) • ((169 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1014 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (169 : ℤ) • P1 + (169 : ℤ) • P2 + (3042 : ℤ) • P3) +
        (-m 1) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (338 : ℤ) • P2 + (338 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4056 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 131 (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) &&
      !(sieve45DivEq (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (12 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 131 (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 131 h2 valid toJ hM 12
        (by decide) (s45Deg2 111 53 76 73) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 131 (s45Deg2 51 3 0 0) && !(sieve45DivEq (s45Deg2 51 3
      0 0) s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg2 51 3 0 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg2 51 3 0 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg2 51 3 0 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 131 (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 131 h2 valid toJ hM 12
      (by decide) (s45Deg2 111 53 76 73) hvg1 (hComb.2.1 131 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 131 12 (s45Deg2 111 53 76 73)) = (12 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 12).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 131 (sieve45Add 131 (s45Deg2 51 3 0 0) (sieve45Nsmul 131
      12 (s45Deg2 111 53 76 73))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 131 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 131 (s45Deg2 51 3 0 0) (sieve45Nsmul 131 12 (s45Deg2 111 53 76
      73))) = (1 : ℤ) • g0 + (12 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 131 (s45Deg2 51 3 0 0) (sieve45Nsmul 131 12 (s45Deg2
      111 53 76 73))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (12 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 131 (s45Deg2 51 3 0 0) (sieve45Nsmul 131 12 (s45Deg2 111 53
        76 73))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 131 (sieve45Nsmul 131 8 (s45Deg2 111 53 76 73)) &&
      !(sieve45DivEq (sieve45Nsmul 131 8 (s45Deg2 111 53 76 73)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (8 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 131 (sieve45Nsmul 131 8 (s45Deg2 111 53 76 73)) hnz_q3_chk.1
    rcases hComb.2.2.1 131 h2 valid toJ hM 8
        (by decide) (s45Deg2 111 53 76 73) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 131 8 (s45Deg2 111 53 76 73)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 131 8 (s45Deg2 111 53 76 73)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 24 → q = 2 ∨ q = 3 := by
    intro q hqp hqd
    have hle : q ≤ 24 := Nat.le_of_dvd (by omega) hqd
    have hprod : 24 = 2 * 2 * 2 * 3 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 24 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 24 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 24)
    set o1 := 24 / Nat.gcd d1 24
    have ho1_mul : o1 * Nat.gcd d1 24 = 24 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 24)
    have ho1_dvd_s : o1 ∣ 24 := dvd_trans ⟨Nat.gcd d1 24, ho1_mul.symm⟩ (by decide : 24 ∣ 24)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 24 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
        have hgeq : Nat.gcd d1 24 = 24 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 24) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 24 := dvd_trans hqd hL_dvd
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
    set r1 := (t * d1) % 24
    have hr1_lt : r1 < 24 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 24 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 24 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 24 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 24) * (u * k) := by rw [hu]; ring
        _ = 24 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 24 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 24
      have h1 : q * (t * d1) = 24 * (q * ((t * d1) / 24)) + q * r1 := by
        calc q * (t * d1) = q * (24 * ((t * d1) / 24) + r1) := by conv_lhs => rw [← hdiv]
          _ = 24 * (q * ((t * d1) / 24)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 24), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 24
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((24 * ((t * d1) / 24) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (24 : ℤ), mul_zsmul, hord1, smul_zero,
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
        have hpos : 0 < Nat.gcd d1 24 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 24) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 24) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 24 * (t * (d1 / Nat.gcd d1 24)) = t * (Nat.gcd d1 24 *
              (d1 / Nat.gcd d1 24)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 24)]
            _ = 24 * k := hk
            _ = (o1 * Nat.gcd d1 24) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 24 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl
    · -- q = 2, q_rk = 2
      have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 12 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 12 = 24 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 12 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 12 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · -- q = 3, q_rk = 1
      have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 8 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 8 = 24 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (8 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((24 : ℤ) • g1) +
            (8 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (8 : ℤ) := by exact_mod_cast (by linarith : r1 = c1 * 8)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (8 : ℤ) = (24 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (24 : ℤ) + (8 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (8 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (8 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (8 : ℤ)) + (8 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (24 : ℤ) + (8 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 24 → v0 < 2 → v1 < 24 →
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
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (24 : ℤ)).toNat
    have hd1_lt : d1 < 24 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (24 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 24); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (24 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (24 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (24 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (24 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (24 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (24 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 131 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 131 a2 b2 w
            match Nat.beq r.1 131 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 131 a2 b2 w).1 131 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 131 a2 b2 w).1 ≠ 131 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 131 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 131)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 131 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 111 53 76 73, 0), (s45Deg2 29 0 53 126, 0),
      (s45Deg2 129 21 96 14, 90), (s45Deg2 29 96 67 103, 103)]
  have hbaby_chk : chkChain (s45Deg2 111 53 76 73) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 5 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 111 53 76 73) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 131 (s45Deg2 18 120 66 24) && sieve45DivEq (stepAdd
      (getBaby 4) (s45Deg2 111 53 76 73) 18) (s45Deg2 18 120 66 24)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 18 120 66 24) ∧ toJ (s45Deg2 18 120 66 24) = (5 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 4) (s45Deg2 111 53 76 73) 18 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 131 _ hstepB_chk.1
    rcases hgetBaby 4 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 4) (s45Deg2 111 53 76 73) 18 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 18 120 66 24, 0), (s45Deg2 20 92 112 108,
      0), (s45Deg2 14 2 91 89, 59), (s45Deg2 29 96 64 28, 17)]
  have hgiant_chk : chkChain (s45Deg2 18 120 66 24) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 5 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((5 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((5 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 18 120 66 24) ((5 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
          0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 51 3 0 0, 0)]
  have hext_chk0 : chkChain (s45Deg2 51 3 0 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 51 3 0 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 131357349 (BinaryTree.node 64074619 (BinaryTree.node 31492667 (BinaryTree.node
      17606 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 26546232
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 34075028 (BinaryTree.node 33140772
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 95123700
      (BinaryTree.node 88223536 (BinaryTree.node 64738401 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 88422950 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 116084721
      (BinaryTree.node 103779803 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 214373600 (BinaryTree.node 193017003 (BinaryTree.node 165439095
      (BinaryTree.node 134138224 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 180713047
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 208378340 (BinaryTree.node 201659188
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 262728192
      (BinaryTree.node 232058151 (BinaryTree.node 221154262 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 232732927 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 284186190
      (BinaryTree.node 263046040 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (131357349, 0, 23, 0,
      111) (BinaryTree.node (64074619, 0, 20, 0, 0) (BinaryTree.node (31492667, 1, 11, 91,
      7) (BinaryTree.node (17606, 1, 0, 0, 0) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (26546232, 0, 17, 0,
      48) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (34075028, 1, 18, 41,
      47) (BinaryTree.node (33140772, 0, 3, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (95123700, 0, 9, 0,
      40) (BinaryTree.node (88223536, 1, 10, 105, 0) (BinaryTree.node (64738401, 1, 1, 119,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (88422950, 0, 18, 0,
      47) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (116084721, 1, 9, 99,
      40) (BinaryTree.node (103779803, 1, 7, 3,
      60) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (214373600, 1,
      16, 96, 71) (BinaryTree.node (193017003, 1, 17, 128, 48) (BinaryTree.node (165439095, 0, 1,
      0, 0) (BinaryTree.node (134138224, 1, 2, 34,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (180713047, 1, 15, 32,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (208378340, 0, 6, 0,
      55) (BinaryTree.node (201659188, 0, 15, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (262728192, 1, 6,
      90, 55) (BinaryTree.node (232058151, 1, 23, 12, 111) (BinaryTree.node (221154262, 0, 11, 0,
      7) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (232732927, 0, 4, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (284186190, 0, 2, 0,
      0) (BinaryTree.node (263046040, 1, 13, 40,
      104) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 5)) (getBaby (c1 % 5)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 24 && Nat.testBit 0x87aec7968a5f (c0 * 24 +
            c1) &&
            sieve45DivCanonical 131 d1 && sieve45DivCanonical 131 dc && Nat.beq (sieve45DivPack 131
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 < 24 ∧ Nat.testBit 0x87aec7968a5f (c0 * 24 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 131 dc = pk := by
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
          have hc1_lt : c1 < 24 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 5) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 5) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 131 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 131 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((5 * (c1 / 5) : ℕ) : ℤ) + ((c1 % 5 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 5
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 131357349 (BinaryTree.node 55119710 (BinaryTree.node 31492667 (BinaryTree.node
      32301 (BinaryTree.node 17606 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 26789 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 26546232
      (BinaryTree.node 12596204 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 34075028 (BinaryTree.node 33140772 (BinaryTree.node 32916989 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 52061386 (BinaryTree.node 39303613
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 88422950
      (BinaryTree.node 75628982 (BinaryTree.node 64738401 (BinaryTree.node 64074619 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 88223536 (BinaryTree.node 82439832
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 112845401
      (BinaryTree.node 103779803 (BinaryTree.node 95123700 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 121045258 (BinaryTree.node 116084721 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 221154262 (BinaryTree.node 183960585
      (BinaryTree.node 165439095 (BinaryTree.node 162659806 (BinaryTree.node 134138224
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 180713047
      (BinaryTree.node 175754526 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 208378340 (BinaryTree.node 201659188 (BinaryTree.node 193017003
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 214373600
      (BinaryTree.node 208590790 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 262728192 (BinaryTree.node 241694102 (BinaryTree.node 232732927
      (BinaryTree.node 232058151 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 257488567 (BinaryTree.node 244745094 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 263869727 (BinaryTree.node 263647324 (BinaryTree.node
      263046040 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 284186190
      (BinaryTree.node 270266754 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 131 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 131 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 131)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 131)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 131 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 131 _ hchk.1.1.1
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
  have hd0_in : sieve45BSTMem bstDgs (sieve45DivPack 131 s45Zero) = true := by decide +kernel
  have hd1_in : sieve45BSTMem bstDgs (sieve45DivPack 131 (s45Deg2 51 3 0 0)) = true := by
    decide +kernel
  let fullChain0 : List (Sieve45Div × Nat) := [(s45Deg2 111 53 76 73, 0), (s45Deg2 29 0 53 126, 0),
      (s45Deg2 129 21 96 14, 90), (s45Deg2 29 96 67 103, 103), (s45Deg2 18 120 66 24, 18),
      (s45Deg2 45 72 89 92, 55), (s45Deg2 129 116 27 120, 113), (s45Deg2 78 66 22 78, 73),
      (s45Deg2 14 2 40 42, 26), (s45Deg2 20 92 112 108, 58), (s45Deg2 61 3 48 98, 7),
      (s45Deg2 74 115 0 0, 114), (s45Deg2 61 3 83 33, 74), (s45Deg2 20 92 19 23, 100),
      (s45Deg2 14 2 91 89, 125), (s45Deg2 78 66 109 53, 71), (s45Deg2 129 116 104 11, 6),
      (s45Deg2 45 72 42 39, 44), (s45Deg2 18 120 65 107, 4), (s45Deg2 29 96 64 28, 40),
      (s45Deg2 129 21 35 117, 67), (s45Deg2 29 0 78 5, 72), (s45Deg2 111 53 55 58, 34)]
  let fullChain1 : List (Sieve45Div × Nat) := [(s45Deg2 34 54 103 28, 119), (s45Deg2 118 59 86 59,
      86), (s45Deg2 75 37 62 17, 21), (s45Deg2 94 16 48 117, 76), (s45Deg2 35 90 107 81, 83),
      (s45Deg2 93 79 112 116, 63), (s45Deg2 30 55 20 46, 61), (s45Deg2 90 118 86 36, 80),
      (s45Deg2 118 58 82 51, 10), (s45Deg2 13 122 30 39, 65), (s45Deg2 4 17 0 14, 69),
      (s45Deg2 64 73 0 0, 119), (s45Deg2 4 17 0 117, 130), (s45Deg2 13 122 101 92, 19),
      (s45Deg2 118 58 49 80, 45), (s45Deg2 90 118 45 95, 66), (s45Deg2 30 55 111 85, 9),
      (s45Deg2 93 79 19 15, 43), (s45Deg2 35 90 24 50, 123), (s45Deg2 94 16 83 14, 98),
      (s45Deg2 75 37 69 114, 50), (s45Deg2 118 59 45 72, 3), (s45Deg2 34 54 28 103, 111)]
  have hfc0_chk : chkChainIn (s45Deg2 111 53 76 73) fullChain0 s45Zero = true := by decide +kernel
  have hfc1_chk : chkChainIn (s45Deg2 111 53 76 73) fullChain1 (s45Deg2 51 3 0 0) = true := by
    decide +kernel
  have hfc0_len : fullChain0.length = 23 := by decide +kernel
  have hfc1_len : fullChain1.length = 23 := by decide +kernel
  have hex_in : ∀ k0 k1 : ℕ, k0 < 2 → k1 < 24 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      (k0 : ℤ) • g0 + (k1 : ℤ) • g1 ∧ sieve45BSTMem bstDgs (sieve45DivPack 131 dc) = true := by
    intro k0 k1 hk0 hk1; rcases (by omega : k0 = 0 ∨ k0 = 1) with rfl | rfl
    · cases k1 with
      | zero =>
        exact ⟨s45Zero, hM.1, by simp only [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero], hd0_in⟩
      | succ j =>
        have hj : j < fullChain0.length := by rw [hfc0_len]; omega
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 + ((0 : ℕ) : ℤ) • g1 := by
          simp only [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero]
        simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 111 53 76 73) g1 hvg1 rfl fullChain0
            s45Zero (((0 : ℕ) : ℤ) • g0) 0 hfc0_chk hM.1 h0z j hj
    · cases k1 with
      | zero =>
        exact ⟨s45Deg2 51 3 0 0, hvg0, by
            simp only [Nat.cast_one, one_zsmul, Nat.cast_zero, zero_zsmul, add_zero]; rfl, hd1_in⟩
      | succ j =>
        have hj : j < fullChain1.length := by rw [hfc1_len]; omega
        have h0z : toJ (s45Deg2 51 3 0 0) = ((1 : ℕ) : ℤ) • g0 + ((0 : ℕ) : ℤ) • g1 := by
          simp only [Nat.cast_one, one_zsmul, Nat.cast_zero, zero_zsmul, add_zero]; rfl
        simpa only [Nat.zero_add] using hchkChainIn (s45Deg2 111 53 76 73) g1 hvg1 rfl fullChain1
            (s45Deg2 51 3 0 0) (((1 : ℕ) : ℤ) • g0) 0 hfc1_chk hvg0 h0z j hj
  let segs : List (Bool × ℕ × Sieve45YTree) := [(true, 0, [(false, 5), (false, 5), (false, 5),
      (false, 25), (false, 0), (false, 7)]), (false, 6, [(false, 58)]), (true, 7, [(false, 13),
      (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)]), (false, 14,
      [(false, 63), (false, 0)]), (true, 16, [(false, 56), (false, 17), (false, 0), (false, 15),
      (false, 0), (false, 0)]), (false, 22, [(true,
      0x2e0000000000000021002e0000000000000000000000000000000000000000), (false, 13)]), (true, 39,
      [(false, 53), (false, 0), (false, 0), (false, 0)]), (false, 43, [(false, 56), (false, 0),
      (false, 0), (false, 0), (false, 23)]), (true, 48, [(false, 42), (false, 0), (false, 44)]),
      (false, 51, [(false, 39), (false, 32)]), (true, 53, [(false, 58), (false, 0)]), (false, 55,
      [(false, 11)]), (true, 56, [(false, 2)]), (false, 57, [(false, 61), (false, 0), (false,
      15)]), (true, 60, [(false, 13), (false, 0), (false, 0), (false, 0), (false, 0)]), (false, 65,
      [(false, 60), (false, 0), (false, 0), (false, 12), (false, 0)]), (true, 70, [(false, 34)]),
      (false, 71, [(false, 55), (false, 0), (false, 0), (false, 0)]), (true, 75, [(false, 35)]),
      (false, 76, [(false, 45), (false, 0), (false, 0)]), (true, 79, [(true,
      0x3700380000000000000035000000000025003e0000001300000019001b), (false, 0), (false, 0),
      (false, 6), (false, 3), (false, 0), (false, 0), (false, 21), (false, 30)]), (false, 103,
      [(false, 16), (false, 26), (false, 0), (false, 42), (false, 0), (false, 58), (false, 0),
      (false, 0), (false, 37), (false, 0), (false, 0), (false, 0), (false, 53), (false, 17)]),
      (true, 117, [(false, 50), (false, 0), (false, 0), (false, 0), (false, 0)]), (false, 122,
      [(false, 26), (false, 0), (false, 55), (false, 0)]), (true, 126, [(false, 1), (false, 0),
      (false, 39), (false, 5), (false, 5)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 131 169 105 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 131) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 0 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 131) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree
        131 169 105 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 131 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 131 169 105 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
    clear * -; intro xs; induction xs with
    | nil => intro pos hc _ hlo' hhi'; simp only [Nat.beq_eq] at hc; omega
    | cons hd tl ih =>
      intro pos hc ha hlo' hhi'
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc ha
      rcases hc with ⟨rfl, hctl⟩
      by_cases hlt : x.val < hd.2.1 + sieve45YTreeLen hd.2.2
      · exact ⟨hd, hlo', hlt, ha.1⟩
      · exact ih (hd.2.1 + sieve45YTreeLen hd.2.2) hctl ha.2 (Nat.le_of_not_lt hlt) hhi'
  rcases hfind_seg segs 0 hcov_segs hall_segs hlo hhi with ⟨⟨w_seg, cx_seg, yt_seg⟩, hcx0, hcx1,
      hyt_ok⟩
  rcases hComb.2.2.2.2.2.2.2.2.2 131 169 105 h2 valid toJ hM
      (by
          decide)
            (by
                decide) w_seg (if w_seg then bst else bstDgs) cx_seg yt_seg hyt_ok x y W hy hs hcx0
                  hcx1 hW with ⟨d, hvd, hjd, hmem⟩
  cases w_seg with
  | false =>
    rw [if_neg Bool.false_ne_true] at hmem
    rcases hex_in a0 a1 ha0_lt ha1_lt with ⟨dc, hvdc, hjdc, hmem_dc⟩
    have hd_eq : dc = d := hM.2.2.2.2.2.1 dc d hvdc hvd (hjdc.trans (hphi_m.symm.trans hjd.symm))
    rw [← hd_eq, hmem_dc] at hmem; cases hmem
  | true =>
    rw [if_pos rfl] at hmem
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 131 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
        hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 131 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
    have hcode : ((((m 1 + m 2) % (2 : ℤ)) * (24 : ℤ) + (((18 : ℤ) * m 0 + (7 : ℤ) * m 1 +
        (23 : ℤ) * m 2 + m 3) % (24 : ℤ))).toNat) = c0 * 24 + c1 := by
      have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (2 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3)
          (by omega : (24 : ℤ) ≠ 0)
      have h0 : (m 1 + m 2) % (2 : ℤ) = (c0 : ℤ) := by
        rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : ((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ) = (c1 : ℤ) := by
        rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 24 + c1 : ℕ) : ℤ).toNat = c0 * 24 + c1)
    rw [hcode]; exact hbit

end SingmastersConjecture
