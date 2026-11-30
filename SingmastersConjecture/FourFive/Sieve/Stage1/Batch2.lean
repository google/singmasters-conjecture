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
# Mordell–Weil Sieve Stage 1 Batch2 (Pillar 6)

Proves `sieve45_stage1_batch_2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch2`). -/
theorem sieve45_stage1_batch_2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xf72af7acfffeefc7bf733 ((((m 2) % (2 : ℤ)) * (42 : ℤ) + (((22 : ℤ) * m 0 +
      (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = true ∧
    Nat.testBit 0xceffff ((((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 +
      m 3) % (24 : ℤ)).toNat) = true ∧
    Nat.testBit 0x9f2 ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ)).toNat) =
      true :=
  by
  have hp_157 : Nat.testBit 0xf72af7acfffeefc7bf733 ((((m 2) % (2 : ℤ)) * (42 : ℤ) +
      (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = true := by
    have hp : Sieve45GoodPrime 157 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 157) ≠ 0 := by decide
    have h2 : (2 : ZMod 157) ≠ 0 := by decide
    have : Fact (Nat.Prime 157) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 157) ≠ 0) := ⟨h5⟩
    rcases hgp 157 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 157 := x.val_lt
    rcases hArith 157 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 157 h2 0
    set P1 := sieve45BasisModP 157 h2 1
    set P2 := sieve45BasisModP 157 h2 2
    set P3 := sieve45BasisModP 157 h2 3
    have hkr_0 : sieve45LinComb 157 (323) (0) (0) (6460) = s45Zero := by decide +kernel
    have hk0 : (323 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (6460 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 157 h2 valid toJ hM (323) (0) (0) (6460)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 157 (0) (323) (0) (12274) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (323 : ℤ) • P1 + (0 : ℤ) • P2 + (12274 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 157 h2 valid toJ hM (0) (323) (0) (12274)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 157 (0) (0) (646) (5168) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (646 : ℤ) • P2 + (5168 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 157 h2 valid toJ hM (0) (0) (646) (5168)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 157 (0) (0) (0) (13566) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (13566 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 157 h2 valid toJ hM (0) (0) (0) (13566)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 157 (0) (0) (323) (2584) = s45Deg1 76 0 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 157 h2 valid toJ hM (0) (0) (323) (2584)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg1 76 0) := hdg_0.1
    set g0 : J45 (ZMod 157) := toJ (s45Deg1 76 0)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (323 : ℤ) • P2 + (2584 : ℤ) • P3 := hdg_0.2
    have hord0 : (2 : ℤ) • g0 = 0 := by
      have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((323 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (6460 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (323 : ℤ) • P1 + (0 : ℤ) • P2 +
          (12274 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (646 : ℤ) • P2 +
          (5168 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (13566 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    have hdge_1 : sieve45LinComb 157 (0) (0) (0) (323) = s45Deg2 30 106 129 20 := by decide +kernel
    have hdg_1 := hComb.2.2.2.2.1 157 h2 valid toJ hM (0) (0) (0) (323)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
    rw [hdge_1] at hdg_1
    have hvg1 : valid (s45Deg2 30 106 129 20) := hdg_1.1
    set g1 : J45 (ZMod 157) := toJ (s45Deg2 30 106 129 20)
    have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (323 : ℤ) • P3 := hdg_1.2
    have hord1 : (42 : ℤ) • g1 = 0 := by
      have hlin : (42 : ℤ) • g1 = (0 : ℤ) • ((323 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (6460 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (323 : ℤ) • P1 + (0 : ℤ) • P2 +
          (12274 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (646 : ℤ) • P2 +
          (5168 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (13566 : ℤ) • P3) := by rw [hg1_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := ((m 2) % (2 : ℤ)).toNat
    have ha0_lt : a0 < 2 := by
      have hnn : 0 ≤ (m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (m 2) % (2 : ℤ) < (2 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : (m 2) • g0 = (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ (m 2) % (2 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = (m 2) % (2 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (m 2) (2 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set a1 : ℕ := (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ)).toNat
    have ha1_lt : a1 < 42 := by
      have hnn : 0 ≤ ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) < (42 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha1_smul : ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) • g1 = (a1 : ℤ) • g1 :=
        by
      have hnn : 0 ≤ ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a1 : ℤ) = ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 +
          m 3) (42 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hphi_m : (323 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
      have h1 : (323 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          ((m 2) • g0 + ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) • g1) +
          ((m 0) • ((323 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (6460 : ℤ) • P3) +
          (m 1) • ((0 : ℤ) • P0 + (323 : ℤ) • P1 + (0 : ℤ) • P2 + (12274 : ℤ) • P3) +
          ((0 : ℤ)) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (646 : ℤ) • P2 + (5168 : ℤ) • P3) + (-m 0 +
          -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (13566 : ℤ) • P3)) := by
        rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_0_1_chk : (sieve45DivCanonical 157 (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) &&
        !(sieve45DivEq (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2_0_1 : (21 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
      have hne := hComb.2.1 157 (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) hnz_q2_0_1_chk.1
      rcases hComb.2.2.1 157 h2 valid toJ hM 21
          (by decide) (s45Deg2 30 106 129 20) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
    have hnz_q2_1_0_chk : (sieve45DivCanonical 157 (s45Deg1 76 0) && !(sieve45DivEq (s45Deg1 76 0)
        s45Zero)) = true := by decide +kernel
    have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
        (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
      have h1 : sieve45DivEq (s45Deg1 76 0) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
    have hv_q2_1_1_p0 : valid (s45Deg1 76 0) := hvg0
    have hj_q2_1_1_p0 : toJ (s45Deg1 76 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
    have hc_q2_1_1_p1 : sieve45DivCanonical 157 (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) =
        true := by decide +kernel
    have h_q2_1_1_p1 := hComb.2.2.1 157 h2 valid toJ hM 21
        (by decide) (s45Deg2 30 106 129 20) hvg1 (hComb.2.1 157 _ hc_q2_1_1_p1)
    have hv_q2_1_1_p1 : valid (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) := h_q2_1_1_p1.1
    have hj_q2_1_1_p1 : toJ (sieve45Nsmul 157 21 (s45Deg2 30 106 129 20)) = (21 : ℤ) • g1 := by
      rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 21).symm
    have hc_q2_1_1_c1 : sieve45DivCanonical 157 (sieve45Add 157 (s45Deg1 76 0) (sieve45Nsmul 157 21
        (s45Deg2 30 106 129 20))) = true := by decide +kernel
    have h_q2_1_1_c1 :=
        hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 157 _ hc_q2_1_1_c1)
    have hj_q2_1_1_c1 : toJ (sieve45Add 157 (s45Deg1 76 0) (sieve45Nsmul 157 21 (s45Deg2 30 106 129
        20))) = (1 : ℤ) • g0 + (21 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
    have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 157 (s45Deg1 76 0) (sieve45Nsmul 157 21 (s45Deg2
        30 106 129 20))) s45Zero = false := by decide +kernel
    have hnz_q2_1_1 : (1 : ℤ) • g0 + (21 : ℤ) • g1 ≠ 0 := by
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
        (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
      have h1 : sieve45DivEq (sieve45Add 157 (s45Deg1 76 0) (sieve45Nsmul 157 21 (s45Deg2 30 106 129
          20))) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
    have hnz_q3_chk : (sieve45DivCanonical 157 (sieve45Nsmul 157 14 (s45Deg2 30 106 129 20)) &&
        !(sieve45DivEq (sieve45Nsmul 157 14 (s45Deg2 30 106 129 20)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (14 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 157 (sieve45Nsmul 157 14 (s45Deg2 30 106 129 20)) hnz_q3_chk.1
      rcases hComb.2.2.1 157 h2 valid toJ hM 14
          (by decide) (s45Deg2 30 106 129 20) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 157 14 (s45Deg2 30 106 129 20)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 157 14 (s45Deg2 30 106 129 20)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hnz_q7_chk : (sieve45DivCanonical 157 (sieve45Nsmul 157 6 (s45Deg2 30 106 129 20)) &&
        !(sieve45DivEq (sieve45Nsmul 157 6 (s45Deg2 30 106 129 20)) s45Zero)) = true := by
          decide +kernel
    have hnz_q7 : (6 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
      have hne := hComb.2.1 157 (sieve45Nsmul 157 6 (s45Deg2 30 106 129 20)) hnz_q7_chk.1
      rcases hComb.2.2.1 157 h2 valid toJ hM 6
          (by decide) (s45Deg2 30 106 129 20) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 157 6 (s45Deg2 30 106 129 20)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 157 6 (s45Deg2 30 106 129 20)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 42 → q = 2 ∨ q = 3 ∨ q = 7 := by
      intro q hqp hqd
      have hle : q ≤ 42 := Nat.le_of_dvd (by omega) hqd
      have hprod : 42 = 2 * 3 * 7 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with ((h0 | h1) | h2)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
    have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 42 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
        d0 = 0 ∧ d1 = 0 := by
      intro d0 d1 hd0 hd1 h0; by_contra hne
      set o0 := 2 / Nat.gcd d0 2
      have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
      have ho0_dvd_s : o0 ∣ 42 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 42)
      set o1 := 42 / Nat.gcd d1 42
      have ho1_mul : o1 * Nat.gcd d1 42 = 42 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 42)
      have ho1_dvd_s : o1 ∣ 42 := dvd_trans ⟨Nat.gcd d1 42, ho1_mul.symm⟩ (by decide : 42 ∣ 42)
      set L := Nat.lcm o0 o1
      have hL_dvd : L ∣ 42 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
          have hgeq : Nat.gcd d1 42 = 42 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
          exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 42) hd1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
      have hqs : q ∣ 42 := dvd_trans hqd hL_dvd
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
        have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d0 : ℕ) : ℤ) = ((2 * ((t * d0) / 2) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (2 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add]
      set r1 := (t * d1) % 42
      have hr1_lt : r1 < 42 := Nat.mod_lt _ (by omega)
      have hsdvd1 : 42 ∣ q * (t * d1) := by
        rcases ho1_dvd_L with ⟨u, hu⟩
        rcases Nat.gcd_dvd_left d1 42 with ⟨k, hk⟩
        exact ⟨u * k, by
            calc q * (t * d1) = L * (Nat.gcd d1 42 * k) := by
                  (conv_lhs => rw [← mul_assoc, hqt, hk])
          _ = (o1 * Nat.gcd d1 42) * (u * k) := by rw [hu]; ring
          _ = 42 * (u * k) := by rw [ho1_mul]⟩
      have hqr1 : 42 ∣ q * r1 := by
        have hdiv := Nat.div_add_mod (t * d1) 42
        have h1 : q * (t * d1) = 42 * (q * ((t * d1) / 42)) + q * r1 := by
          calc q * (t * d1) = q * (42 * ((t * d1) / 42) + r1) := by conv_lhs => rw [← hdiv]
            _ = 42 * (q * ((t * d1) / 42)) + q * r1 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d1) / 42), rfl⟩).mp (h1 ▸ hsdvd1)
      have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
        have hdiv := Nat.div_add_mod (t * d1) 42
        have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d1 : ℕ) : ℤ) = ((42 * ((t * d1) / 42) : ℕ) : ℤ) + (r1 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (42 : ℤ), mul_zsmul, hord1, smul_zero,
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
          have hpos : 0 < Nat.gcd d1 42 := Nat.gcd_pos_of_pos_right d1 (by omega)
          have hcop : Nat.Coprime (d1 / Nat.gcd d1 42) o1 := by
            simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o1 ∣ t * (d1 / Nat.gcd d1 42) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
            calc Nat.gcd d1 42 * (t * (d1 / Nat.gcd d1 42)) = t * (Nat.gcd d1 42 *
                (d1 / Nat.gcd d1 42)) := by ring
              _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 42)]
              _ = 42 * k := hk
              _ = (o1 * Nat.gcd d1 42) * k := by rw [ho1_mul]
              _ = Nat.gcd d1 42 * (o1 * k) := by ring)⟩
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
        have := hqp.two_le; nlinarith
      rcases hq_fac q hqp hqs with rfl | rfl | rfl
      · -- q = 2, q_rk = 2
        have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
        rcases hdvd_0 with ⟨c0, hc0⟩
        have hc0_lt : c0 < 2 := by omega
        have hdvd_1 : 21 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 21 = 42 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 2 := by omega
        have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
        have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
        rcases hc0_cases with rfl | rfl
        · rcases hc1_cases with rfl | rfl
          · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 21 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_1 hr_sum0
        · rcases hc1_cases with rfl | rfl
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 0 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
            exact hnz_q2_1_0 hr_sum0
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 21 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1 hr_sum0
      · -- q = 3, q_rk = 1
        have hr0_z : r0 = 0 := by
          have hcop : Nat.Coprime 2 3 := by decide
          exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
        have hdvd_1 : 14 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 3) (by rw [show 3 * 14 = 42 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 3 := by omega
        have hc_pos : 0 < c1 := by
          by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
        have hr_last0 : (r1 : ℤ) • g1 = 0 := by
          simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (14 : ℤ) • g1 = 0 := by
          have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
          have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((42 : ℤ) • g1) +
              (14 : ℤ) • g1 := by
            have hrc : (r1 : ℤ) = (c1 : ℤ) * (14 : ℤ) := by
              exact_mod_cast (by linarith : r1 = c1 * 14)
            have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (14 : ℤ) = (42 : ℤ) := by decide
            have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (42 : ℤ) + (14 : ℤ) := by
              calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (14 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (14 : ℤ) := by rw [hkmz]
                _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (14 : ℤ)) + (14 : ℤ) := by ring
                _ = (((k * c1) / 3 : ℕ) : ℤ) * (42 : ℤ) + (14 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
      · -- q = 7, q_rk = 1
        have hr0_z : r0 = 0 := by
          have hcop : Nat.Coprime 2 7 := by decide
          exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
        have hdvd_1 : 6 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 7) (by rw [show 7 * 6 = 42 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 7 := by omega
        have hc_pos : 0 < c1 := by
          by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
        have hr_last0 : (r1 : ℤ) • g1 = 0 := by
          simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
        have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
        rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (6 : ℤ) • g1 = 0 := by
          have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
          have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((42 : ℤ) • g1) +
              (6 : ℤ) • g1 := by
            have hrc : (r1 : ℤ) = (c1 : ℤ) * (6 : ℤ) := by
              exact_mod_cast (by linarith : r1 = c1 * 6)
            have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (7 : ℤ) * (6 : ℤ) = (42 : ℤ) := by decide
            have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (42 : ℤ) + (6 : ℤ) := by
              calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (6 : ℤ) := by rw [hrc]; ring
                _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (6 : ℤ) := by rw [hkmz]
                _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (6 : ℤ)) + (6 : ℤ) := by ring
                _ = (((k * c1) / 7 : ℕ) : ℤ) * (42 : ℤ) + (6 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q7 h1
    have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 42 → v0 < 2 → v1 < 42 →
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
      set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (42 : ℤ)).toNat
      have hd1_lt : d1 < 42 := by
        have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (42 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 42); omega
      have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
        have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (42 : ℤ) ≠ 0)
        have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (42 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (42 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
      · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (42 : ℤ) ≠ 0)
        have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (42 : ℤ) = 0 := by omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 157 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 157 a2 b2 w
          match Nat.beq r.1 157 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 157 a2 b2 w).1 157 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 157 a2 b2 w).1 ≠ 157 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 157 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 157)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 157 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 30 106 129 20, 0), (s45Deg2 41 71 155 9,
        0), (s45Deg2 45 140 104 63, 106), (s45Deg2 132 33 156 147, 8), (s45Deg2 119 12 137 118,
        105), (s45Deg2 130 57 25 138, 118)]
    have hbaby_chk : chkChain (s45Deg2 30 106 129 20) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have :=
            hchkChain (s45Deg2 30 106 129 20) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 157 (s45Deg2 97 132 57 1) && sieve45DivEq (stepAdd
        (getBaby 6) (s45Deg2 30 106 129 20) 105) (s45Deg2 97 132 57 1)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 97 132 57 1) ∧ toJ (s45Deg2 97 132 57 1) = (7 : ℤ) • g1 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 6) (s45Deg2 30 106 129 20) 105 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 157 _ hstepB_chk.1
      rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 6) (s45Deg2 30 106 129 20) 105 hvb hvg1 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 97 132 57 1, 0), (s45Deg2 39 68 149 91,
        0), (s45Deg2 34 139 0 0, 140), (s45Deg2 39 68 8 66, 110), (s45Deg2 97 132 100 156, 131)]
    have hgiant_chk : chkChain (s45Deg2 97 132 57 1) giantTail s45Zero = true := by decide +kernel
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
            hchkChain (s45Deg2 97 132 57 1) ((7 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 76 0, 0)]
    have hext_chk0 : chkChain (s45Deg1 76 0) extTail0 s45Zero = true := by decide +kernel
    let getExt0 (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
    have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg1 76 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
            (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
        simpa only [getExt0, Nat.zero_add] using this
    let bst : Sieve45NatBST :=
        BinaryTree.node 289459715 (BinaryTree.node 109988703 (BinaryTree.node 66401164
        (BinaryTree.node 1602022 (BinaryTree.node 77 (BinaryTree.node 0 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.node 46507 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 19632140 (BinaryTree.node 17506849 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 38753542 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 98860904
        (BinaryTree.node 80618903 (BinaryTree.node 76919242 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 80937966 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 101888939
        (BinaryTree.node 99775089 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 105283229
        (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 170442816 (BinaryTree.node 156287512
        (BinaryTree.node 133736027 (BinaryTree.node 114712056 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 151445460 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 162894088
        (BinaryTree.node 162233487 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 169732206
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 224788446 (BinaryTree.node 206794935
        (BinaryTree.node 191769790 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 219377783
        (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 255645495 (BinaryTree.node 225018462
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 261156101 (BinaryTree.nil)
        (BinaryTree.nil)))))) (BinaryTree.node 477786769 (BinaryTree.node 404726405 (BinaryTree.node
        365123014 (BinaryTree.node 350385481 (BinaryTree.node 322045693 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.node 355868329 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 386732376 (BinaryTree.node 386518710 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 392117975 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 448625296
        (BinaryTree.node 441088836 (BinaryTree.node 419723742 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 441807868 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 455230584
        (BinaryTree.node 449295741 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 460050940
        (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 545134042 (BinaryTree.node 509632697
        (BinaryTree.node 496820854 (BinaryTree.node 486332553 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 501513419 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 512668316
        (BinaryTree.node 511758475 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 530906835
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 576046652 (BinaryTree.node 572749478
        (BinaryTree.node 571548130 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 572829300
        (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 606213679 (BinaryTree.node 593997661
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
    let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (289459715, 1, 29, 0,
        26) (BinaryTree.node (109988703, 0, 33, 0, 9) (BinaryTree.node (66401164, 0, 15, 0,
        10) (BinaryTree.node (1602022, 1, 12, 0, 23) (BinaryTree.node (77, 1, 0, 0,
        0) (BinaryTree.node (0, 0, 0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (46507, 0, 21, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19632140, 0, 10, 0,
        139) (BinaryTree.node (17506849, 1, 15, 0,
        10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (38753542, 0, 38, 0,
        48) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (98860904, 1, 8, 0,
        20) (BinaryTree.node (80618903, 0, 1, 0, 0) (BinaryTree.node (76919242, 1, 9, 0,
        43) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (80937966, 1, 5, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (101888939, 1, 35, 0,
        0) (BinaryTree.node (99775089, 1, 18, 0,
        68) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (105283229, 0, 17, 0,
        14) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (170442816, 0, 30, 0,
        116) (BinaryTree.node (156287512, 0, 20, 0, 142) (BinaryTree.node (133736027, 1, 40, 0,
        102) (BinaryTree.node (114712056, 1, 20, 0,
        142) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (151445460, 0, 37, 0,
        73) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (162894088, 1, 19, 0,
        41) (BinaryTree.node (162233487, 0, 26, 0,
        40) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (169732206, 1, 4, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (224788446, 1, 3, 0,
        0) (BinaryTree.node (206794935, 0, 13, 0, 113) (BinaryTree.node (191769790, 1, 25, 0,
        117) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (219377783, 1, 1, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (255645495, 0, 28, 0,
        0) (BinaryTree.node (225018462, 1, 36, 0,
        86) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (261156101, 0, 34, 0,
        148) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (477786769, 1, 2, 0,
        0) (BinaryTree.node (404726405, 0, 29, 0, 26) (BinaryTree.node (365123014, 0, 39, 0,
        14) (BinaryTree.node (350385481, 0, 8, 0, 20) (BinaryTree.node (322045693, 1, 13, 0,
        113) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (355868329, 0, 14, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (386732376, 1, 39, 0,
        14) (BinaryTree.node (386518710, 1, 6, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (392117975, 1, 41, 0,
        89) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (448625296, 1, 23, 0,
        45) (BinaryTree.node (441088836, 0, 12, 0, 23) (BinaryTree.node (419723742, 1, 17, 0,
        14) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (441807868, 1, 38, 0,
        48) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (455230584, 0, 22, 0,
        79) (BinaryTree.node (449295741, 0, 16, 0,
        126) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (460050940, 0, 5, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (545134042, 0, 27, 0,
        135) (BinaryTree.node (509632697, 1, 7, 0, 0) (BinaryTree.node (496820854, 1, 22, 0,
        79) (BinaryTree.node (486332553, 0, 31, 0,
        29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (501513419, 0, 9, 0,
        43) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (512668316, 1, 34, 0,
        148) (BinaryTree.node (511758475, 1, 24, 0,
        16) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (530906835, 0, 41, 0,
        89) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (576046652, 1, 31, 0,
        29) (BinaryTree.node (572749478, 0, 4, 0, 0) (BinaryTree.node (571548130, 0, 19, 0,
        41) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (572829300, 0, 40, 0,
        102) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (606213679, 0, 35, 0,
        0) (BinaryTree.node (593997661, 1, 27, 0,
        135) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
            let d1 := stepAdd (getGiant (c1 / 7)) (getBaby (c1 % 7)) w1
            let dc := stepAdd (getExt0 c0) d1 w0
            Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 42 && Nat.testBit 0xf72af7acfffeefc7bf733
              (c0 * 42 + c1) &&
              sieve45DivCanonical 157 d1 && sieve45DivCanonical 157 dc && Nat.beq (sieve45DivPack
                157 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 < 42 ∧ Nat.testBit 0xf72af7acfffeefc7bf733 (c0 * 42 + c1) = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
            (c1 : ℤ) • g1 ∧ sieve45DivPack 157 dc = pk := by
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
            have hc1_lt : c1 < 42 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
            rcases hgetGiant (c1 / 7) (by omega) with ⟨hvg, hjg⟩
            rcases hgetBaby (c1 % 7) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
            rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 157 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
            rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
            rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 157 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
            refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((7 * (c1 / 7) : ℕ) : ℤ) + ((c1 % 7 : ℕ) : ℤ) = (c1 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c1 7
            rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 157 323 63 true bst 0 ([(true,
        0x3300000043000000100041004d00000027003b000000400019000500050005), (true,
        0x2500000000000d00320009004400390042004b001200000000000000000047), (true,
        0x2100040000002e000000000010001800000000000000110033000c00010000), (true,
        0x4b0047004c000000000000000000400000000a0000001700200000)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x3300000043000000100041004d00000027003b000000400019000500050005), (true,
        0x2500000000000d00320009004400390042004b001200000000000000000047), (true,
        0x2100040000002e000000000010001800000000000000110033000c00010000), (true,
        0x4b0047004c000000000000000000400000000a0000001700200000)]) = 64 := by decide
    have hyt_1 : sieve45CheckM1Tree 157 323 63 true bst 64 ([(true,
        0x14000b001e00000008002a00000036002e0000003b000000170001000d0000), (true,
        0x2800000007000000000000001700110042003c0016004100000000), (true,
        0x6000000000015002b000000460000), (true,
        0xf00070000004e002e002100000000000000270000003e0011002d)]) = true := by decide +kernel
    have hytlen_1 : sieve45YTreeLen ([(true,
        0x14000b001e00000008002a00000036002e0000003b000000170001000d0000), (true,
        0x2800000007000000000000001700110042003c0016004100000000), (true,
        0x6000000000015002b000000460000), (true,
        0xf00070000004e002e002100000000000000270000003e0011002d)]) = 64 := by decide
    have hyt_2 : sieve45CheckM1Tree 157 323 63 true bst 128 ([(true,
        0x4e004600490000003f0018002400000036000000000023000000000000), (false, 0), (false, 0),
        (false, 39), (false, 8), (false, 0), (false, 4), (false, 16), (false, 0), (false, 0),
        (false, 6), (false, 0), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_2 : sieve45YTreeLen ([(true,
        0x4e004600490000003f0018002400000036000000000023000000000000), (false, 0), (false, 0),
        (false, 39), (false, 8), (false, 0), (false, 4), (false, 16), (false, 0), (false, 0),
        (false, 6), (false, 0), (false, 5), (false, 5)]) = 29 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (323 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 157 d) = true := by
      by_cases hxc_0 : x.val < 64
      · exact hComb.2.2.2.2.2.2.2.2.2 157 323 63 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x3300000043000000100041004d00000027003b000000400019000500050005), (true,
                      0x2500000000000d00320009004400390042004b001200000000000000000047), (true,
                      0x2100040000002e000000000010001800000000000000110033000c00010000), (true,
                      0x4b0047004c000000000000000000400000000a0000001700200000)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
      by_cases hxc_1 : x.val < 128
      · exact hComb.2.2.2.2.2.2.2.2.2 157 323 63 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 64 ([(true,
                      0x14000b001e00000008002a00000036002e0000003b000000170001000d0000), (true,
                      0x2800000007000000000000001700110042003c0016004100000000), (true,
                      0x6000000000015002b000000460000), (true,
                      0xf00070000004e002e002100000000000000270000003e0011002d)]) hyt_1 x y W hy hs
                      (by omega) (by rw [hytlen_1]; omega) hW
      exact hComb.2.2.2.2.2.2.2.2.2 157 323 63 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 128 ([(true,
                      0x4e004600490000003f0018002400000036000000000023000000000000), (false, 0),
                      (false, 0), (false, 39), (false, 8), (false, 0), (false, 4), (false, 16),
                      (false, 0), (false, 0), (false, 6), (false, 0), (false, 5), (false,
                      5)]) hyt_2 x y W hy hs (by omega) (by rw [hytlen_2]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 157 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
        hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 157 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
    have hcode : ((((m 2) % (2 : ℤ)) * (42 : ℤ) + (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 +
        (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = c0 * 42 + c1 := by
      have hnn0 := Int.emod_nonneg (m 2) (by omega : (2 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3)
          (by omega : (42 : ℤ) ≠ 0)
      have h0 : (m 2) % (2 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) = (c1 : ℤ) := by
        rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 42 + c1 : ℕ) : ℤ).toNat = c0 * 42 + c1)
    rw [hcode]; exact hbit
  have hp_101 : Nat.testBit 0xceffff ((((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 +
      m 3) % (24 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 101 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 101) ≠ 0 := by decide
    have h2 : (2 : ZMod 101) ≠ 0 := by decide
    have : Fact (Nat.Prime 101) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 101) ≠ 0) := ⟨h5⟩
    rcases hgp 101 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 101 := x.val_lt
    rcases hArith 101 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 101 h2 0
    set P1 := sieve45BasisModP 101 h2 1
    set P2 := sieve45BasisModP 101 h2 2
    set P3 := sieve45BasisModP 101 h2 3
    have hkr_0 : sieve45LinComb 101 (212) (0) (0) (3604) = s45Zero := by decide +kernel
    have hk0 : (212 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3604 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 101 h2 valid toJ hM (212) (0) (0) (3604)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 101 (0) (212) (0) (212) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (212 : ℤ) • P1 + (0 : ℤ) • P2 + (212 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 101 h2 valid toJ hM (0) (212) (0) (212)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 101 (0) (0) (212) (1908) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (212 : ℤ) • P2 + (1908 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 101 h2 valid toJ hM (0) (0) (212) (1908)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 101 (0) (0) (0) (5088) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (5088 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 101 h2 valid toJ hM (0) (0) (0) (5088)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 101 (0) (0) (0) (212) = s45Deg2 56 75 7 70 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 101 h2 valid toJ hM (0) (0) (0) (212)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 56 75 7 70) := hdg_0.1
    set g0 : J45 (ZMod 101) := toJ (s45Deg2 56 75 7 70)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (212 : ℤ) • P3 := hdg_0.2
    have hord0 : (24 : ℤ) • g0 = 0 := by
      have hlin : (24 : ℤ) • g0 = (0 : ℤ) • ((212 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (3604 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (212 : ℤ) • P1 + (0 : ℤ) • P2 +
          (212 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (212 : ℤ) • P2 +
          (1908 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (5088 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ)).toNat
    have ha0_lt : a0 < 24 := by
      have hnn : 0 ≤ ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ) < (24 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 :=
        by
      have hnn : 0 ≤ ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 +
          m 3) (24 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (24 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (212 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (212 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) • g0) +
          ((m 0) • ((212 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3604 : ℤ) • P3) +
          (m 1) • ((0 : ℤ) • P0 + (212 : ℤ) • P1 + (0 : ℤ) • P2 + (212 : ℤ) • P3) +
          (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (212 : ℤ) • P2 + (1908 : ℤ) • P3) + (-m 0 + -m 1 +
          -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (5088 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 101 (sieve45Nsmul 101 12 (s45Deg2 56 75 7 70)) &&
        !(sieve45DivEq (sieve45Nsmul 101 12 (s45Deg2 56 75 7 70)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2 : (12 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 101 (sieve45Nsmul 101 12 (s45Deg2 56 75 7 70)) hnz_q2_chk.1
      rcases hComb.2.2.1 101 h2 valid toJ hM 12
          (by decide) (s45Deg2 56 75 7 70) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 101 12 (s45Deg2 56 75 7 70)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 101 12 (s45Deg2 56 75 7 70)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q3_chk : (sieve45DivCanonical 101 (sieve45Nsmul 101 8 (s45Deg2 56 75 7 70)) &&
        !(sieve45DivEq (sieve45Nsmul 101 8 (s45Deg2 56 75 7 70)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (8 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 101 (sieve45Nsmul 101 8 (s45Deg2 56 75 7 70)) hnz_q3_chk.1
      rcases hComb.2.2.1 101 h2 valid toJ hM 8
          (by decide) (s45Deg2 56 75 7 70) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 101 8 (s45Deg2 56 75 7 70)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 101 8 (s45Deg2 56 75 7 70)) s45Zero = true := by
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
    have hker : ∀ d0 : ℕ, d0 < 24 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 24 / Nat.gcd d0 24
      have hg_dvd : Nat.gcd d0 24 ∣ 24 := Nat.gcd_dvd_right d0 24
      have hg_lt : Nat.gcd d0 24 < 24 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                24) hd0))
      have ho_mul : o0 * Nat.gcd d0 24 = 24 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 24 := dvd_trans hqd ⟨Nat.gcd d0 24, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 24 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 24 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 24 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 24) * k := by rw [hqt]; ring
          _ = 24 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (24 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 24) o0 := by
            have hpos : 0 < Nat.gcd d0 24 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 24) := by
            have hpos : 0 < Nat.gcd d0 24 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 24 * (t * (d0 / Nat.gcd d0 24)) = Nat.gcd d0 24 * (o0 * k) := by
              calc Nat.gcd d0 24 * (t * (d0 / Nat.gcd d0 24)) = t * (Nat.gcd d0 24 *
                  (d0 / Nat.gcd d0 24)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 24)]
                _ = 24 * k := hk
                _ = (o0 * Nat.gcd d0 24) * k := by rw [ho_mul]
                _ = Nat.gcd d0 24 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 24
      have hr0_lt : r0 < 24 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 24
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((24 * ((t * d0) / 24) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((24 * ((t * d0) / 24) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (24 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 24 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 24
        have h1 : q * (t * d0) = 24 * (q * ((t * d0) / 24)) + q * r0 := by
          calc q * (t * d0) = q * (24 * ((t * d0) / 24) + r0) := by conv_lhs => rw [← hdiv]
            _ = 24 * (q * ((t * d0) / 24)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 24), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl
      · have hdvd_sq : 12 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 12 = 24 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (12 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((24 : ℤ) • g0) +
              (12 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (12 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 12)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (12 : ℤ) = (24 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (24 : ℤ) + (12 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (12 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (12 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (12 : ℤ)) + (12 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (24 : ℤ) + (12 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 8 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 8 = 24 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (8 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((24 : ℤ) • g0) +
              (8 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (8 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 8)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (8 : ℤ) = (24 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (24 : ℤ) + (8 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (8 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (8 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (8 : ℤ)) + (8 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (24 : ℤ) + (8 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 24 → v0 < 24 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (24 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (24 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (24 : ℤ) < (24 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 24 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (24 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (24 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (24 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (24 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 101 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 101 a2 b2 w
          match Nat.beq r.1 101 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 101 a2 b2 w).1 101 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 101 a2 b2 w).1 ≠ 101 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 101 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 101)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 101 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 56 75 7 70, 0), (s45Deg2 56 45 39 11, 0),
        (s45Deg2 87 49 7 24, 11), (s45Deg2 3 36 100 2, 93)]
    have hbaby_chk : chkChain (s45Deg2 56 75 7 70) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 5 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 56 75 7 70) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 101 (s45Deg2 12 22 39 32) && sieve45DivEq (stepAdd
        (getBaby 4) (s45Deg2 56 75 7 70) 43) (s45Deg2 12 22 39 32)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 12 22 39 32) ∧ toJ (s45Deg2 12 22 39 32) = (5 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 4) (s45Deg2 56 75 7 70) 43 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 101 _ hstepB_chk.1
      rcases hgetBaby 4 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 4) (s45Deg2 56 75 7 70) 43 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 12 22 39 32, 0), (s45Deg2 60 78 53 91, 0),
        (s45Deg2 78 59 47 38, 97), (s45Deg2 3 36 1 99, 4)]
    have hgiant_chk : chkChain (s45Deg2 12 22 39 32) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 5 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((5 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((5 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 12 22 39 32) ((5 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 33379907 (BinaryTree.node 10810798 (BinaryTree.node 1423071 (BinaryTree.node
        16991 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 5365852 (BinaryTree.node 3094543 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 29802598 (BinaryTree.node 24813869 (BinaryTree.node
        11745953 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 32916058
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 75319460 (BinaryTree.node 65476056
        (BinaryTree.node 43797985 (BinaryTree.node 39647124 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 72210310 (BinaryTree.node 71735667 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 99745504 (BinaryTree.node 94316184
        (BinaryTree.node 93374355 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 103698297 (BinaryTree.nil) (BinaryTree.nil))))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (33379907, 5,
        0) (BinaryTree.node (10810798, 14, 62) (BinaryTree.node (1423071, 13,
        89) (BinaryTree.node (16991, 12, 71) (BinaryTree.node (0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5365852, 7,
        11) (BinaryTree.node (3094543, 4,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (29802598, 18,
        20) (BinaryTree.node (24813869, 3, 0) (BinaryTree.node (11745953, 2,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (32916058, 23,
        7) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (75319460, 6,
        32) (BinaryTree.node (65476056, 9, 96) (BinaryTree.node (43797985, 8,
        51) (BinaryTree.node (39647124, 15,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (72210310, 1,
        0) (BinaryTree.node (71735667, 19,
        100) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (99745504, 17,
        49) (BinaryTree.node (94316184, 10, 0) (BinaryTree.node (93374355, 22,
        10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (103698297, 11,
        55) (BinaryTree.nil) (BinaryTree.nil))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 5)) (getBaby (c0 % 5)) w0
            Nat.beq pk pk' && Nat.blt c0 24 && Nat.testBit 0xceffff c0 &&
              sieve45DivCanonical 101 dc && Nat.beq (sieve45DivPack 101 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 24 ∧ Nat.testBit 0xceffff c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 101 dc = pk := by
      intro t; induction t with
      | nil => intro _ _ pk hmem; cases hmem
      | node v l r ihl ihr =>
        intro tw hchk pk hmem; cases tw with
        | nil => cases hchk
        | node wv lw rw =>
          rcases wv with ⟨pk', c0, w0⟩
          simp only [chkBST, Bool.and_eq_true] at hchk
          simp only [sieve45BSTMem] at hmem
          cases hbeq : Nat.beq pk v with
          | true =>
            have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
            have hc0_lt : c0 < 24 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 5 < 5 := by omega
            have hb_lt : c0 % 5 < 5 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 5) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 5) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 101 _ hchk.1.1.1.2
            rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
            refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((5 * (c0 / 5) : ℕ) : ℤ) + ((c0 % 5 : ℕ) : ℤ) = (c0 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c0 5
            rw [hjd, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 101 212 81 true bst 0 ([(true,
        0x29001c000000000016000b00090000001c0000000000000019000500050005), (true,
        0x240000000000010000002600000000001b00000000), (true,
        0x1001b00040000000000000012001f002500000011001e0000000000000019), (true,
        0x24000e000000000013000a000000000000000700000015001e000000230000)]) = true := by
          decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x29001c000000000016000b00090000001c0000000000000019000500050005), (true,
        0x240000000000010000002600000000001b00000000), (true,
        0x1001b00040000000000000012001f002500000011001e0000000000000019), (true,
        0x24000e000000000013000a000000000000000700000015001e000000230000)]) = 64 := by decide
    have hyt_1 : sieve45CheckM1Tree 101 212 81 true bst 64 ([(true,
        0x1700070000000300000000002e000000000000002b00000030000000000008), (true,
        0x130000001b001a00260018000000290000000000170000000000000029000b), (false, 0), (false, 0),
        (false, 43), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_1 : sieve45YTreeLen ([(true,
        0x1700070000000300000000002e000000000000002b00000030000000000008), (true,
        0x130000001b001a00260018000000290000000000170000000000000029000b), (false, 0), (false, 0),
        (false, 43), (false, 5), (false, 5)]) = 37 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (212 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 101 d) = true := by
      by_cases hxc_0 : x.val < 64
      · exact hComb.2.2.2.2.2.2.2.2.2 101 212 81 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x29001c000000000016000b00090000001c0000000000000019000500050005), (true,
                      0x240000000000010000002600000000001b00000000), (true,
                      0x1001b00040000000000000012001f002500000011001e0000000000000019), (true,
                      0x24000e000000000013000a000000000000000700000015001e000000230000)]) hyt_0 x y
                      W hy hs (by omega) (by rw [hytlen_0]; omega) hW
      exact hComb.2.2.2.2.2.2.2.2.2 101 212 81 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 64 ([(true,
                      0x1700070000000300000000002e000000000000002b00000030000000000008), (true,
                      0x130000001b001a00260018000000290000000000170000000000000029000b), (false,
                      0), (false, 0), (false, 43), (false, 5), (false, 5)]) hyt_1 x y W hy hs
                        (by omega) (by rw [hytlen_1]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 101 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 101 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  have hp_13 : Nat.testBit 0x9f2 ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 +
      (4 : ℤ) * m 3) % (12 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 13 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 13) ≠ 0 := by decide
    have h2 : (2 : ZMod 13) ≠ 0 := by decide
    have : Fact (Nat.Prime 13) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 13) ≠ 0) := ⟨h5⟩
    rcases hgp 13 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 13 := x.val_lt
    rcases hArith 13 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 13 h2 0
    set P1 := sieve45BasisModP 13 h2 1
    set P2 := sieve45BasisModP 13 h2 2
    set P3 := sieve45BasisModP 13 h2 3
    have hkr_0 : sieve45LinComb 13 (23) (0) (0) (23) = s45Zero := by decide +kernel
    have hk0 : (23 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (23 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 13 h2 valid toJ hM (23) (0) (0) (23)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 13 (0) (23) (23) (23) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (23 : ℤ) • P1 + (23 : ℤ) • P2 + (23 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 13 h2 valid toJ hM (0) (23) (23) (23)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 13 (0) (0) (92) (46) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (92 : ℤ) • P2 + (46 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 13 h2 valid toJ hM (0) (0) (92) (46)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 13 (0) (0) (0) (69) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (69 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 13 h2 valid toJ hM (0) (0) (0) (69)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 13 (0) (0) (23) (0) = s45Deg2 7 12 6 11 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 13 h2 valid toJ hM (0) (0) (23) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 7 12 6 11) := hdg_0.1
    set g0 : J45 (ZMod 13) := toJ (s45Deg2 7 12 6 11)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (23 : ℤ) • P2 + (0 : ℤ) • P3 := hdg_0.2
    have hord0 : (12 : ℤ) • g0 = 0 := by
      have hlin : (12 : ℤ) • g0 = (0 : ℤ) • ((23 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (23 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (23 : ℤ) • P1 + (23 : ℤ) • P2 +
          (23 : ℤ) • P3) + (3 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (92 : ℤ) • P2 +
          (46 : ℤ) • P3) + (-2 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (69 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ)).toNat
    have ha0_lt : a0 < 12 := by
      have hnn : 0 ≤ ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ) < (12 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 +
          (4 : ℤ) * m 3) (12 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (12 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (23 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (23 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) • g0) + ((m 0) • ((23 : ℤ) • P0 +
          (0 : ℤ) • P1 + (0 : ℤ) • P2 + (23 : ℤ) • P3) + (m 1) • ((0 : ℤ) • P0 + (23 : ℤ) • P1 +
          (23 : ℤ) • P2 + (23 : ℤ) • P3) + ((-2 : ℤ) * m 0 + (-2 : ℤ) * m 1 +
          -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (92 : ℤ) • P2 + (46 : ℤ) • P3) + (m 0 + m 1 +
          m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (69 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 13 (sieve45Nsmul 13 6 (s45Deg2 7 12 6 11)) &&
        !(sieve45DivEq (sieve45Nsmul 13 6 (s45Deg2 7 12 6 11)) s45Zero)) = true := by decide +kernel
    have hnz_q2 : (6 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 13 (sieve45Nsmul 13 6 (s45Deg2 7 12 6 11)) hnz_q2_chk.1
      rcases hComb.2.2.1 13 h2 valid toJ hM 6 (by decide) (s45Deg2 7 12 6 11) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 13 6 (s45Deg2 7 12 6 11)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 13 6 (s45Deg2 7 12 6 11)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q3_chk : (sieve45DivCanonical 13 (sieve45Nsmul 13 4 (s45Deg2 7 12 6 11)) &&
        !(sieve45DivEq (sieve45Nsmul 13 4 (s45Deg2 7 12 6 11)) s45Zero)) = true := by decide +kernel
    have hnz_q3 : (4 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 13 (sieve45Nsmul 13 4 (s45Deg2 7 12 6 11)) hnz_q3_chk.1
      rcases hComb.2.2.1 13 h2 valid toJ hM 4 (by decide) (s45Deg2 7 12 6 11) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 13 4 (s45Deg2 7 12 6 11)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 13 4 (s45Deg2 7 12 6 11)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 12 → q = 2 ∨ q = 3 := by
      intro q hqp hqd
      have hle : q ≤ 12 := Nat.le_of_dvd (by omega) hqd
      have hprod : 12 = 2 * 2 * 3 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with ((h0 | h1) | h2)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
    have hker : ∀ d0 : ℕ, d0 < 12 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 12 / Nat.gcd d0 12
      have hg_dvd : Nat.gcd d0 12 ∣ 12 := Nat.gcd_dvd_right d0 12
      have hg_lt : Nat.gcd d0 12 < 12 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                12) hd0))
      have ho_mul : o0 * Nat.gcd d0 12 = 12 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 12 := dvd_trans hqd ⟨Nat.gcd d0 12, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 12 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 12 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 12 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 12) * k := by rw [hqt]; ring
          _ = 12 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (12 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 12) o0 := by
            have hpos : 0 < Nat.gcd d0 12 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 12) := by
            have hpos : 0 < Nat.gcd d0 12 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 12 * (t * (d0 / Nat.gcd d0 12)) = Nat.gcd d0 12 * (o0 * k) := by
              calc Nat.gcd d0 12 * (t * (d0 / Nat.gcd d0 12)) = t * (Nat.gcd d0 12 *
                  (d0 / Nat.gcd d0 12)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 12)]
                _ = 12 * k := hk
                _ = (o0 * Nat.gcd d0 12) * k := by rw [ho_mul]
                _ = Nat.gcd d0 12 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 12
      have hr0_lt : r0 < 12 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 12
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((12 * ((t * d0) / 12) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((12 * ((t * d0) / 12) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (12 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 12 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 12
        have h1 : q * (t * d0) = 12 * (q * ((t * d0) / 12)) + q * r0 := by
          calc q * (t * d0) = q * (12 * ((t * d0) / 12) + r0) := by conv_lhs => rw [← hdiv]
            _ = 12 * (q * ((t * d0) / 12)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 12), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl
      · have hdvd_sq : 6 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 6 = 12 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (6 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((12 : ℤ) • g0) +
              (6 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (6 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 6)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (6 : ℤ) = (12 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (12 : ℤ) + (6 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (6 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (6 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (6 : ℤ)) + (6 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (12 : ℤ) + (6 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 4 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 4 = 12 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (4 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((12 : ℤ) • g0) +
              (4 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (4 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 4)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (4 : ℤ) = (12 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (12 : ℤ) + (4 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (4 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (4 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (4 : ℤ)) + (4 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (12 : ℤ) + (4 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 12 → v0 < 12 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (12 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (12 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (12 : ℤ) < (12 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 12 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (12 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (12 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (12 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (12 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 13 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 13 a2 b2 w
          match Nat.beq r.1 13 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 13 a2 b2 w).1 13 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 13 a2 b2 w).1 ≠ 13 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 13 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 13)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 13 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 7 12 6 11, 0), (s45Deg2 6 9 8 4, 0),
        (s45Deg2 2 3 6 1, 0)]
    have hbaby_chk : chkChain (s45Deg2 7 12 6 11) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 4 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 7 12 6 11) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 13 (s45Deg2 10 2 0 5) && sieve45DivEq (stepAdd (getBaby
        3) (s45Deg2 7 12 6 11) 6) (s45Deg2 10 2 0 5)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 10 2 0 5) ∧ toJ (s45Deg2 10 2 0 5) = (4 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 3) (s45Deg2 7 12 6 11) 6 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 13 _ hstepB_chk.1
      rcases hgetBaby 3 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 3) (s45Deg2 7 12 6 11) 6 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 10 2 0 5, 0), (s45Deg2 10 2 0 8, 0)]
    have hgiant_chk : chkChain (s45Deg2 10 2 0 5) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 3 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((4 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((4 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 10 2 0 5) ((4 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero 0
            hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 5910 (BinaryTree.node 89 (BinaryTree.node 10 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.node 102 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
        17782 (BinaryTree.node 11191 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 25514
        (BinaryTree.nil) (BinaryTree.nil)))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (5910, 11, 6) (BinaryTree.node (89,
        7, 0) (BinaryTree.node (10, 6, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (102,
        5, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17782, 8,
        0) (BinaryTree.node (11191, 4,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (25514, 1,
        0) (BinaryTree.nil) (BinaryTree.nil)))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 4)) (getBaby (c0 % 4)) w0
            Nat.beq pk pk' && Nat.blt c0 12 && Nat.testBit 0x9f2 c0 &&
              sieve45DivCanonical 13 dc && Nat.beq (sieve45DivPack 13 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 12 ∧ Nat.testBit 0x9f2 c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 13 dc = pk := by
      intro t; induction t with
      | nil => intro _ _ pk hmem; cases hmem
      | node v l r ihl ihr =>
        intro tw hchk pk hmem; cases tw with
        | nil => cases hchk
        | node wv lw rw =>
          rcases wv with ⟨pk', c0, w0⟩
          simp only [chkBST, Bool.and_eq_true] at hchk
          simp only [sieve45BSTMem] at hmem
          cases hbeq : Nat.beq pk v with
          | true =>
            have hpkv : pk = v := Nat.eq_of_beq_eq_true hbeq
            have hc0_lt : c0 < 12 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 4 < 3 := by omega
            have hb_lt : c0 % 4 < 4 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 4) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 4) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 13 _ hchk.1.1.1.2
            rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
            refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((4 * (c0 / 4) : ℕ) : ℤ) + ((c0 % 4 : ℕ) : ℤ) = (c0 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c0 4
            rw [hjd, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 13 23 8 true bst 0 ([(false, 5), (false, 5), (false, 5),
        (false, 1), (false, 0), (false, 0), (false, 0), (false, 2), (false, 3), (false, 0), (false,
        6), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(false, 5), (false, 5), (false, 5), (false, 1), (false, 0),
        (false, 0), (false, 0), (false, 2), (false, 3), (false, 0), (false, 6), (false, 5), (false,
        5)]) = 13 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (23 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 13 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 13 23 8 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(false, 5), (false, 5), (false, 5), (false, 1), (false,
                      0), (false, 0), (false, 0), (false, 2), (false, 3), (false, 0), (false, 6),
                      (false, 5), (false, 5)]) hyt_0 x y W hy hs
                        (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 13 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 13 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  exact ⟨hp_157, hp_101, hp_13⟩

end SingmastersConjecture
