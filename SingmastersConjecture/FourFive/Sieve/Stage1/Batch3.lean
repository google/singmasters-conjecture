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
# Mordell–Weil Sieve Stage 1 Batch3 (Pillar 6)

Proves `sieve45_stage1_batch_3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch3`). -/
theorem sieve45_stage1_batch_3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xfbfff3 ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 +
      (7 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true ∧
    Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 +
      m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
      m 3) % (36 : ℤ))).toNat) = true ∧
    Nat.testBit 0x35418d5e51e (((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 +
      (15 : ℤ) * m 3) % (42 : ℤ)).toNat) = true ∧
    Nat.testBit 0x400121800401285110604a800ec ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) +
      (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) =
      true :=
  by
  have hp_103 : Nat.testBit 0xfbfff3 ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 +
      (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true := by
    have hp : Sieve45GoodPrime 103 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 103) ≠ 0 := by decide
    have h2 : (2 : ZMod 103) ≠ 0 := by decide
    have : Fact (Nat.Prime 103) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 103) ≠ 0) := ⟨h5⟩
    rcases hgp 103 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 103 := x.val_lt
    rcases hArith 103 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 103 h2 0
    set P1 := sieve45BasisModP 103 h2 1
    set P2 := sieve45BasisModP 103 h2 2
    set P3 := sieve45BasisModP 103 h2 3
    have hkr_0 : sieve45LinComb 103 (401) (0) (0) (3208) = s45Zero := by decide +kernel
    have hk0 : (401 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3208 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 103 h2 valid toJ hM (401) (0) (0) (3208)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 103 (0) (802) (0) (2406) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (802 : ℤ) • P1 + (0 : ℤ) • P2 + (2406 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 103 h2 valid toJ hM (0) (802) (0) (2406)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 103 (0) (0) (401) (2005) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (401 : ℤ) • P2 + (2005 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 103 h2 valid toJ hM (0) (0) (401) (2005)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 103 (0) (0) (0) (4812) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4812 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 103 h2 valid toJ hM (0) (0) (0) (4812)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 103 (0) (401) (0) (1203) = s45Deg1 44 0 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 103 h2 valid toJ hM (0) (401) (0) (1203)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg1 44 0) := hdg_0.1
    set g0 : J45 (ZMod 103) := toJ (s45Deg1 44 0)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (401 : ℤ) • P1 + (0 : ℤ) • P2 + (1203 : ℤ) • P3 := hdg_0.2
    have hord0 : (2 : ℤ) • g0 = 0 := by
      have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((401 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (3208 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (802 : ℤ) • P1 + (0 : ℤ) • P2 +
          (2406 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (401 : ℤ) • P2 +
          (2005 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (4812 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    have hdge_1 : sieve45LinComb 103 (0) (0) (0) (401) = s45Deg2 89 39 72 25 := by decide +kernel
    have hdg_1 := hComb.2.2.2.2.1 103 h2 valid toJ hM (0) (0) (0) (401)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
    rw [hdge_1] at hdg_1
    have hvg1 : valid (s45Deg2 89 39 72 25) := hdg_1.1
    set g1 : J45 (ZMod 103) := toJ (s45Deg2 89 39 72 25)
    have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (401 : ℤ) • P3 := hdg_1.2
    have hord1 : (12 : ℤ) • g1 = 0 := by
      have hlin : (12 : ℤ) • g1 = (0 : ℤ) • ((401 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (3208 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (802 : ℤ) • P1 + (0 : ℤ) • P2 +
          (2406 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (401 : ℤ) • P2 +
          (2005 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (4812 : ℤ) • P3) := by rw [hg1_eq]; module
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
    set a1 : ℕ := (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ)).toNat
    have ha1_lt : a1 < 12 := by
      have hnn : 0 ≤ ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) < (12 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha1_smul : ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) • g1 = (a1 : ℤ) • g1 := by
      have hnn : 0 ≤ ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a1 : ℤ) = ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 +
          m 3) (12 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (12 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hphi_m : (401 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
      have h1 : (401 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          ((m 1) • g0 + ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) • g1) +
          ((m 0) • ((401 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3208 : ℤ) • P3) +
          ((0 : ℤ)) • ((0 : ℤ) • P0 + (802 : ℤ) • P1 + (0 : ℤ) • P2 + (2406 : ℤ) • P3) +
          (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (401 : ℤ) • P2 + (2005 : ℤ) • P3) + (-m 0 + -m 1 +
          -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4812 : ℤ) • P3)) := by
        rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_0_1_chk : (sieve45DivCanonical 103 (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) &&
        !(sieve45DivEq (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2_0_1 : (6 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
      have hne := hComb.2.1 103 (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) hnz_q2_0_1_chk.1
      rcases hComb.2.2.1 103 h2 valid toJ hM 6
          (by decide) (s45Deg2 89 39 72 25) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
    have hnz_q2_1_0_chk : (sieve45DivCanonical 103 (s45Deg1 44 0) && !(sieve45DivEq (s45Deg1 44 0)
        s45Zero)) = true := by decide +kernel
    have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
        (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
      have h1 : sieve45DivEq (s45Deg1 44 0) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
    have hv_q2_1_1_p0 : valid (s45Deg1 44 0) := hvg0
    have hj_q2_1_1_p0 : toJ (s45Deg1 44 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
    have hc_q2_1_1_p1 : sieve45DivCanonical 103 (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) =
        true := by decide +kernel
    have h_q2_1_1_p1 := hComb.2.2.1 103 h2 valid toJ hM 6
        (by decide) (s45Deg2 89 39 72 25) hvg1 (hComb.2.1 103 _ hc_q2_1_1_p1)
    have hv_q2_1_1_p1 : valid (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) := h_q2_1_1_p1.1
    have hj_q2_1_1_p1 : toJ (sieve45Nsmul 103 6 (s45Deg2 89 39 72 25)) = (6 : ℤ) • g1 := by
      rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 6).symm
    have hc_q2_1_1_c1 : sieve45DivCanonical 103 (sieve45Add 103 (s45Deg1 44 0) (sieve45Nsmul 103 6
        (s45Deg2 89 39 72 25))) = true := by decide +kernel
    have h_q2_1_1_c1 :=
        hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 103 _ hc_q2_1_1_c1)
    have hj_q2_1_1_c1 : toJ (sieve45Add 103 (s45Deg1 44 0) (sieve45Nsmul 103 6 (s45Deg2 89 39 72
        25))) = (1 : ℤ) • g0 + (6 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
    have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 103 (s45Deg1 44 0) (sieve45Nsmul 103 6 (s45Deg2 89
        39 72 25))) s45Zero = false := by decide +kernel
    have hnz_q2_1_1 : (1 : ℤ) • g0 + (6 : ℤ) • g1 ≠ 0 := by
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
        (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
      have h1 : sieve45DivEq (sieve45Add 103 (s45Deg1 44 0) (sieve45Nsmul 103 6 (s45Deg2 89 39 72
          25))) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
    have hnz_q3_chk : (sieve45DivCanonical 103 (sieve45Nsmul 103 4 (s45Deg2 89 39 72 25)) &&
        !(sieve45DivEq (sieve45Nsmul 103 4 (s45Deg2 89 39 72 25)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (4 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 103 (sieve45Nsmul 103 4 (s45Deg2 89 39 72 25)) hnz_q3_chk.1
      rcases hComb.2.2.1 103 h2 valid toJ hM 4
          (by decide) (s45Deg2 89 39 72 25) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 103 4 (s45Deg2 89 39 72 25)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 103 4 (s45Deg2 89 39 72 25)) s45Zero = true := by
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
    have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 12 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
        d0 = 0 ∧ d1 = 0 := by
      intro d0 d1 hd0 hd1 h0; by_contra hne
      set o0 := 2 / Nat.gcd d0 2
      have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
      have ho0_dvd_s : o0 ∣ 12 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 12)
      set o1 := 12 / Nat.gcd d1 12
      have ho1_mul : o1 * Nat.gcd d1 12 = 12 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 12)
      have ho1_dvd_s : o1 ∣ 12 := dvd_trans ⟨Nat.gcd d1 12, ho1_mul.symm⟩ (by decide : 12 ∣ 12)
      set L := Nat.lcm o0 o1
      have hL_dvd : L ∣ 12 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
          have hgeq : Nat.gcd d1 12 = 12 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
          exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 12) hd1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
      have hqs : q ∣ 12 := dvd_trans hqd hL_dvd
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
      set r1 := (t * d1) % 12
      have hr1_lt : r1 < 12 := Nat.mod_lt _ (by omega)
      have hsdvd1 : 12 ∣ q * (t * d1) := by
        rcases ho1_dvd_L with ⟨u, hu⟩
        rcases Nat.gcd_dvd_left d1 12 with ⟨k, hk⟩
        exact ⟨u * k, by
            calc q * (t * d1) = L * (Nat.gcd d1 12 * k) := by
                  (conv_lhs => rw [← mul_assoc, hqt, hk])
          _ = (o1 * Nat.gcd d1 12) * (u * k) := by rw [hu]; ring
          _ = 12 * (u * k) := by rw [ho1_mul]⟩
      have hqr1 : 12 ∣ q * r1 := by
        have hdiv := Nat.div_add_mod (t * d1) 12
        have h1 : q * (t * d1) = 12 * (q * ((t * d1) / 12)) + q * r1 := by
          calc q * (t * d1) = q * (12 * ((t * d1) / 12) + r1) := by conv_lhs => rw [← hdiv]
            _ = 12 * (q * ((t * d1) / 12)) + q * r1 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d1) / 12), rfl⟩).mp (h1 ▸ hsdvd1)
      have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
        have hdiv := Nat.div_add_mod (t * d1) 12
        have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d1 : ℕ) : ℤ) = ((12 * ((t * d1) / 12) : ℕ) : ℤ) + (r1 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (12 : ℤ), mul_zsmul, hord1, smul_zero,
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
          have hpos : 0 < Nat.gcd d1 12 := Nat.gcd_pos_of_pos_right d1 (by omega)
          have hcop : Nat.Coprime (d1 / Nat.gcd d1 12) o1 := by
            simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o1 ∣ t * (d1 / Nat.gcd d1 12) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
            calc Nat.gcd d1 12 * (t * (d1 / Nat.gcd d1 12)) = t * (Nat.gcd d1 12 *
                (d1 / Nat.gcd d1 12)) := by ring
              _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 12)]
              _ = 12 * k := hk
              _ = (o1 * Nat.gcd d1 12) * k := by rw [ho1_mul]
              _ = Nat.gcd d1 12 * (o1 * k) := by ring)⟩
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
        have hdvd_1 : 6 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 6 = 12 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 2 := by omega
        have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
        have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
        rcases hc0_cases with rfl | rfl
        · rcases hc1_cases with rfl | rfl
          · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 6 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_1 hr_sum0
        · rcases hc1_cases with rfl | rfl
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 0 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
            exact hnz_q2_1_0 hr_sum0
          · have hrv_0 : r0 = 1 := by omega
            have hrv_1 : r1 = 6 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1 hr_sum0
      · -- q = 3, q_rk = 1
        have hr0_z : r0 = 0 := by
          have hcop : Nat.Coprime 2 3 := by decide
          exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
        have hdvd_1 : 4 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 3) (by rw [show 3 * 4 = 12 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 3 := by omega
        have hc_pos : 0 < c1 := by
          by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
        have hr_last0 : (r1 : ℤ) • g1 = 0 := by
          simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (4 : ℤ) • g1 = 0 := by
          have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
          have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((12 : ℤ) • g1) +
              (4 : ℤ) • g1 := by
            have hrc : (r1 : ℤ) = (c1 : ℤ) * (4 : ℤ) := by
              exact_mod_cast (by linarith : r1 = c1 * 4)
            have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (4 : ℤ) = (12 : ℤ) := by decide
            have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (12 : ℤ) + (4 : ℤ) := by
              calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (4 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (4 : ℤ) := by rw [hkmz]
                _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (4 : ℤ)) + (4 : ℤ) := by ring
                _ = (((k * c1) / 3 : ℕ) : ℤ) * (12 : ℤ) + (4 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 12 → v0 < 2 → v1 < 12 →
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
      set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (12 : ℤ)).toNat
      have hd1_lt : d1 < 12 := by
        have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (12 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 12); omega
      have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
        have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (12 : ℤ) ≠ 0)
        have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (12 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (12 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (12 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
      · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (12 : ℤ) ≠ 0)
        have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (12 : ℤ) = 0 := by omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 103 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 103 a2 b2 w
          match Nat.beq r.1 103 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 103 a2 b2 w).1 103 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 103 a2 b2 w).1 ≠ 103 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 103 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 103)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 103 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 89 39 72 25, 0), (s45Deg2 12 2 38 77, 0),
        (s45Deg2 57 86 27 95, 46)]
    have hbaby_chk : chkChain (s45Deg2 89 39 72 25) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 4 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 89 39 72 25) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 103 (s45Deg2 75 69 56 10) && sieve45DivEq (stepAdd
        (getBaby 3) (s45Deg2 89 39 72 25) 47) (s45Deg2 75 69 56 10)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 75 69 56 10) ∧ toJ (s45Deg2 75 69 56 10) = (4 : ℤ) • g1 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 3) (s45Deg2 89 39 72 25) 47 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 103 _ hstepB_chk.1
      rcases hgetBaby 3 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 3) (s45Deg2 89 39 72 25) 47 hvb hvg1 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 75 69 56 10, 0), (s45Deg2 75 69 47 93, 0)]
    have hgiant_chk : chkChain (s45Deg2 75 69 56 10) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 3 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((4 * j : ℕ) : ℤ) • g1 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((4 : ℤ) • g1) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 75 69 56 10) ((4 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 44 0, 0)]
    have hext_chk0 : chkChain (s45Deg1 44 0) extTail0 s45Zero = true := by decide +kernel
    let getExt0 (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
    have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg1 44 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
            (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
        simpa only [getExt0, Nat.zero_add] using this
    let bst : Sieve45NatBST :=
        BinaryTree.node 28096739 (BinaryTree.node 1751511 (BinaryTree.node 14313 (BinaryTree.node 45
        (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
        593693 (BinaryTree.node 540648 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
        (BinaryTree.node 19152281 (BinaryTree.node 11539166 (BinaryTree.node 9567625
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 28095369
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 85574931 (BinaryTree.node 43922828
        (BinaryTree.node 35966887 (BinaryTree.node 29111315 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 77702693 (BinaryTree.node 69745134 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 102140026 (BinaryTree.node 94518617
        (BinaryTree.node 85576301 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 111915367 (BinaryTree.nil) (BinaryTree.nil))))
    let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (28096739, 0, 1, 0,
        0) (BinaryTree.node (1751511, 1, 3, 0, 0) (BinaryTree.node (14313, 0, 6, 0,
        92) (BinaryTree.node (45, 1, 0, 0, 0) (BinaryTree.node (0, 0, 0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (593693, 1, 7, 0,
        29) (BinaryTree.node (540648, 1, 5, 0,
        89) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (19152281, 1, 2,
        0, 0) (BinaryTree.node (11539166, 0, 4, 0, 0) (BinaryTree.node (9567625, 0, 9, 0,
        57) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (28095369, 1, 11,
        0, 20) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (85574931, 1, 1, 0,
        0) (BinaryTree.node (43922828, 0, 5, 0, 89) (BinaryTree.node (35966887, 1, 8, 0,
        0) (BinaryTree.node (29111315, 0, 10, 0,
        65) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (77702693, 1, 4,
        0, 0) (BinaryTree.node (69745134, 0, 7, 0,
        29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (102140026, 0,
        8, 0, 0) (BinaryTree.node (94518617, 1, 10, 0, 65) (BinaryTree.node (85576301, 0, 11, 0,
        20) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (111915367, 1, 9,
        0, 57) (BinaryTree.nil) (BinaryTree.nil))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
            let d1 := stepAdd (getGiant (c1 / 4)) (getBaby (c1 % 4)) w1
            let dc := stepAdd (getExt0 c0) d1 w0
            Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 12 && Nat.testBit 0xfbfff3 (c0 * 12 +
              c1) &&
              sieve45DivCanonical 103 d1 && sieve45DivCanonical 103 dc && Nat.beq (sieve45DivPack
                103 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 < 12 ∧ Nat.testBit 0xfbfff3 (c0 * 12 + c1) = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
            (c1 : ℤ) • g1 ∧ sieve45DivPack 103 dc = pk := by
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
            have hc1_lt : c1 < 12 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
            rcases hgetGiant (c1 / 4) (by omega) with ⟨hvg, hjg⟩
            rcases hgetBaby (c1 % 4) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
            rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 103 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
            rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
            rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 103 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
            refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((4 * (c1 / 4) : ℕ) : ℤ) + ((c1 % 4 : ℕ) : ℤ) = (c1 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c1 4
            rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 103 401 62 true bst 0 ([(true,
        0xe002f0000001f00000013000000220000002100000019000500050005), (true,
        0x29000000150020000000030000000000000000000f00000011001d0000), (true,
        0x100000000000220019001200000000), (true,
        0x33000000000010003300000000000000240000001800230000000e0013)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0xe002f0000001f00000013000000220000002100000019000500050005), (true,
        0x29000000150020000000030000000000000000000f00000011001d0000), (true,
        0x100000000000220019001200000000), (true,
        0x33000000000010003300000000000000240000001800230000000e0013)]) = 64 := by decide
    have hyt_1 : sieve45CheckM1Tree 103 401 62 true bst 64 ([(true,
        0xc0000002e00000000001d000000130000000000000000000a00000000), (true,
        0x15000000000004000000020024000d001a00290000000000000000002a0000), (false, 0), (false, 0),
        (false, 0), (false, 37), (false, 0), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_1 : sieve45YTreeLen ([(true,
        0xc0000002e00000000001d000000130000000000000000000a00000000), (true,
        0x15000000000004000000020024000d001a00290000000000000000002a0000), (false, 0), (false, 0),
        (false, 0), (false, 37), (false, 0), (false, 5), (false, 5)]) = 39 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (401 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 103 d) = true := by
      by_cases hxc_0 : x.val < 64
      · exact hComb.2.2.2.2.2.2.2.2.2 103 401 62 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0xe002f0000001f00000013000000220000002100000019000500050005), (true,
                      0x29000000150020000000030000000000000000000f00000011001d0000), (true,
                      0x100000000000220019001200000000), (true,
                      0x33000000000010003300000000000000240000001800230000000e0013)]) hyt_0 x y W hy
                      hs (by omega) (by rw [hytlen_0]; omega) hW
      exact hComb.2.2.2.2.2.2.2.2.2 103 401 62 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 64 ([(true,
                      0xc0000002e00000000001d000000130000000000000000000a00000000), (true,
                      0x15000000000004000000020024000d001a00290000000000000000002a0000), (false,
                      0), (false, 0), (false, 0), (false, 37), (false, 0), (false, 5), (false,
                      5)]) hyt_1 x y W hy hs (by omega) (by rw [hytlen_1]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 103 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
        hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 103 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
    have hcode : ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 +
        m 3) % (12 : ℤ))).toNat) = c0 * 12 + c1 := by
      have hnn0 := Int.emod_nonneg (m 1) (by omega : (2 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3)
          (by omega : (12 : ℤ) ≠ 0)
      have h0 : (m 1) % (2 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) = (c1 : ℤ) := by
        rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 12 + c1 : ℕ) : ℤ).toNat = c0 * 12 + c1)
    rw [hcode]; exact hbit
  have hp_71 : Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 +
      m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
      m 3) % (36 : ℤ))).toNat) = true := by
    have hp : Sieve45GoodPrime 71 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 71) ≠ 0 := by decide
    have h2 : (2 : ZMod 71) ≠ 0 := by decide
    have : Fact (Nat.Prime 71) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 71) ≠ 0) := ⟨h5⟩
    rcases hgp 71 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 71 := x.val_lt
    rcases hArith 71 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 71 h2 0
    set P1 := sieve45BasisModP 71 h2 1
    set P2 := sieve45BasisModP 71 h2 2
    set P3 := sieve45BasisModP 71 h2 3
    have hkr_0 : sieve45LinComb 71 (37) (0) (37) (37) = s45Zero := by decide +kernel
    have hk0 : (37 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 + (37 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 71 h2 valid toJ hM (37) (0) (37) (37)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 71 (0) (37) (74) (1036) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (37 : ℤ) • P1 + (74 : ℤ) • P2 + (1036 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 71 h2 valid toJ hM (0) (37) (74) (1036)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 71 (0) (0) (148) (444) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (148 : ℤ) • P2 + (444 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 71 h2 valid toJ hM (0) (0) (148) (444)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 71 (0) (0) (0) (1332) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1332 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 71 h2 valid toJ hM (0) (0) (0) (1332)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 71 (0) (0) (37) (111) = s45Deg2 53 60 69 45 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 71 h2 valid toJ hM (0) (0) (37) (111)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 53 60 69 45) := hdg_0.1
    set g0 : J45 (ZMod 71) := toJ (s45Deg2 53 60 69 45)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 + (111 : ℤ) • P3 := hdg_0.2
    have hord0 : (4 : ℤ) • g0 = 0 := by
      have hlin : (4 : ℤ) • g0 = (0 : ℤ) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 +
          (37 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (37 : ℤ) • P1 + (74 : ℤ) • P2 +
          (1036 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (148 : ℤ) • P2 +
          (444 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (1332 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    have hdge_1 : sieve45LinComb 71 (0) (0) (0) (37) = s45Deg2 40 31 25 29 := by decide +kernel
    have hdg_1 := hComb.2.2.2.2.1 71 h2 valid toJ hM (0) (0) (0) (37)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
    rw [hdge_1] at hdg_1
    have hvg1 : valid (s45Deg2 40 31 25 29) := hdg_1.1
    set g1 : J45 (ZMod 71) := toJ (s45Deg2 40 31 25 29)
    have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (37 : ℤ) • P3 := hdg_1.2
    have hord1 : (36 : ℤ) • g1 = 0 := by
      have hlin : (36 : ℤ) • g1 = (0 : ℤ) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 +
          (37 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (37 : ℤ) • P1 + (74 : ℤ) • P2 +
          (1036 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (148 : ℤ) • P2 +
          (444 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (1332 : ℤ) • P3) := by rw [hg1_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)).toNat
    have ha0_lt : a0 < 4 := by
      have hnn : 0 ≤ ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) < (4 : ℤ) := Int.emod_lt_of_pos _
          (by omega)
      omega
    have ha0_smul : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) • g0 = (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) (4 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set a1 : ℕ := (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ)).toNat
    have ha1_lt : a1 < 36 := by
      have hnn : 0 ≤ ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) < (36 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha1_smul : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) • g1 = (a1 : ℤ) • g1 :=
        by
      have hnn : 0 ≤ ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a1 : ℤ) = ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
          m 3) (36 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (36 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hphi_m : (37 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
      have h1 : (37 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) • g0 + ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 +
          (33 : ℤ) * m 2 + m 3) • g1) + ((m 0) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 +
          (37 : ℤ) • P3) + (m 1) • ((0 : ℤ) • P0 + (37 : ℤ) • P1 + (74 : ℤ) • P2 +
          (1036 : ℤ) • P3) + (-m 0 + -m 1) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (148 : ℤ) • P2 +
          (444 : ℤ) • P3) + (-m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (1332 : ℤ) • P3)) := by
        rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_0_1_chk : (sieve45DivCanonical 71 (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) &&
        !(sieve45DivEq (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2_0_1 : (18 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
      have hne := hComb.2.1 71 (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) hnz_q2_0_1_chk.1
      rcases hComb.2.2.1 71 h2 valid toJ hM 18
          (by decide) (s45Deg2 40 31 25 29) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
    have hnz_q2_1_0_chk : (sieve45DivCanonical 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) &&
        !(sieve45DivEq (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2_1_0 : (2 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
      have hne := hComb.2.1 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) hnz_q2_1_0_chk.1
      rcases hComb.2.2.1 71 h2 valid toJ hM 2
          (by decide) (s45Deg2 53 60 69 45) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
    have hc_q2_1_1_p0 : sieve45DivCanonical 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) = true :=
        by decide +kernel
    have h_q2_1_1_p0 := hComb.2.2.1 71 h2 valid toJ hM 2
        (by decide) (s45Deg2 53 60 69 45) hvg0 (hComb.2.1 71 _ hc_q2_1_1_p0)
    have hv_q2_1_1_p0 : valid (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) := h_q2_1_1_p0.1
    have hj_q2_1_1_p0 : toJ (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) = (2 : ℤ) • g0 := by
      rw [h_q2_1_1_p0.2]; exact (natCast_zsmul g0 2).symm
    have hc_q2_1_1_p1 : sieve45DivCanonical 71 (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) = true :=
        by decide +kernel
    have h_q2_1_1_p1 := hComb.2.2.1 71 h2 valid toJ hM 18
        (by decide) (s45Deg2 40 31 25 29) hvg1 (hComb.2.1 71 _ hc_q2_1_1_p1)
    have hv_q2_1_1_p1 : valid (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) := h_q2_1_1_p1.1
    have hj_q2_1_1_p1 : toJ (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29)) = (18 : ℤ) • g1 := by
      rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 18).symm
    have hc_q2_1_1_c1 : sieve45DivCanonical 71 (sieve45Add 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69
        45)) (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29))) = true := by decide +kernel
    have h_q2_1_1_c1 :=
        hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 71 _ hc_q2_1_1_c1)
    have hj_q2_1_1_c1 : toJ (sieve45Add 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) (sieve45Nsmul
        71 18 (s45Deg2 40 31 25 29))) = (2 : ℤ) • g0 + (18 : ℤ) • g1 := by
          rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
    have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45))
        (sieve45Nsmul 71 18 (s45Deg2 40 31 25 29))) s45Zero = false := by decide +kernel
    have hnz_q2_1_1 : (2 : ℤ) • g0 + (18 : ℤ) • g1 ≠ 0 := by
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
        (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
      have h1 : sieve45DivEq (sieve45Add 71 (sieve45Nsmul 71 2 (s45Deg2 53 60 69 45)) (sieve45Nsmul
          71 18 (s45Deg2 40 31 25 29))) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
    have hnz_q3_chk : (sieve45DivCanonical 71 (sieve45Nsmul 71 12 (s45Deg2 40 31 25 29)) &&
        !(sieve45DivEq (sieve45Nsmul 71 12 (s45Deg2 40 31 25 29)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (12 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 71 (sieve45Nsmul 71 12 (s45Deg2 40 31 25 29)) hnz_q3_chk.1
      rcases hComb.2.2.1 71 h2 valid toJ hM 12
          (by decide) (s45Deg2 40 31 25 29) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 71 12 (s45Deg2 40 31 25 29)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 71 12 (s45Deg2 40 31 25 29)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 36 → q = 2 ∨ q = 3 := by
      intro q hqp hqd
      have hle : q ≤ 36 := Nat.le_of_dvd (by omega) hqd
      have hprod : 36 = 2 * 2 * 3 * 3 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with (((h0 | h1) | h2) | h3)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
        omega
    have hker : ∀ d0 d1 : ℕ, d0 < 4 → d1 < 36 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
        d0 = 0 ∧ d1 = 0 := by
      intro d0 d1 hd0 hd1 h0; by_contra hne
      set o0 := 4 / Nat.gcd d0 4
      have ho0_mul : o0 * Nat.gcd d0 4 = 4 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 4)
      have ho0_dvd_s : o0 ∣ 36 := dvd_trans ⟨Nat.gcd d0 4, ho0_mul.symm⟩ (by decide : 4 ∣ 36)
      set o1 := 36 / Nat.gcd d1 36
      have ho1_mul : o1 * Nat.gcd d1 36 = 36 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 36)
      have ho1_dvd_s : o1 ∣ 36 := dvd_trans ⟨Nat.gcd d1 36, ho1_mul.symm⟩ (by decide : 36 ∣ 36)
      set L := Nat.lcm o0 o1
      have hL_dvd : L ∣ 36 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
          have hgeq : Nat.gcd d1 36 = 36 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
          exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 36) hd1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
      have hqs : q ∣ 36 := dvd_trans hqd hL_dvd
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
        have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d0 : ℕ) : ℤ) = ((4 * ((t * d0) / 4) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add]
      set r1 := (t * d1) % 36
      have hr1_lt : r1 < 36 := Nat.mod_lt _ (by omega)
      have hsdvd1 : 36 ∣ q * (t * d1) := by
        rcases ho1_dvd_L with ⟨u, hu⟩
        rcases Nat.gcd_dvd_left d1 36 with ⟨k, hk⟩
        exact ⟨u * k, by
            calc q * (t * d1) = L * (Nat.gcd d1 36 * k) := by
                  (conv_lhs => rw [← mul_assoc, hqt, hk])
          _ = (o1 * Nat.gcd d1 36) * (u * k) := by rw [hu]; ring
          _ = 36 * (u * k) := by rw [ho1_mul]⟩
      have hqr1 : 36 ∣ q * r1 := by
        have hdiv := Nat.div_add_mod (t * d1) 36
        have h1 : q * (t * d1) = 36 * (q * ((t * d1) / 36)) + q * r1 := by
          calc q * (t * d1) = q * (36 * ((t * d1) / 36) + r1) := by conv_lhs => rw [← hdiv]
            _ = 36 * (q * ((t * d1) / 36)) + q * r1 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d1) / 36), rfl⟩).mp (h1 ▸ hsdvd1)
      have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
        have hdiv := Nat.div_add_mod (t * d1) 36
        have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d1 : ℕ) : ℤ) = ((36 * ((t * d1) / 36) : ℕ) : ℤ) + (r1 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (36 : ℤ), mul_zsmul, hord1, smul_zero,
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
          have hpos : 0 < Nat.gcd d1 36 := Nat.gcd_pos_of_pos_right d1 (by omega)
          have hcop : Nat.Coprime (d1 / Nat.gcd d1 36) o1 := by
            simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o1 ∣ t * (d1 / Nat.gcd d1 36) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
            calc Nat.gcd d1 36 * (t * (d1 / Nat.gcd d1 36)) = t * (Nat.gcd d1 36 *
                (d1 / Nat.gcd d1 36)) := by ring
              _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 36)]
              _ = 36 * k := hk
              _ = (o1 * Nat.gcd d1 36) * k := by rw [ho1_mul]
              _ = Nat.gcd d1 36 * (o1 * k) := by ring)⟩
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
        have := hqp.two_le; nlinarith
      rcases hq_fac q hqp hqs with rfl | rfl
      · -- q = 2, q_rk = 2
        have hdvd_0 : 2 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 2 = 4 by decide]; exact hqr0)
        rcases hdvd_0 with ⟨c0, hc0⟩
        have hc0_lt : c0 < 2 := by omega
        have hdvd_1 : 18 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 18 = 36 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 2 := by omega
        have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
        have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
        rcases hc0_cases with rfl | rfl
        · rcases hc1_cases with rfl | rfl
          · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 18 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_1 hr_sum0
        · rcases hc1_cases with rfl | rfl
          · have hrv_0 : r0 = 2 := by omega
            have hrv_1 : r1 = 0 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_0 hr_sum0
          · have hrv_0 : r0 = 2 := by omega
            have hrv_1 : r1 = 18 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1 hr_sum0
      · -- q = 3, q_rk = 1
        have hr0_z : r0 = 0 := by
          have hcop : Nat.Coprime 4 3 := by decide
          exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
        have hdvd_1 : 12 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 3) (by rw [show 3 * 12 = 36 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 3 := by omega
        have hc_pos : 0 < c1 := by
          by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
        have hr_last0 : (r1 : ℤ) • g1 = 0 := by
          simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (12 : ℤ) • g1 = 0 := by
          have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
          have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((36 : ℤ) • g1) +
              (12 : ℤ) • g1 := by
            have hrc : (r1 : ℤ) = (c1 : ℤ) * (12 : ℤ) := by
              exact_mod_cast (by linarith : r1 = c1 * 12)
            have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (12 : ℤ) = (36 : ℤ) := by decide
            have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (36 : ℤ) + (12 : ℤ) := by
              calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (12 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (12 : ℤ) := by rw [hkmz]
                _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (12 : ℤ)) + (12 : ℤ) := by ring
                _ = (((k * c1) / 3 : ℕ) : ℤ) * (36 : ℤ) + (12 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 4 → u1 < 36 → v0 < 4 → v1 < 36 →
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
      set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (36 : ℤ)).toNat
      have hd1_lt : d1 < 36 := by
        have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (36 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 36); omega
      have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
        have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (36 : ℤ) ≠ 0)
        have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (36 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (36 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (36 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
      · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (36 : ℤ) ≠ 0)
        have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (36 : ℤ) = 0 := by omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 71 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 71 a2 b2 w
          match Nat.beq r.1 71 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 71 a2 b2 w).1 71 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 71 a2 b2 w).1 ≠ 71 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 71 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 71)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 71 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 40 31 25 29, 0), (s45Deg2 2 42 47 27, 0),
        (s45Deg2 24 38 52 47, 31), (s45Deg2 25 48 9 46, 15), (s45Deg2 56 17 35 26, 48),
        (s45Deg2 58 0 26 66, 50)]
    have hbaby_chk : chkChain (s45Deg2 40 31 25 29) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 40 31 25 29) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 71 (s45Deg2 58 32 29 22) && sieve45DivEq (stepAdd
        (getBaby 6) (s45Deg2 40 31 25 29) 46) (s45Deg2 58 32 29 22)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 58 32 29 22) ∧ toJ (s45Deg2 58 32 29 22) = (7 : ℤ) • g1 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 6) (s45Deg2 40 31 25 29) 46 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 71 _ hstepB_chk.1
      rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 6) (s45Deg2 40 31 25 29) 46 hvb hvg1 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 58 32 29 22, 0), (s45Deg2 12 46 56 15, 0),
        (s45Deg2 50 32 47 23, 36), (s45Deg2 6 26 51 68, 46), (s45Deg2 40 31 46 42, 18)]
    have hgiant_chk : chkChain (s45Deg2 58 32 29 22) giantTail s45Zero = true := by decide +kernel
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
            hchkChain (s45Deg2 58 32 29 22) ((7 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 53 60 69 45, 0), (s45Deg2 10 63 0 0, 0),
        (s45Deg2 53 60 2 26, 69)]
    have hext_chk0 : chkChain (s45Deg2 53 60 69 45) extTail0 s45Zero = true := by decide +kernel
    let getExt0 (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
    have hgetExt0 : ∀ i : ℕ, i < 4 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 53 60 69 45) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
            (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
        simpa only [getExt0, Nat.zero_add] using this
    let bst : Sieve45NatBST :=
        BinaryTree.node 15271431 (BinaryTree.node 6671446 (BinaryTree.node 2066825 (BinaryTree.node
        2382 (BinaryTree.node 47 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 1181447 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 5404071 (BinaryTree.node 4739938 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 6384807 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 10512727
        (BinaryTree.node 9522696 (BinaryTree.node 9129976 (BinaryTree.node 8757988 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 9908550 (BinaryTree.nil)
        (BinaryTree.nil))) (BinaryTree.node 14452130 (BinaryTree.node 11336792 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.node 14459578 (BinaryTree.nil) (BinaryTree.nil)))))
        (BinaryTree.node 19112634 (BinaryTree.node 16651148 (BinaryTree.node 16293776
        (BinaryTree.node 16257472 (BinaryTree.node 15877094 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 16335387 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 17574067 (BinaryTree.node 17025228 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 18544688 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 20375841
        (BinaryTree.node 19400669 (BinaryTree.node 19175349 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 20065888 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 21386006
        (BinaryTree.node 21042532 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 23894401
        (BinaryTree.nil) (BinaryTree.nil)))))
    let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (15271431, 0, 35, 0,
        0) (BinaryTree.node (6671446, 3, 2, 63, 0) (BinaryTree.node (2066825, 1, 28, 7,
        0) (BinaryTree.node (2382, 1, 20, 0, 67) (BinaryTree.node (47, 0, 18, 0,
        0) (BinaryTree.node (0, 0, 0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1181447, 0, 8, 0,
        18) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5404071, 1, 33, 38,
        43) (BinaryTree.node (4739938, 2, 22, 10,
        43) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6384807, 3, 4, 37,
        0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (10512727, 0, 1, 0,
        0) (BinaryTree.node (9522696, 1, 21, 70, 0) (BinaryTree.node (9129976, 1, 13, 66,
        55) (BinaryTree.node (8757988, 2, 4, 42,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9908550, 0, 2, 0,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (14452130, 2, 10, 52,
        1) (BinaryTree.node (11336792, 2, 26, 19,
        2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (14459578, 0, 24, 0,
        41) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (19112634, 1, 34, 8,
        46) (BinaryTree.node (16651148, 3, 23, 5, 24) (BinaryTree.node (16293776, 0, 31, 0,
        19) (BinaryTree.node (16257472, 3, 15, 1, 5) (BinaryTree.node (15877094, 0, 34, 0,
        46) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (16335387, 1, 23,
        39, 24) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17574067, 0, 19, 0,
        62) (BinaryTree.node (17025228, 2, 32, 29,
        19) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18544688, 2, 3, 26,
        0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (20375841, 3, 3, 33,
        0) (BinaryTree.node (19400669, 1, 32, 34, 19) (BinaryTree.node (19175349, 2, 11, 11,
        68) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20065888, 2, 28, 22,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (21386006, 1, 19, 40,
        62) (BinaryTree.node (21042532, 2, 14, 61,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (23894401, 1, 3, 33,
        0) (BinaryTree.nil) (BinaryTree.nil)))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
            let d1 := stepAdd (getGiant (c1 / 7)) (getBaby (c1 % 7)) w1
            let dc := stepAdd (getExt0 c0) d1 w0
            Nat.beq pk pk' && Nat.blt c0 4 && Nat.blt c1 36 && Nat.testBit
              0x80801c114404c18710b82008c810c0107 (c0 * 36 + c1) &&
              sieve45DivCanonical 71 d1 && sieve45DivCanonical 71 dc && Nat.beq (sieve45DivPack 71
                dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 c1 : ℕ, c0 < 4 ∧ c1 < 36 ∧ Nat.testBit 0x80801c114404c18710b82008c810c0107 (c0 * 36 +
          c1) = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
            (c1 : ℤ) • g1 ∧ sieve45DivPack 71 dc = pk := by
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
            have hc1_lt : c1 < 36 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
            rcases hgetGiant (c1 / 7) (by omega) with ⟨hvg, hjg⟩
            rcases hgetBaby (c1 % 7) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
            rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 71 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
            rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
            rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 71 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
            refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((7 * (c1 / 7) : ℕ) : ℤ) + ((c1 % 7 : ℕ) : ℤ) = (c1 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c1 7
            rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 71 37 57 true bst 0 ([(true,
        0xc00160000000a00000000000000090000001600020019000500050005), (true,
        0x700000000000a00000012000b001e001b0013000000000000001100090000), (true,
        0xc000000090000000000000021000100000021000000000000000000000006), (true,
        0x300000000001c0000001e000000000012001400000006001000000000)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0xc00160000000a00000000000000090000001600020019000500050005), (true,
        0x700000000000a00000012000b001e001b0013000000000000001100090000), (true,
        0xc000000090000000000000021000100000021000000000000000000000006), (true,
        0x300000000001c0000001e000000000012001400000006001000000000)]) = 64 := by decide
    have hyt_1 : sieve45CheckM1Tree 71 37 57 true bst 64 ([(false, 18), (false, 24), (false, 0),
        (false, 0), (false, 8), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_1 : sieve45YTreeLen ([(false, 18), (false, 24), (false, 0), (false, 0), (false, 8),
        (false, 5), (false, 5)]) = 7 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (37 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 71 d) = true := by
      by_cases hxc_0 : x.val < 64
      · exact hComb.2.2.2.2.2.2.2.2.2 71 37 57 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0xc00160000000a00000000000000090000001600020019000500050005), (true,
                      0x700000000000a00000012000b001e001b0013000000000000001100090000), (true,
                      0xc000000090000000000000021000100000021000000000000000000000006), (true,
                      0x300000000001c0000001e000000000012001400000006001000000000)]) hyt_0 x y W hy
                      hs (by omega) (by rw [hytlen_0]; omega) hW
      exact hComb.2.2.2.2.2.2.2.2.2 71 37 57 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 64 ([(false, 18), (false, 24), (false, 0), (false, 0), (false,
                      8), (false, 5), (false, 5)]) hyt_1 x y W hy hs
                        (by omega) (by rw [hytlen_1]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 71 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
        hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 71 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
    have hcode : (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 +
        (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat) = c0 * 36 + c1 := by
      have hnn0 := Int.emod_nonneg ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) (by omega : (4 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3)
          (by omega : (36 : ℤ) ≠ 0)
      have h0 : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) = (c0 : ℤ) := by
        rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) = (c1 : ℤ) := by
        rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 36 + c1 : ℕ) : ℤ).toNat = c0 * 36 + c1)
    rw [hcode]; exact hbit
  have hp_59 : Nat.testBit 0x35418d5e51e (((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 +
      (15 : ℤ) * m 3) % (42 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 59 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 59) ≠ 0 := by decide
    have h2 : (2 : ZMod 59) ≠ 0 := by decide
    have : Fact (Nat.Prime 59) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 59) ≠ 0) := ⟨h5⟩
    rcases hgp 59 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 59 := x.val_lt
    rcases hArith 59 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 59 h2 0
    set P1 := sieve45BasisModP 59 h2 1
    set P2 := sieve45BasisModP 59 h2 2
    set P3 := sieve45BasisModP 59 h2 3
    have hkr_0 : sieve45LinComb 59 (89) (0) (178) (1157) = s45Zero := by decide +kernel
    have hk0 : (89 : ℤ) • P0 + (0 : ℤ) • P1 + (178 : ℤ) • P2 + (1157 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 59 h2 valid toJ hM (89) (0) (178) (1157)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 59 (0) (89) (89) (1068) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (89 : ℤ) • P1 + (89 : ℤ) • P2 + (1068 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 59 h2 valid toJ hM (0) (89) (89) (1068)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 59 (0) (0) (267) (0) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (267 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 59 h2 valid toJ hM (0) (0) (267) (0)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 59 (0) (0) (0) (1246) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1246 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 59 h2 valid toJ hM (0) (0) (0) (1246)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 59 (0) (0) (89) (89) = s45Deg2 28 47 52 9 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 59 h2 valid toJ hM (0) (0) (89) (89)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 28 47 52 9) := hdg_0.1
    set g0 : J45 (ZMod 59) := toJ (s45Deg2 28 47 52 9)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (89 : ℤ) • P2 + (89 : ℤ) • P3 := hdg_0.2
    have hord0 : (42 : ℤ) • g0 = 0 := by
      have hlin : (42 : ℤ) • g0 = (0 : ℤ) • ((89 : ℤ) • P0 + (0 : ℤ) • P1 + (178 : ℤ) • P2 +
          (1157 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (89 : ℤ) • P1 + (89 : ℤ) • P2 +
          (1068 : ℤ) • P3) + (14 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (267 : ℤ) • P2 +
          (0 : ℤ) • P3) + (3 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (1246 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := ((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ)).toNat
    have ha0_lt : a0 < 42 := by
      have hnn : 0 ≤ (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ) < (42 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 :=
        by
      have hnn : 0 ≤ (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 +
          (15 : ℤ) * m 3) (42 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (89 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (89 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          ((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) • g0) +
          ((m 0) • ((89 : ℤ) • P0 + (0 : ℤ) • P1 + (178 : ℤ) • P2 + (1157 : ℤ) • P3) +
          (m 1) • ((0 : ℤ) • P0 + (89 : ℤ) • P1 + (89 : ℤ) • P2 + (1068 : ℤ) • P3) + (-m 0 + -m 1 +
          (-9 : ℤ) * m 2 + (-5 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (267 : ℤ) • P2 +
          (0 : ℤ) • P3) + (-m 0 + -m 1 + (-2 : ℤ) * m 2 + -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
          (0 : ℤ) • P2 + (1246 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 59 (sieve45Nsmul 59 21 (s45Deg2 28 47 52 9)) &&
        !(sieve45DivEq (sieve45Nsmul 59 21 (s45Deg2 28 47 52 9)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2 : (21 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 59 (sieve45Nsmul 59 21 (s45Deg2 28 47 52 9)) hnz_q2_chk.1
      rcases hComb.2.2.1 59 h2 valid toJ hM 21
          (by decide) (s45Deg2 28 47 52 9) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 59 21 (s45Deg2 28 47 52 9)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 59 21 (s45Deg2 28 47 52 9)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q3_chk : (sieve45DivCanonical 59 (sieve45Nsmul 59 14 (s45Deg2 28 47 52 9)) &&
        !(sieve45DivEq (sieve45Nsmul 59 14 (s45Deg2 28 47 52 9)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (14 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 59 (sieve45Nsmul 59 14 (s45Deg2 28 47 52 9)) hnz_q3_chk.1
      rcases hComb.2.2.1 59 h2 valid toJ hM 14
          (by decide) (s45Deg2 28 47 52 9) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 59 14 (s45Deg2 28 47 52 9)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 59 14 (s45Deg2 28 47 52 9)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hnz_q7_chk : (sieve45DivCanonical 59 (sieve45Nsmul 59 6 (s45Deg2 28 47 52 9)) &&
        !(sieve45DivEq (sieve45Nsmul 59 6 (s45Deg2 28 47 52 9)) s45Zero)) = true := by
          decide +kernel
    have hnz_q7 : (6 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
      have hne := hComb.2.1 59 (sieve45Nsmul 59 6 (s45Deg2 28 47 52 9)) hnz_q7_chk.1
      rcases hComb.2.2.1 59 h2 valid toJ hM 6
          (by decide) (s45Deg2 28 47 52 9) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 59 6 (s45Deg2 28 47 52 9)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 59 6 (s45Deg2 28 47 52 9)) s45Zero = true := by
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
    have hker : ∀ d0 : ℕ, d0 < 42 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 42 / Nat.gcd d0 42
      have hg_dvd : Nat.gcd d0 42 ∣ 42 := Nat.gcd_dvd_right d0 42
      have hg_lt : Nat.gcd d0 42 < 42 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                42) hd0))
      have ho_mul : o0 * Nat.gcd d0 42 = 42 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 42 := dvd_trans hqd ⟨Nat.gcd d0 42, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 42 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 42 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 42 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 42) * k := by rw [hqt]; ring
          _ = 42 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (42 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 42) o0 := by
            have hpos : 0 < Nat.gcd d0 42 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 42) := by
            have hpos : 0 < Nat.gcd d0 42 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 42 * (t * (d0 / Nat.gcd d0 42)) = Nat.gcd d0 42 * (o0 * k) := by
              calc Nat.gcd d0 42 * (t * (d0 / Nat.gcd d0 42)) = t * (Nat.gcd d0 42 *
                  (d0 / Nat.gcd d0 42)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 42)]
                _ = 42 * k := hk
                _ = (o0 * Nat.gcd d0 42) * k := by rw [ho_mul]
                _ = Nat.gcd d0 42 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 42
      have hr0_lt : r0 < 42 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 42
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((42 * ((t * d0) / 42) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((42 * ((t * d0) / 42) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (42 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 42 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 42
        have h1 : q * (t * d0) = 42 * (q * ((t * d0) / 42)) + q * r0 := by
          calc q * (t * d0) = q * (42 * ((t * d0) / 42) + r0) := by conv_lhs => rw [← hdiv]
            _ = 42 * (q * ((t * d0) / 42)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 42), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl | rfl
      · have hdvd_sq : 21 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 21 = 42 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (21 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((42 : ℤ) • g0) +
              (21 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (21 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 21)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (21 : ℤ) = (42 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (42 : ℤ) + (21 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (21 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (21 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (21 : ℤ)) + (21 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (42 : ℤ) + (21 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 14 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 14 = 42 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (14 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((42 : ℤ) • g0) +
              (14 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (14 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 14)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (14 : ℤ) = (42 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (42 : ℤ) + (14 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (14 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (14 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (14 : ℤ)) + (14 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (42 : ℤ) + (14 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
      · have hdvd_sq : 6 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 6 = 42 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 7 := by omega
        have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (6 : ℤ) • g0 = 0 := by
          have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((42 : ℤ) • g0) +
              (6 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (6 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 6)
            have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (7 : ℤ) * (6 : ℤ) = (42 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (42 : ℤ) + (6 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (6 : ℤ) := by rw [hrc]; ring
                _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (6 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (6 : ℤ)) + (6 : ℤ) := by ring
                _ = (((k * c) / 7 : ℕ) : ℤ) * (42 : ℤ) + (6 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q7 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 42 → v0 < 42 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (42 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (42 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (42 : ℤ) < (42 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 42 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (42 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (42 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (42 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 59 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 59 a2 b2 w
          match Nat.beq r.1 59 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 59 a2 b2 w).1 59 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 59 a2 b2 w).1 ≠ 59 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 59 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 59)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 59 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 28 47 52 9, 0), (s45Deg2 55 23 49 31, 0),
        (s45Deg2 49 14 27 18, 13), (s45Deg2 4 41 7 49, 51), (s45Deg2 17 34 35 49, 15),
        (s45Deg2 42 18 18 51, 28)]
    have hbaby_chk : chkChain (s45Deg2 28 47 52 9) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 28 47 52 9) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 59 (s45Deg2 35 16 50 48) && sieve45DivEq (stepAdd
        (getBaby 6) (s45Deg2 28 47 52 9) 1) (s45Deg2 35 16 50 48)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 35 16 50 48) ∧ toJ (s45Deg2 35 16 50 48) = (7 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 6) (s45Deg2 28 47 52 9) 1 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 59 _ hstepB_chk.1
      rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 6) (s45Deg2 28 47 52 9) 1 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 35 16 50 48, 0), (s45Deg2 7 5 0 4, 0),
        (s45Deg2 40 28 0 0, 28), (s45Deg2 7 5 0 55, 21), (s45Deg2 35 16 9 11, 44)]
    have hgiant_chk : chkChain (s45Deg2 35 16 50 48) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 6 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((7 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((7 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 35 16 50 48) ((7 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 5790316 (BinaryTree.node 2240707 (BinaryTree.node 1985500 (BinaryTree.node
        1790339 (BinaryTree.node 825300 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 2110957 (BinaryTree.node 2035706 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 4764346 (BinaryTree.node 3795166 (BinaryTree.node
        3784232 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4798874
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 7136752 (BinaryTree.node 6257767
        (BinaryTree.node 6076755 (BinaryTree.node 5803606 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 6542212 (BinaryTree.node 6527654 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 10346862 (BinaryTree.node 10299600
        (BinaryTree.node 10093843 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 11299629 (BinaryTree.nil) (BinaryTree.nil))))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (5790316, 40,
        56) (BinaryTree.node (2240707, 38, 7) (BinaryTree.node (1985500, 22,
        13) (BinaryTree.node (1790339, 36, 27) (BinaryTree.node (825300, 14,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2110957, 18,
        10) (BinaryTree.node (2035706, 1,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4764346, 16,
        38) (BinaryTree.node (3795166, 3, 0) (BinaryTree.node (3784232, 13,
        28) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4798874, 10,
        58) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7136752, 23,
        10) (BinaryTree.node (6257767, 27, 1) (BinaryTree.node (6076755, 15,
        50) (BinaryTree.node (5803606, 8,
        51) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6542212, 2,
        0) (BinaryTree.node (6527654, 34,
        10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (10346862, 20,
        40) (BinaryTree.node (10299600, 41, 28) (BinaryTree.node (10093843, 4,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11299629, 28,
        0) (BinaryTree.nil) (BinaryTree.nil))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 7)) (getBaby (c0 % 7)) w0
            Nat.beq pk pk' && Nat.blt c0 42 && Nat.testBit 0x35418d5e51e c0 &&
              sieve45DivCanonical 59 dc && Nat.beq (sieve45DivPack 59 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 42 ∧ Nat.testBit 0x35418d5e51e c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 59 dc = pk := by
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
            have hc0_lt : c0 < 42 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 7 < 6 := by omega
            have hb_lt : c0 % 7 < 7 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 7) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 7) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 59 _ hchk.1.1.1.2
            rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
            refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((7 * (c0 / 7) : ℕ) : ℤ) + ((c0 % 7 : ℕ) : ℤ) = (c0 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c0 7
            rw [hjd, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 59 89 12 true bst 0 ([(true,
        0x18000000000000000000000000001400000000000c0019000500050005), (true,
        0xd0000001100000000000b00150000000000120000000f0000000000040000), (true,
        0xc00080006000000000000000c00000016001b0010000400090000001a), (false, 28), (false, 0),
        (false, 19), (false, 0), (false, 2), (false, 0), (false, 13), (false, 0), (false, 29),
        (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x18000000000000000000000000001400000000000c0019000500050005), (true,
        0xd0000001100000000000b00150000000000120000000f0000000000040000), (true,
        0xc00080006000000000000000c00000016001b0010000400090000001a), (false, 28), (false, 0),
        (false, 19), (false, 0), (false, 2), (false, 0), (false, 13), (false, 0), (false, 29),
        (false, 5), (false, 5)]) = 59 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (89 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 59 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 59 89 12 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x18000000000000000000000000001400000000000c0019000500050005), (true,
                      0xd0000001100000000000b00150000000000120000000f0000000000040000), (true,
                      0xc00080006000000000000000c00000016001b0010000400090000001a), (false, 28),
                      (false, 0), (false, 19), (false, 0), (false, 2), (false, 0), (false, 13),
                      (false, 0), (false, 29), (false, 5), (false, 5)]) hyt_0 x y W hy hs
                        (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 59 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 59 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  have hp_41 : Nat.testBit 0x400121800401285110604a800ec ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) +
      (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) =
      true := by
    have hp : Sieve45GoodPrime 41 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 41) ≠ 0 := by decide
    have h2 : (2 : ZMod 41) ≠ 0 := by decide
    have : Fact (Nat.Prime 41) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 41) ≠ 0) := ⟨h5⟩
    rcases hgp 41 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 41 := x.val_lt
    rcases hArith 41 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 41 h2 0
    set P1 := sieve45BasisModP 41 h2 1
    set P2 := sieve45BasisModP 41 h2 2
    set P3 := sieve45BasisModP 41 h2 3
    have hkr_0 : sieve45LinComb 41 (17) (0) (51) (85) = s45Zero := by decide +kernel
    have hk0 : (17 : ℤ) • P0 + (0 : ℤ) • P1 + (51 : ℤ) • P2 + (85 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 41 h2 valid toJ hM (17) (0) (51) (85)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 41 (0) (34) (0) (85) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (34 : ℤ) • P1 + (0 : ℤ) • P2 + (85 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 41 h2 valid toJ hM (0) (34) (0) (85)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 41 (0) (0) (68) (204) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (68 : ℤ) • P2 + (204 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 41 h2 valid toJ hM (0) (0) (68) (204)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 41 (0) (0) (0) (238) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (238 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 41 h2 valid toJ hM (0) (0) (0) (238)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 41 (0) (0) (17) (51) = s45Deg2 4 3 7 12 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 41 h2 valid toJ hM (0) (0) (17) (51)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 4 3 7 12) := hdg_0.1
    set g0 : J45 (ZMod 41) := toJ (s45Deg2 4 3 7 12)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (17 : ℤ) • P2 + (51 : ℤ) • P3 := hdg_0.2
    have hord0 : (4 : ℤ) • g0 = 0 := by
      have hlin : (4 : ℤ) • g0 = (0 : ℤ) • ((17 : ℤ) • P0 + (0 : ℤ) • P1 + (51 : ℤ) • P2 +
          (85 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (34 : ℤ) • P1 + (0 : ℤ) • P2 +
          (85 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (68 : ℤ) • P2 +
          (204 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (238 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    have hdge_1 : sieve45LinComb 41 (0) (17) (0) (34) = s45Deg2 21 27 22 25 := by decide +kernel
    have hdg_1 := hComb.2.2.2.2.1 41 h2 valid toJ hM (0) (17) (0) (34)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
    rw [hdge_1] at hdg_1
    have hvg1 : valid (s45Deg2 21 27 22 25) := hdg_1.1
    set g1 : J45 (ZMod 41) := toJ (s45Deg2 21 27 22 25)
    have hg1_eq : g1 = (0 : ℤ) • P0 + (17 : ℤ) • P1 + (0 : ℤ) • P2 + (34 : ℤ) • P3 := hdg_1.2
    have hord1 : (28 : ℤ) • g1 = 0 := by
      have hlin : (28 : ℤ) • g1 = (0 : ℤ) • ((17 : ℤ) • P0 + (0 : ℤ) • P1 + (51 : ℤ) • P2 +
          (85 : ℤ) • P3) + (14 : ℤ) • ((0 : ℤ) • P0 + (34 : ℤ) • P1 + (0 : ℤ) • P2 +
          (85 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (68 : ℤ) • P2 +
          (204 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (238 : ℤ) • P3) := by rw [hg1_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := ((m 0 + m 2) % (4 : ℤ)).toNat
    have ha0_lt : a0 < 4 := by
      have hnn : 0 ≤ (m 0 + m 2) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (m 0 + m 2) % (4 : ℤ) < (4 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : (m 0 + m 2) • g0 = (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ (m 0 + m 2) % (4 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = (m 0 + m 2) % (4 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (m 0 + m 2) (4 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    set a1 : ℕ := (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
        (26 : ℤ) * m 3) % (28 : ℤ)).toNat
    have ha1_lt : a1 < 28 := by
      have hnn : 0 ≤ ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
          (26 : ℤ) * m 3) % (28 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ) <
          (28 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have ha1_smul : ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) • g1 =
        (a1 : ℤ) • g1 := by
      have hnn : 0 ≤ ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
          (26 : ℤ) * m 3) % (28 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a1 : ℤ) = ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
          (26 : ℤ) * m 3) % (28 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
          (26 : ℤ) * m 3) (28 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
    have hphi_m : (17 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
      have h1 : (17 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          ((m 0 + m 2) • g0 + ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 +
          (26 : ℤ) * m 3) • g1) + ((m 0) • ((17 : ℤ) • P0 + (0 : ℤ) • P1 + (51 : ℤ) • P2 +
          (85 : ℤ) • P3) + ((-10 : ℤ) * m 0 + (-2 : ℤ) * m 1 + (-3 : ℤ) * m 2 +
          (-13 : ℤ) * m 3) • ((0 : ℤ) • P0 + (34 : ℤ) • P1 + (0 : ℤ) • P2 + (85 : ℤ) • P3) +
          (-m 0) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (68 : ℤ) • P2 + (204 : ℤ) • P3) + (m 0 +
          m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (238 : ℤ) • P3)) := by
        rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_0_1_chk : (sieve45DivCanonical 41 (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) &&
        !(sieve45DivEq (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2_0_1 : (14 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
      have hne := hComb.2.1 41 (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) hnz_q2_0_1_chk.1
      rcases hComb.2.2.1 41 h2 valid toJ hM 14
          (by decide) (s45Deg2 21 27 22 25) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
    have hnz_q2_1_0_chk : (sieve45DivCanonical 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) &&
        !(sieve45DivEq (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) s45Zero)) = true := by decide +kernel
    have hnz_q2_1_0 : (2 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
      have hne := hComb.2.1 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) hnz_q2_1_0_chk.1
      rcases hComb.2.2.1 41 h2 valid toJ hM 2 (by decide) (s45Deg2 4 3 7 12) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
    have hc_q2_1_1_p0 : sieve45DivCanonical 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) = true := by
      decide +kernel
    have h_q2_1_1_p0 := hComb.2.2.1 41 h2 valid toJ hM 2
        (by decide) (s45Deg2 4 3 7 12) hvg0 (hComb.2.1 41 _ hc_q2_1_1_p0)
    have hv_q2_1_1_p0 : valid (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) := h_q2_1_1_p0.1
    have hj_q2_1_1_p0 : toJ (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) = (2 : ℤ) • g0 := by
      rw [h_q2_1_1_p0.2]; exact (natCast_zsmul g0 2).symm
    have hc_q2_1_1_p1 : sieve45DivCanonical 41 (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) = true :=
        by decide +kernel
    have h_q2_1_1_p1 := hComb.2.2.1 41 h2 valid toJ hM 14
        (by decide) (s45Deg2 21 27 22 25) hvg1 (hComb.2.1 41 _ hc_q2_1_1_p1)
    have hv_q2_1_1_p1 : valid (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) := h_q2_1_1_p1.1
    have hj_q2_1_1_p1 : toJ (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25)) = (14 : ℤ) • g1 := by
      rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 14).symm
    have hc_q2_1_1_c1 : sieve45DivCanonical 41 (sieve45Add 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12))
        (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25))) = true := by decide +kernel
    have h_q2_1_1_c1 :=
        hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 41 _ hc_q2_1_1_c1)
    have hj_q2_1_1_c1 : toJ (sieve45Add 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) (sieve45Nsmul 41
        14 (s45Deg2 21 27 22 25))) = (2 : ℤ) • g0 + (14 : ℤ) • g1 := by
          rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
    have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12))
        (sieve45Nsmul 41 14 (s45Deg2 21 27 22 25))) s45Zero = false := by decide +kernel
    have hnz_q2_1_1 : (2 : ℤ) • g0 + (14 : ℤ) • g1 ≠ 0 := by
      intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
        (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
      have h1 : sieve45DivEq (sieve45Add 41 (sieve45Nsmul 41 2 (s45Deg2 4 3 7 12)) (sieve45Nsmul 41
          14 (s45Deg2 21 27 22 25))) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
    have hnz_q7_chk : (sieve45DivCanonical 41 (sieve45Nsmul 41 4 (s45Deg2 21 27 22 25)) &&
        !(sieve45DivEq (sieve45Nsmul 41 4 (s45Deg2 21 27 22 25)) s45Zero)) = true := by
          decide +kernel
    have hnz_q7 : (4 : ℤ) • g1 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
      have hne := hComb.2.1 41 (sieve45Nsmul 41 4 (s45Deg2 21 27 22 25)) hnz_q7_chk.1
      rcases hComb.2.2.1 41 h2 valid toJ hM 4
          (by decide) (s45Deg2 21 27 22 25) hvg1 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 41 4 (s45Deg2 21 27 22 25)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 41 4 (s45Deg2 21 27 22 25)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 28 → q = 2 ∨ q = 7 := by
      intro q hqp hqd
      have hle : q ≤ 28 := Nat.le_of_dvd (by omega) hqd
      have hprod : 28 = 2 * 2 * 7 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with ((h0 | h1) | h2)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
    have hker : ∀ d0 d1 : ℕ, d0 < 4 → d1 < 28 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
        d0 = 0 ∧ d1 = 0 := by
      intro d0 d1 hd0 hd1 h0; by_contra hne
      set o0 := 4 / Nat.gcd d0 4
      have ho0_mul : o0 * Nat.gcd d0 4 = 4 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 4)
      have ho0_dvd_s : o0 ∣ 28 := dvd_trans ⟨Nat.gcd d0 4, ho0_mul.symm⟩ (by decide : 4 ∣ 28)
      set o1 := 28 / Nat.gcd d1 28
      have ho1_mul : o1 * Nat.gcd d1 28 = 28 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 28)
      have ho1_dvd_s : o1 ∣ 28 := dvd_trans ⟨Nat.gcd d1 28, ho1_mul.symm⟩ (by decide : 28 ∣ 28)
      set L := Nat.lcm o0 o1
      have hL_dvd : L ∣ 28 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
          have hgeq : Nat.gcd d1 28 = 28 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
          exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 28) hd1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
      have hqs : q ∣ 28 := dvd_trans hqd hL_dvd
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
        have h1 : (t : ℤ) • ((d0 : ℤ) • g0) = ((t * d0 : ℕ) : ℤ) • g0 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d0 : ℕ) : ℤ) = ((4 * ((t * d0) / 4) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (4 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add]
      set r1 := (t * d1) % 28
      have hr1_lt : r1 < 28 := Nat.mod_lt _ (by omega)
      have hsdvd1 : 28 ∣ q * (t * d1) := by
        rcases ho1_dvd_L with ⟨u, hu⟩
        rcases Nat.gcd_dvd_left d1 28 with ⟨k, hk⟩
        exact ⟨u * k, by
            calc q * (t * d1) = L * (Nat.gcd d1 28 * k) := by
                  (conv_lhs => rw [← mul_assoc, hqt, hk])
          _ = (o1 * Nat.gcd d1 28) * (u * k) := by rw [hu]; ring
          _ = 28 * (u * k) := by rw [ho1_mul]⟩
      have hqr1 : 28 ∣ q * r1 := by
        have hdiv := Nat.div_add_mod (t * d1) 28
        have h1 : q * (t * d1) = 28 * (q * ((t * d1) / 28)) + q * r1 := by
          calc q * (t * d1) = q * (28 * ((t * d1) / 28) + r1) := by conv_lhs => rw [← hdiv]
            _ = 28 * (q * ((t * d1) / 28)) + q * r1 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d1) / 28), rfl⟩).mp (h1 ▸ hsdvd1)
      have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
        have hdiv := Nat.div_add_mod (t * d1) 28
        have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by
          push_cast; rw [mul_zsmul]
        have hcast : ((t * d1 : ℕ) : ℤ) = ((28 * ((t * d1) / 28) : ℕ) : ℤ) + (r1 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero,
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
          have hpos : 0 < Nat.gcd d1 28 := Nat.gcd_pos_of_pos_right d1 (by omega)
          have hcop : Nat.Coprime (d1 / Nat.gcd d1 28) o1 := by
            simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o1 ∣ t * (d1 / Nat.gcd d1 28) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
            calc Nat.gcd d1 28 * (t * (d1 / Nat.gcd d1 28)) = t * (Nat.gcd d1 28 *
                (d1 / Nat.gcd d1 28)) := by ring
              _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 28)]
              _ = 28 * k := hk
              _ = (o1 * Nat.gcd d1 28) * k := by rw [ho1_mul]
              _ = Nat.gcd d1 28 * (o1 * k) := by ring)⟩
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
        have := hqp.two_le; nlinarith
      rcases hq_fac q hqp hqs with rfl | rfl
      · -- q = 2, q_rk = 2
        have hdvd_0 : 2 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 2 = 4 by decide]; exact hqr0)
        rcases hdvd_0 with ⟨c0, hc0⟩
        have hc0_lt : c0 < 2 := by omega
        have hdvd_1 : 14 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 2) (by rw [show 2 * 14 = 28 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 2 := by omega
        have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
        have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
        rcases hc0_cases with rfl | rfl
        · rcases hc1_cases with rfl | rfl
          · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
          · have hrv_0 : r0 = 0 := by omega
            have hrv_1 : r1 = 14 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_0_1 hr_sum0
        · rcases hc1_cases with rfl | rfl
          · have hrv_0 : r0 = 2 := by omega
            have hrv_1 : r1 = 0 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_0 hr_sum0
          · have hrv_0 : r0 = 2 := by omega
            have hrv_1 : r1 = 14 := by omega
            simp only [hrv_0, hrv_1, Nat.cast_ofNat] at hr_sum0
            exact hnz_q2_1_1 hr_sum0
      · -- q = 7, q_rk = 1
        have hr0_z : r0 = 0 := by
          have hcop : Nat.Coprime 4 7 := by decide
          exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
        have hdvd_1 : 4 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
            (by omega : 0 < 7) (by rw [show 7 * 4 = 28 by decide]; exact hqr1)
        rcases hdvd_1 with ⟨c1, hc1⟩
        have hc1_lt : c1 < 7 := by omega
        have hc_pos : 0 < c1 := by
          by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
        have hr_last0 : (r1 : ℤ) • g1 = 0 := by
          simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
        have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
        rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (4 : ℤ) • g1 = 0 := by
          have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
          have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((28 : ℤ) • g1) +
              (4 : ℤ) • g1 := by
            have hrc : (r1 : ℤ) = (c1 : ℤ) * (4 : ℤ) := by
              exact_mod_cast (by linarith : r1 = c1 * 4)
            have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (7 : ℤ) * (4 : ℤ) = (28 : ℤ) := by decide
            have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (28 : ℤ) + (4 : ℤ) := by
              calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (4 : ℤ) := by rw [hrc]; ring
                _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (4 : ℤ) := by rw [hkmz]
                _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (4 : ℤ)) + (4 : ℤ) := by ring
                _ = (((k * c1) / 7 : ℕ) : ℤ) * (28 : ℤ) + (4 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q7 h1
    have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 4 → u1 < 28 → v0 < 4 → v1 < 28 →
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
      set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ)).toNat
      have hd1_lt : d1 < 28 := by
        have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 28); omega
      have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
        have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
        have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (28 : ℤ)
        rw [← hdiv, add_zsmul, mul_comm (28 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
      · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (28 : ℤ) ≠ 0)
        have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (28 : ℤ) = 0 := by omega
        rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 41 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 41 a2 b2 w
          match Nat.beq r.1 41 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 41 a2 b2 w).1 41 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 41 a2 b2 w).1 ≠ 41 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 41 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 41)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 41 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 21 27 22 25, 0), (s45Deg2 22 4 38 13, 0),
        (s45Deg2 0 32 33 8, 25), (s45Deg2 7 28 39 12, 14), (s45Deg2 18 30 25 1, 15)]
    have hbaby_chk : chkChain (s45Deg2 21 27 22 25) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 6 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 21 27 22 25) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 41 (s45Deg2 15 19 26 26) && sieve45DivEq (stepAdd
        (getBaby 5) (s45Deg2 21 27 22 25) 30) (s45Deg2 15 19 26 26)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 15 19 26 26) ∧ toJ (s45Deg2 15 19 26 26) = (6 : ℤ) • g1 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 5) (s45Deg2 21 27 22 25) 30 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 41 _ hstepB_chk.1
      rcases hgetBaby 5 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 5) (s45Deg2 21 27 22 25) 30 hvb hvg1 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 15 19 26 26, 0), (s45Deg2 2 14 36 28, 0),
        (s45Deg2 37 21 20 17, 2), (s45Deg2 7 28 2 29, 25)]
    have hgiant_chk : chkChain (s45Deg2 15 19 26 26) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 5 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((6 * j : ℕ) : ℤ) • g1 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((6 : ℤ) • g1) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 15 19 26 26) ((6 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let extTail0 : List (Sieve45Div × Nat) := [(s45Deg2 4 3 7 12, 0), (s45Deg2 2 7 0 0, 0),
        (s45Deg2 4 3 34 29, 31)]
    have hext_chk0 : chkChain (s45Deg2 4 3 7 12) extTail0 s45Zero = true := by decide +kernel
    let getExt0 (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
    have hgetExt0 : ∀ i : ℕ, i < 4 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 4 3 7 12) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
            (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
        simpa only [getExt0, Nat.zero_add] using this
    let bst : Sieve45NatBST :=
        BinaryTree.node 1435329 (BinaryTree.node 597194 (BinaryTree.node 354707 (BinaryTree.node
        113876 (BinaryTree.node 22 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 151426
        (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 484952 (BinaryTree.node 423974
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1213757
        (BinaryTree.node 961719 (BinaryTree.node 609835 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 1429502 (BinaryTree.node 1395738 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 2301728 (BinaryTree.node 1936699
        (BinaryTree.node 1838128 (BinaryTree.node 1465587 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 2262016 (BinaryTree.node 2057672 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 2554254 (BinaryTree.node 2474794
        (BinaryTree.node 2345819 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 2786666 (BinaryTree.node 2733480 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))))
    let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (1435329, 3, 22, 1,
        23) (BinaryTree.node (597194, 0, 7, 0, 4) (BinaryTree.node (354707, 2, 4, 21,
        0) (BinaryTree.node (113876, 0, 5, 0, 0) (BinaryTree.node (22, 2, 14, 0,
        13) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (151426, 1, 12, 1,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (484952, 1, 20, 22,
        39) (BinaryTree.node (423974, 2, 1, 8,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1213757, 1, 27,
        7, 12) (BinaryTree.node (961719, 0, 2, 0, 0) (BinaryTree.node (609835, 0, 3, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1429502, 1, 22,
        20, 23) (BinaryTree.node (1395738, 0, 19, 0,
        32) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (2301728, 0,
        21, 0, 29) (BinaryTree.node (1936699, 0, 26, 0, 28) (BinaryTree.node (1838128, 0, 6, 0,
        0) (BinaryTree.node (1465587, 1, 6, 40,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2262016, 1, 16,
        5, 10) (BinaryTree.node (2057672, 3, 0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2554254, 3, 5,
        38, 0) (BinaryTree.node (2474794, 2, 27, 33, 12) (BinaryTree.node (2345819, 3, 8, 19,
        15) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2786666, 0, 23,
        0, 28) (BinaryTree.node (2733480, 1, 5, 10,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
            let d1 := stepAdd (getGiant (c1 / 6)) (getBaby (c1 % 6)) w1
            let dc := stepAdd (getExt0 c0) d1 w0
            Nat.beq pk pk' && Nat.blt c0 4 && Nat.blt c1 28 && Nat.testBit
              0x400121800401285110604a800ec (c0 * 28 + c1) &&
              sieve45DivCanonical 41 d1 && sieve45DivCanonical 41 dc && Nat.beq (sieve45DivPack 41
                dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 c1 : ℕ, c0 < 4 ∧ c1 < 28 ∧ Nat.testBit 0x400121800401285110604a800ec (c0 * 28 + c1) =
          true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
            (c1 : ℤ) • g1 ∧ sieve45DivPack 41 dc = pk := by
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
            have hc1_lt : c1 < 28 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
            rcases hgetGiant (c1 / 6) (by omega) with ⟨hvg, hjg⟩
            rcases hgetBaby (c1 % 6) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
            rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 41 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
            rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
            rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 41 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
            refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((6 * (c1 / 6) : ℕ) : ℤ) + ((c1 % 6 : ℕ) : ℤ) = (c1 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c1 6
            rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 41 17 33 true bst 0 ([(true,
        0x8000b00000014000000000000000c000d000000000010000500050005), (true,
        0x1100000000000c0010001400130000000000030000000000000009), (false, 0), (false, 19), (false,
        0), (false, 2), (false, 0), (false, 19), (false, 9), (false, 5), (false, 5)]) = true := by
          decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x8000b00000014000000000000000c000d000000000010000500050005), (true,
        0x1100000000000c0010001400130000000000030000000000000009), (false, 0), (false, 19), (false,
        0), (false, 2), (false, 0), (false, 19), (false, 9), (false, 5), (false, 5)]) = 41 := by
          decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (17 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 41 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 41 17 33 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x8000b00000014000000000000000c000d000000000010000500050005), (true,
                      0x1100000000000c0010001400130000000000030000000000000009), (false, 0),
                      (false, 19), (false, 0), (false, 2), (false, 0), (false, 19), (false, 9),
                      (false, 5), (false, 5)]) hyt_0 x y W hy hs
                        (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 41 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
        hvdc, hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 41 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
      rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
    have hcode : ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) + (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 +
        (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = c0 * 28 + c1 := by
      have hnn0 := Int.emod_nonneg (m 0 + m 2) (by omega : (4 : ℤ) ≠ 0)
      have hnn1 := Int.emod_nonneg ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3)
          (by omega : (28 : ℤ) ≠ 0)
      have h0 : (m 0 + m 2) % (4 : ℤ) = (c0 : ℤ) := by
        rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
      have h1 : ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ) =
          (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
      rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 28 + c1 : ℕ) : ℤ).toNat = c0 * 28 + c1)
    rw [hcode]; exact hbit
  exact ⟨hp_103, hp_71, hp_59, hp_41⟩

end SingmastersConjecture
