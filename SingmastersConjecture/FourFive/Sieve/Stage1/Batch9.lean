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
# Mordell–Weil Sieve Stage 1 Batch9 (Pillar 6)

Proves `sieve45_stage1_batch_9` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch9`). -/
theorem sieve45_stage1_batch_9 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 ((((m 1) % (2 : ℤ)) * (900 : ℤ) + (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 251 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 251) ≠ 0 := by decide
  have h2 : (2 : ZMod 251) ≠ 0 := by decide
  have : Fact (Nat.Prime 251) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 251) ≠ 0) := ⟨h5⟩
  rcases hgp 251 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 251 := x.val_lt
  rcases hArith 251 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 251 h2 0
  set P1 := sieve45BasisModP 251 h2 1
  set P2 := sieve45BasisModP 251 h2 2
  set P3 := sieve45BasisModP 251 h2 3
  have hkr_0 : sieve45LinComb 251 (37) (0) (0) (925) = s45Zero := by decide +kernel
  have hk0 : (37 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (925 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 251 h2 valid toJ hM (37) (0) (0) (925)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 251 (0) (74) (592) (1665) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (74 : ℤ) • P1 + (592 : ℤ) • P2 + (1665 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 251 h2 valid toJ hM (0) (74) (592) (1665)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 251 (0) (0) (666) (1295) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (666 : ℤ) • P2 + (1295 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 251 h2 valid toJ hM (0) (0) (666) (1295)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 251 (0) (0) (0) (1850) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1850 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 251 h2 valid toJ hM (0) (0) (0) (1850)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 251 (0) (37) (629) (1480) = s45Deg1 189 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 251 h2 valid toJ hM (0) (37) (629) (1480)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg1 189 0) := hdg_0.1
  set g0 : J45 (ZMod 251) := toJ (s45Deg1 189 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (37 : ℤ) • P1 + (629 : ℤ) • P2 + (1480 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (925 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (74 : ℤ) • P1 + (592 : ℤ) • P2 +
        (1665 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (666 : ℤ) • P2 +
        (1295 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1850 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 251 (0) (0) (37) (74) = s45Deg2 17 100 141 232 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 251 h2 valid toJ hM (0) (0) (37) (74)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 17 100 141 232) := hdg_1.1
  set g1 : J45 (ZMod 251) := toJ (s45Deg2 17 100 141 232)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (37 : ℤ) • P2 + (74 : ℤ) • P3 := hdg_1.2
  have hord1 : (900 : ℤ) • g1 = 0 := by
    have hlin : (900 : ℤ) • g1 = (0 : ℤ) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (925 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (74 : ℤ) • P1 + (592 : ℤ) • P2 +
        (1665 : ℤ) • P3) + (50 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (666 : ℤ) • P2 +
        (1295 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1850 : ℤ) • P3) := by rw [hg1_eq]; module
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
  set a1 : ℕ := (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
      (18 : ℤ) * m 3) % (900 : ℤ)).toNat
  have ha1_lt : a1 < 900 := by
    have hnn : 0 ≤ ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (900 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ) <
        (900 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (900 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (900 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) (900 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (900 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (37 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (37 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1) • g0 + ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) • g1) + ((m 0) • ((37 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (925 : ℤ) • P3) + ((0 : ℤ)) • ((0 : ℤ) • P0 + (74 : ℤ) • P1 + (592 : ℤ) • P2 +
        (1665 : ℤ) • P3) + ((-25 : ℤ) * m 0 + (-44 : ℤ) * m 1 + (-48 : ℤ) * m 2 +
        -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (666 : ℤ) • P2 + (1295 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1850 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 251 (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) &&
      !(sieve45DivEq (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (450 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 251 (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 251 h2 valid toJ hM 450
        (by decide) (s45Deg2 17 100 141 232) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 251 (s45Deg1 189 0) && !(sieve45DivEq (s45Deg1 189 0)
      s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg1 189 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg1 189 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg1 189 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 251 (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 251 h2 valid toJ hM 450
      (by decide) (s45Deg2 17 100 141 232) hvg1 (hComb.2.1 251 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 251 450 (s45Deg2 17 100 141 232)) = (450 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 450).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 251 (sieve45Add 251 (s45Deg1 189 0) (sieve45Nsmul 251 450
      (s45Deg2 17 100 141 232))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 251 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 251 (s45Deg1 189 0) (sieve45Nsmul 251 450 (s45Deg2 17 100 141
      232))) = (1 : ℤ) • g0 + (450 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 251 (s45Deg1 189 0) (sieve45Nsmul 251 450 (s45Deg2
      17 100 141 232))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (450 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 251 (s45Deg1 189 0) (sieve45Nsmul 251 450 (s45Deg2 17 100 141
        232))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 251 (sieve45Nsmul 251 300 (s45Deg2 17 100 141 232)) &&
      !(sieve45DivEq (sieve45Nsmul 251 300 (s45Deg2 17 100 141 232)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (300 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 251 (sieve45Nsmul 251 300 (s45Deg2 17 100 141 232)) hnz_q3_chk.1
    rcases hComb.2.2.1 251 h2 valid toJ hM 300
        (by decide) (s45Deg2 17 100 141 232) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 251 300 (s45Deg2 17 100 141 232)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 251 300 (s45Deg2 17 100 141 232)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 251 (sieve45Nsmul 251 180 (s45Deg2 17 100 141 232)) &&
      !(sieve45DivEq (sieve45Nsmul 251 180 (s45Deg2 17 100 141 232)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (180 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 251 (sieve45Nsmul 251 180 (s45Deg2 17 100 141 232)) hnz_q5_chk.1
    rcases hComb.2.2.1 251 h2 valid toJ hM 180
        (by decide) (s45Deg2 17 100 141 232) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 251 180 (s45Deg2 17 100 141 232)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 251 180 (s45Deg2 17 100 141 232)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 900 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 900 := Nat.le_of_dvd (by omega) hqd
    have hprod : 900 = 2 * 2 * 3 * 3 * 5 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((((h0 | h1) | h2) | h3) | h4) | h5)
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
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 900 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 900 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 900)
    set o1 := 900 / Nat.gcd d1 900
    have ho1_mul : o1 * Nat.gcd d1 900 = 900 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 900)
    have ho1_dvd_s : o1 ∣ 900 := dvd_trans ⟨Nat.gcd d1 900, ho1_mul.symm⟩ (by decide : 900 ∣ 900)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 900 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
        have hgeq : Nat.gcd d1 900 = 900 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 900) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 900 := dvd_trans hqd hL_dvd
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
    set r1 := (t * d1) % 900
    have hr1_lt : r1 < 900 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 900 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 900 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 900 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 900) * (u * k) := by rw [hu]; ring
        _ = 900 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 900 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 900
      have h1 : q * (t * d1) = 900 * (q * ((t * d1) / 900)) + q * r1 := by
        calc q * (t * d1) = q * (900 * ((t * d1) / 900) + r1) := by conv_lhs => rw [← hdiv]
          _ = 900 * (q * ((t * d1) / 900)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 900), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 900
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((900 * ((t * d1) / 900) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (900 : ℤ), mul_zsmul, hord1, smul_zero,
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
        have hpos : 0 < Nat.gcd d1 900 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 900) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 900) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 900 * (t * (d1 / Nat.gcd d1 900)) = t * (Nat.gcd d1 900 *
              (d1 / Nat.gcd d1 900)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 900)]
            _ = 900 * k := hk
            _ = (o1 * Nat.gcd d1 900) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 900 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 450 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 450 = 900 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 450 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 450 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 300 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 300 = 900 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (300 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((900 : ℤ) • g1) +
            (300 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (300 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 300)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (300 : ℤ) = (900 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (900 : ℤ) + (300 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (300 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (300 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (300 : ℤ)) + (300 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (900 : ℤ) + (300 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 5 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 180 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 180 = 900 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 5 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (180 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 5 * ((k * c1) / 5) + 1 := by linarith [Nat.div_add_mod (k * c1) 5]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 5 : ℕ) : ℤ) • ((900 : ℤ) • g1) +
            (180 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (180 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 180)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (180 : ℤ) = (900 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 5 : ℕ) : ℤ) * (900 : ℤ) + (180 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (180 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c1) / 5 : ℕ) : ℤ) + 1) * (180 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (180 : ℤ)) + (180 : ℤ) := by ring
              _ = (((k * c1) / 5 : ℕ) : ℤ) * (900 : ℤ) + (180 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 900 → v0 < 2 → v1 < 900 →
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
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (900 : ℤ)).toNat
    have hd1_lt : d1 < 900 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (900 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 900); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (900 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (900 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (900 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (900 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (900 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (900 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 251 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 251 a2 b2 w
        match Nat.beq r.1 251 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 251 a2 b2 w).1 251 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 251 a2 b2 w).1 ≠ 251 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 251 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 251)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 251 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 17 100 141 232, 0), (s45Deg2 107 109 76 221,
      0), (s45Deg2 127 86 34 120, 152), (s45Deg2 2 108 216 154, 212), (s45Deg2 138 142 118 9, 8),
      (s45Deg2 150 185 147 78, 167), (s45Deg2 181 142 20 72, 77), (s45Deg2 112 51 29 233, 132),
      (s45Deg2 124 242 24 68, 217), (s45Deg2 240 201 4 168, 193), (s45Deg2 156 42 85 90, 2),
      (s45Deg2 176 214 98 33, 141), (s45Deg2 104 214 87 173, 15), (s45Deg2 221 58 204 29, 209),
      (s45Deg2 187 11 161 188, 226), (s45Deg2 181 190 27 38, 139), (s45Deg2 141 128 120 83, 154),
      (s45Deg2 237 176 142 108, 185), (s45Deg2 56 46 31 155, 174), (s45Deg2 158 195 203 214, 100),
      (s45Deg2 104 156 158 181, 170), (s45Deg2 206 135 226 43, 153), (s45Deg2 124 211 44 27, 104),
      (s45Deg2 221 182 142 190, 28), (s45Deg2 1 60 233 60, 63), (s45Deg2 3 35 42 209, 102),
      (s45Deg2 142 142 215 103, 117), (s45Deg2 43 116 80 122, 160), (s45Deg2 62 220 158 67, 247),
      (s45Deg2 63 126 23 236, 248)]
  have hbaby_chk : chkChain (s45Deg2 17 100 141 232) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 31 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 17 100 141 232) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 251 (s45Deg2 217 83 85 130) && sieve45DivEq (stepAdd
      (getBaby 30) (s45Deg2 17 100 141 232) 9) (s45Deg2 217 83 85 130)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 217 83 85 130) ∧ toJ (s45Deg2 217 83 85 130) = (31 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 30) (s45Deg2 17 100 141 232) 9 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 251 _ hstepB_chk.1
    rcases hgetBaby 30 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 30) (s45Deg2 17 100 141 232) 9 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 217 83 85 130, 0), (s45Deg2 81 137 236 129,
      0), (s45Deg2 11 76 157 235, 104), (s45Deg2 125 145 177 30, 183), (s45Deg2 81 68 220 175,
      247), (s45Deg2 39 222 193 241, 37), (s45Deg2 65 248 43 98, 104), (s45Deg2 195 234 77 152,
      165), (s45Deg2 44 103 104 144, 1), (s45Deg2 5 64 245 186, 196), (s45Deg2 170 202 213 200,
      170), (s45Deg2 110 31 122 232, 92), (s45Deg2 194 3 121 125, 121), (s45Deg2 204 136 50 63,
      214), (s45Deg2 246 22 4 147, 66), (s45Deg2 32 142 168 81, 239), (s45Deg2 80 6 123 132, 195),
      (s45Deg2 157 223 83 56, 110), (s45Deg2 171 216 38 185, 16), (s45Deg2 119 43 99 141, 63),
      (s45Deg2 216 108 140 49, 170), (s45Deg2 154 0 207 5, 204), (s45Deg2 37 63 179 35, 40),
      (s45Deg2 28 13 202 37, 42), (s45Deg2 15 13 44 156, 10), (s45Deg2 37 205 101 188, 120),
      (s45Deg2 175 20 148 17, 115), (s45Deg2 169 120 243 168, 72), (s45Deg2 17 100 110 19, 118)]
  have hgiant_chk : chkChain (s45Deg2 217 83 85 130) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 30 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((31 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((31 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 217 83 85 130) ((31 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 189 0, 0)]
  have hext_chk0 : chkChain (s45Deg1 189 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg1 189 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 2031923267 (BinaryTree.node 799520172 (BinaryTree.node 321310820
      (BinaryTree.node 144602544 (BinaryTree.node 75465 (BinaryTree.node 190 (BinaryTree.node 150
      (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4582
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 134627757 (BinaryTree.node 56460329
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 134636098 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 251657684 (BinaryTree.node 181151767 (BinaryTree.node
      152659115 (BinaryTree.node 149852159 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 210552230 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 298700655
      (BinaryTree.node 251836998 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 302506748
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 727460876 (BinaryTree.node 579857782
      (BinaryTree.node 526171415 (BinaryTree.node 507698489 (BinaryTree.node 422417292
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 528128273
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 652574588 (BinaryTree.node 646802087
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 700125137 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 773395393 (BinaryTree.node 745934647 (BinaryTree.node
      730712036 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 749607978 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 778800202 (BinaryTree.node 777938588 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 798360052 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 1364227680 (BinaryTree.node 1106838575 (BinaryTree.node 898686437
      (BinaryTree.node 882633818 (BinaryTree.node 832873982 (BinaryTree.node 827272602
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 885826664
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 983130258 (BinaryTree.node 911913212
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1007067686 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1265792720 (BinaryTree.node 1150371565 (BinaryTree.node
      1137952715 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1225430869 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1298066985 (BinaryTree.node 1282320035 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1317576731 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 1696865032 (BinaryTree.node 1563723442 (BinaryTree.node 1441987529
      (BinaryTree.node 1417180185 (BinaryTree.node 1404879722 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1560218622 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1620681006 (BinaryTree.node 1619219746 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1653979070 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1816769829
      (BinaryTree.node 1752698855 (BinaryTree.node 1716884665 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1801074186 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1877464053
      (BinaryTree.node 1866489680 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1957057568
      (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node 3152192796 (BinaryTree.node
      2612142335 (BinaryTree.node 2268269417 (BinaryTree.node 2127210655 (BinaryTree.node 2107669707
      (BinaryTree.node 2084973073 (BinaryTree.node 2032745538 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2118619682 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 2221625072 (BinaryTree.node 2183994264 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 2232388469 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2458399161
      (BinaryTree.node 2421419056 (BinaryTree.node 2364470812 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 2424970348 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2567956451
      (BinaryTree.node 2543119007 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2584704680
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2954933047 (BinaryTree.node 2768452177
      (BinaryTree.node 2687113033 (BinaryTree.node 2620845626 (BinaryTree.node 2615897638
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2759757223
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2847169845 (BinaryTree.node 2834766301
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2908250028 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 3072016771 (BinaryTree.node 3031075464 (BinaryTree.node
      2978116972 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3048470816 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3114913832 (BinaryTree.node 3102537054 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 3117334799 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 3455807931 (BinaryTree.node 3285056167 (BinaryTree.node 3211786097
      (BinaryTree.node 3196776024 (BinaryTree.node 3186727962 (BinaryTree.node 3185620046
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3207131146
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3237454679 (BinaryTree.node 3235501436
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3254406094 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 3332511126 (BinaryTree.node 3305603602 (BinaryTree.node
      3293719908 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3308018258 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3424262587 (BinaryTree.node 3365796977 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 3455805330 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 3771563324 (BinaryTree.node 3682636400 (BinaryTree.node 3477439627
      (BinaryTree.node 3458993967 (BinaryTree.node 3457044763 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3499607015 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 3689461750 (BinaryTree.node 3686390427 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 3733470950 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3840493208
      (BinaryTree.node 3832421523 (BinaryTree.node 3774518800 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 3835284657 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3850552739
      (BinaryTree.node 3850435078 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3928627791
      (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (2031923267, 0, 265, 0,
      3) (BinaryTree.node (799520172, 0, 728, 0, 106) (BinaryTree.node (321310820, 1, 849, 0,
      182) (BinaryTree.node (144602544, 1, 199, 0, 122) (BinaryTree.node (75465, 0, 450, 0,
      170) (BinaryTree.node (190, 1, 0, 0, 0) (BinaryTree.node (150, 1, 450, 0,
      170) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4582, 1, 828, 0,
      121) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (134627757, 0, 710, 0,
      83) (BinaryTree.node (56460329, 0, 804, 0,
      236) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (134636098, 1, 308, 0,
      234) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (251657684, 0, 870, 0,
      51) (BinaryTree.node (181151767, 1, 754, 0, 135) (BinaryTree.node (152659115, 1, 371, 0,
      111) (BinaryTree.node (149852159, 0, 5, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (210552230, 1, 351,
      0, 104) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (298700655, 0, 892, 0,
      188) (BinaryTree.node (251836998, 0, 314, 0,
      98) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (302506748, 0, 689, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (727460876, 0, 144, 0,
      58) (BinaryTree.node (579857782, 1, 652, 0, 115) (BinaryTree.node (526171415, 0, 865, 0,
      123) (BinaryTree.node (507698489, 0, 379, 0, 20) (BinaryTree.node (422417292, 0, 719, 0,
      151) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (528128273, 0, 12,
      0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (652574588, 1, 558, 0,
      0) (BinaryTree.node (646802087, 0, 168, 0,
      97) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (700125137, 0, 670, 0,
      98) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (773395393, 1, 458, 0,
      19) (BinaryTree.node (745934647, 1, 259, 0, 9) (BinaryTree.node (730712036, 0, 811, 0,
      236) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (749607978, 0, 862, 0,
      222) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (778800202, 0, 553, 0,
      101) (BinaryTree.node (777938588, 1, 125, 0,
      73) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (798360052, 1, 819, 0,
      8) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (1364227680, 1, 628, 0,
      15) (BinaryTree.node (1106838575, 1, 20, 0, 0) (BinaryTree.node (898686437, 0, 741, 0,
      82) (BinaryTree.node (882633818, 1, 862, 0, 222) (BinaryTree.node (832873982, 1, 24, 0,
      0) (BinaryTree.node (827272602, 0, 359, 0,
      173) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (885826664, 1,
      282, 0, 9) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (983130258, 1, 758, 0,
      155) (BinaryTree.node (911913212, 0, 254, 0,
      238) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1007067686, 0, 448, 0,
      140) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1265792720, 0, 240, 0,
      107) (BinaryTree.node (1150371565, 0, 99, 0, 167) (BinaryTree.node (1137952715, 0, 831, 0,
      70) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1225430869, 1, 477, 0,
      82) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1298066985, 1, 780, 0,
      36) (BinaryTree.node (1282320035, 1, 436, 0,
      146) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1317576731, 0, 581, 0,
      149) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1696865032, 0, 386, 0,
      57) (BinaryTree.node (1563723442, 1, 679, 0, 231) (BinaryTree.node (1441987529, 0, 322, 0,
      222) (BinaryTree.node (1417180185, 0, 535, 0, 65) (BinaryTree.node (1404879722, 0, 41, 0,
      18) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1560218622, 1,
      717, 0, 206) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1620681006, 1, 119, 0,
      122) (BinaryTree.node (1619219746, 0, 840, 0,
      80) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1653979070, 1, 78, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1816769829, 1, 222, 0,
      37) (BinaryTree.node (1752698855, 1, 710, 0, 83) (BinaryTree.node (1716884665, 0, 18, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1801074186, 1, 181, 0,
      23) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1877464053, 0, 354, 0,
      201) (BinaryTree.node (1866489680, 1, 39, 0,
      30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1957057568, 0, 66, 0,
      42) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (3152192796, 1, 876, 0,
      70) (BinaryTree.node (2612142335, 1, 545, 0, 165) (BinaryTree.node (2268269417, 0, 882, 0,
      12) (BinaryTree.node (2127210655, 0, 59, 0, 164) (BinaryTree.node (2107669707, 0, 546, 0,
      155) (BinaryTree.node (2084973073, 1, 66, 0, 42) (BinaryTree.node (2032745538, 0, 751, 0,
      171) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2118619682, 1,
      861, 0, 7) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2221625072, 1, 336, 0,
      206) (BinaryTree.node (2183994264, 1, 719, 0,
      151) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2232388469, 1, 190, 0,
      10) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2458399161, 0, 328, 0,
      57) (BinaryTree.node (2421419056, 1, 221, 0, 45) (BinaryTree.node (2364470812, 1, 781, 0,
      197) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2424970348, 1, 183, 0,
      187) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2567956451, 0, 365, 0,
      222) (BinaryTree.node (2543119007, 0, 578, 0,
      29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2584704680, 1, 864, 0,
      169) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (2954933047, 0, 597, 0,
      216) (BinaryTree.node (2768452177, 0, 204, 0, 15) (BinaryTree.node (2687113033, 1, 120, 0,
      246) (BinaryTree.node (2620845626, 1, 272, 0, 126) (BinaryTree.node (2615897638, 0, 836, 0,
      205) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2759757223, 1,
      423, 0, 85) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2847169845, 0, 69, 0,
      184) (BinaryTree.node (2834766301, 0, 801, 0,
      164) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2908250028, 0, 891, 0,
      4) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3072016771, 1, 801, 0,
      164) (BinaryTree.node (3031075464, 0, 37, 0, 188) (BinaryTree.node (2978116972, 0, 452, 0,
      2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3048470816, 1, 797, 0,
      226) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3114913832, 0, 263, 0,
      108) (BinaryTree.node (3102537054, 1, 38, 0,
      215) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3117334799, 0, 494, 0,
      32) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (3455807931, 0, 598, 0,
      83) (BinaryTree.node (3285056167, 0, 230, 0, 49) (BinaryTree.node (3211786097, 1, 442, 0,
      93) (BinaryTree.node (3196776024, 1, 830, 0, 40) (BinaryTree.node (3186727962, 1, 81, 0,
      90) (BinaryTree.node (3185620046, 0, 172, 0,
      240) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3207131146, 1,
      775, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3237454679, 1, 546, 0,
      155) (BinaryTree.node (3235501436, 0, 38, 0,
      215) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3254406094, 0, 89, 0,
      76) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3332511126, 1, 342, 0,
      213) (BinaryTree.node (3305603602, 1, 803, 0, 242) (BinaryTree.node (3293719908, 0, 603, 0,
      58) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3308018258, 0, 769, 0,
      30) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3424262587, 0, 542, 0,
      8) (BinaryTree.node (3365796977, 0, 416, 0,
      88) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3455805330, 1, 212, 0,
      41) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3771563324, 1, 493, 0,
      164) (BinaryTree.node (3682636400, 0, 211, 0, 207) (BinaryTree.node (3477439627, 0, 521, 0,
      186) (BinaryTree.node (3458993967, 0, 35, 0, 18) (BinaryTree.node (3457044763, 0, 888, 0,
      140) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3499607015, 0, 2,
      0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3689461750, 1, 270, 0,
      130) (BinaryTree.node (3686390427, 0, 8, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3733470950, 0, 30, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3840493208, 1, 701, 0,
      1) (BinaryTree.node (3832421523, 1, 529, 0, 148) (BinaryTree.node (3774518800, 1, 549, 0,
      25) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3835284657, 0, 895, 0,
      214) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3850552739, 0, 190, 0,
      10) (BinaryTree.node (3850435078, 1, 592, 0,
      40) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3928627791, 0, 96, 0,
      239) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 31)) (getBaby (c1 % 31)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 900 && Nat.testBit
            0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (c0 * 900 + c1) &&
            sieve45DivCanonical 251 d1 && sieve45DivCanonical 251 dc && Nat.beq (sieve45DivPack 251
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 <
        900 ∧ Nat.testBit
        0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (c0 * 900 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 251 dc = pk := by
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
          have hc1_lt : c1 < 900 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 31) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 31) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 251 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 251 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((31 * (c1 / 31) : ℕ) : ℤ) + ((c1 % 31 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 31
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 251 37 201 true bst 0 ([(true,
      0x1e001500140000000b001900180000007a00000019000500050005), (true,
      0x11005b00580000001400780030000000470000005f00000000002500000028), (true,
      0x4400000000004800250032000700000043), (true,
      0x120000002f00720000005a000d001300000033005300320023006100450000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x1e001500140000000b001900180000007a00000019000500050005), (true,
      0x11005b00580000001400780030000000470000005f00000000002500000028), (true,
      0x4400000000004800250032000700000043), (true,
      0x120000002f00720000005a000d001300000033005300320023006100450000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 251 37 201 true bst 64 ([(true,
      0x260000000000000070004c000000000000003300080000), (true,
      0x50000000390000000000000008002000030038003a000f000000720000), (true,
      0xa002e0034007d000000250000002100000000002e00040000), (true,
      0x2600000000005300000055003a0000001000000000001c005100000000007b)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true, 0x260000000000000070004c000000000000003300080000),
      (true, 0x50000000390000000000000008002000030038003a000f000000720000), (true,
      0xa002e0034007d000000250000002100000000002e00040000), (true,
      0x2600000000005300000055003a0000001000000000001c005100000000007b)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 251 37 201 true bst 128 ([(true,
      0x2f0000005f0000006900000031002700000000001900300035000000000000), (true,
      0x8002e0000000000000000000000000076000000000000001c000000000000), (true,
      0x7d00000000003c0044001200000000000000240000003900000066006c), (true,
      0x44000a00000000000000390000005500000048000000000046001c005f0053)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x2f0000005f0000006900000031002700000000001900300035000000000000), (true,
      0x8002e0000000000000000000000000076000000000000001c000000000000), (true,
      0x7d00000000003c0044001200000000000000240000003900000066006c), (true,
      0x44000a00000000000000390000005500000048000000000046001c005f0053)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 251 37 201 true bst 192 ([(true,
      0x4800000049002c0040004e002600000034000000000016000c), (true,
      0x6e0063003e001d0001004e000000000074005d0072000000000000), (true,
      0x6b0000002d003d004700000000007a00000000000000000010001f0022), (false, 34), (false, 113),
      (false, 96), (false, 0), (false, 27), (false, 0), (false, 0), (false, 21), (false, 0),
      (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true, 0x4800000049002c0040004e002600000034000000000016000c),
      (true, 0x6e0063003e001d0001004e000000000074005d0072000000000000), (true,
      0x6b0000002d003d004700000000007a00000000000000000010001f0022), (false, 34), (false, 113),
      (false, 96), (false, 0), (false, 27), (false, 0), (false, 0), (false, 21), (false, 0),
      (false, 5), (false, 5)]) = 59 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (37 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 251 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 251 37 201 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x1e001500140000000b001900180000007a00000019000500050005), (true,
                    0x11005b00580000001400780030000000470000005f00000000002500000028), (true,
                    0x4400000000004800250032000700000043), (true,
                    0x120000002f00720000005a000d001300000033005300320023006100450000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 251 37 201 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true, 0x260000000000000070004c000000000000003300080000),
                    (true, 0x50000000390000000000000008002000030038003a000f000000720000), (true,
                    0xa002e0034007d000000250000002100000000002e00040000), (true,
                    0x2600000000005300000055003a0000001000000000001c005100000000007b)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 251 37 201 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x2f0000005f0000006900000031002700000000001900300035000000000000), (true,
                    0x8002e0000000000000000000000000076000000000000001c000000000000), (true,
                    0x7d00000000003c0044001200000000000000240000003900000066006c), (true,
                    0x44000a00000000000000390000005500000048000000000046001c005f0053)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 251 37 201 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x4800000049002c0040004e002600000034000000000016000c), (true,
                    0x6e0063003e001d0001004e000000000074005d0072000000000000), (true,
                    0x6b0000002d003d004700000000007a00000000000000000010001f0022), (false, 34),
                    (false, 113), (false, 96), (false, 0), (false, 27), (false, 0), (false, 0),
                    (false, 21), (false, 0), (false, 5), (false, 5)]) hyt_3 x y W hy hs
                      (by omega) (by rw [hytlen_3]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 251 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 251 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 1) % (2 : ℤ)) * (900 : ℤ) + (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 +
      (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ))).toNat) = c0 * 900 + c1 := by
    have hnn0 := Int.emod_nonneg (m 1) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
        (18 : ℤ) * m 3) (by omega : (900 : ℤ) ≠ 0)
    have h0 : (m 1) % (2 : ℤ) = (c0 : ℤ) := by rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ) =
        (c1 : ℤ) := by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 900 + c1 : ℕ) : ℤ).toNat = c0 * 900 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
