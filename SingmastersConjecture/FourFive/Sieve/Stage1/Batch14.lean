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
# Mordell–Weil Sieve Stage 1 Batch14 (Pillar 6)

Proves `sieve45_stage1_batch_14` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch14`). -/
theorem sieve45_stage1_batch_14 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 ((((m 1 + m 2) % (2 : ℤ)) * (252 : ℤ) + (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ))).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 383 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 383) ≠ 0 := by decide
  have h2 : (2 : ZMod 383) ≠ 0 := by decide
  have : Fact (Nat.Prime 383) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 383) ≠ 0) := ⟨h5⟩
  rcases hgp 383 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 383 := x.val_lt
  rcases hArith 383 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 383 h2 0
  set P1 := sieve45BasisModP 383 h2 1
  set P2 := sieve45BasisModP 383 h2 2
  set P3 := sieve45BasisModP 383 h2 3
  have hkr_0 : sieve45LinComb 383 (287) (0) (0) (15211) = s45Zero := by decide +kernel
  have hk0 : (287 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (15211 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 383 h2 valid toJ hM (287) (0) (0) (15211)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 383 (0) (287) (287) (40180) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (287 : ℤ) • P1 + (287 : ℤ) • P2 + (40180 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 383 h2 valid toJ hM (0) (287) (287) (40180)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 383 (0) (0) (574) (63714) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (574 : ℤ) • P2 + (63714 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 383 h2 valid toJ hM (0) (0) (574) (63714)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 383 (0) (0) (0) (72324) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (72324 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 383 h2 valid toJ hM (0) (0) (0) (72324)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 383 (0) (0) (287) (31857) = s45Deg1 230 0 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 383 h2 valid toJ hM (0) (0) (287) (31857)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg1 230 0) := hdg_0.1
  set g0 : J45 (ZMod 383) := toJ (s45Deg1 230 0)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (287 : ℤ) • P2 + (31857 : ℤ) • P3 := hdg_0.2
  have hord0 : (2 : ℤ) • g0 = 0 := by
    have hlin : (2 : ℤ) • g0 = (0 : ℤ) • ((287 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (15211 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (287 : ℤ) • P1 + (287 : ℤ) • P2 +
        (40180 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (574 : ℤ) • P2 +
        (63714 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (72324 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  have hdge_1 : sieve45LinComb 383 (0) (0) (0) (287) = s45Deg2 326 181 234 328 := by decide +kernel
  have hdg_1 := hComb.2.2.2.2.1 383 h2 valid toJ hM (0) (0) (0) (287)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_1]; decide)
  rw [hdge_1] at hdg_1
  have hvg1 : valid (s45Deg2 326 181 234 328) := hdg_1.1
  set g1 : J45 (ZMod 383) := toJ (s45Deg2 326 181 234 328)
  have hg1_eq : g1 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (287 : ℤ) • P3 := hdg_1.2
  have hord1 : (252 : ℤ) • g1 = 0 := by
    have hlin : (252 : ℤ) • g1 = (0 : ℤ) • ((287 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (15211 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (287 : ℤ) • P1 + (287 : ℤ) • P2 +
        (40180 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (574 : ℤ) • P2 +
        (63714 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (72324 : ℤ) • P3) := by rw [hg1_eq]; module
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
  set a1 : ℕ := (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ)).toNat
  have ha1_lt : a1 < 252 := by
    have hnn : 0 ≤ ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ) <
        (252 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha1_smul : ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) • g1 =
      (a1 : ℤ) • g1 := by
    have hnn : 0 ≤ ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a1 : ℤ) = ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 +
        m 3) % (252 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 +
        m 3) (252 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
  have hphi_m : (287 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 + (a1 : ℤ) • g1 := by
    have h1 : (287 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        ((m 1 + m 2) • g0 + ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) • g1) +
        ((m 0) • ((287 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (15211 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (287 : ℤ) • P1 + (287 : ℤ) • P2 + (40180 : ℤ) • P3) +
        (-m 1) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (574 : ℤ) • P2 + (63714 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (72324 : ℤ) • P3)) := by
      rw [hg0_eq, hg1_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul, ha1_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_0_1_chk : (sieve45DivCanonical 383 (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) &&
      !(sieve45DivEq (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2_0_1 : (126 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_0_1_chk
    have hne := hComb.2.1 383 (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) hnz_q2_0_1_chk.1
    rcases hComb.2.2.1 383 h2 valid toJ hM 126
        (by decide) (s45Deg2 326 181 234 328) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_0_1_chk; cases hnz_q2_0_1_chk.2
  have hnz_q2_1_0_chk : (sieve45DivCanonical 383 (s45Deg1 230 0) && !(sieve45DivEq (s45Deg1 230 0)
      s45Zero)) = true := by decide +kernel
  have hnz_q2_1_0 : (1 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_1_0_chk
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero hvg0 hM.1
      (by rw [hM.2.1]; exact (one_zsmul g0).symm.trans h0)
    have h1 : sieve45DivEq (s45Deg1 230 0) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_0_chk; cases hnz_q2_1_0_chk.2
  have hv_q2_1_1_p0 : valid (s45Deg1 230 0) := hvg0
  have hj_q2_1_1_p0 : toJ (s45Deg1 230 0) = (1 : ℤ) • g0 := by rw [one_zsmul]
  have hc_q2_1_1_p1 : sieve45DivCanonical 383 (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) =
      true := by decide +kernel
  have h_q2_1_1_p1 := hComb.2.2.1 383 h2 valid toJ hM 126
      (by decide) (s45Deg2 326 181 234 328) hvg1 (hComb.2.1 383 _ hc_q2_1_1_p1)
  have hv_q2_1_1_p1 : valid (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) := h_q2_1_1_p1.1
  have hj_q2_1_1_p1 : toJ (sieve45Nsmul 383 126 (s45Deg2 326 181 234 328)) = (126 : ℤ) • g1 := by
    rw [h_q2_1_1_p1.2]; exact (natCast_zsmul g1 126).symm
  have hc_q2_1_1_c1 : sieve45DivCanonical 383 (sieve45Add 383 (s45Deg1 230 0) (sieve45Nsmul 383 126
      (s45Deg2 326 181 234 328))) = true := by decide +kernel
  have h_q2_1_1_c1 :=
      hM.2.2.2.2.2.2.2.2.1 _ _ hv_q2_1_1_p0 hv_q2_1_1_p1 (hComb.2.1 383 _ hc_q2_1_1_c1)
  have hj_q2_1_1_c1 : toJ (sieve45Add 383 (s45Deg1 230 0) (sieve45Nsmul 383 126 (s45Deg2 326 181 234
      328))) = (1 : ℤ) • g0 + (126 : ℤ) • g1 := by rw [h_q2_1_1_c1.2, hj_q2_1_1_p0, hj_q2_1_1_p1]
  have hnz_q2_1_1_eq : sieve45DivEq (sieve45Add 383 (s45Deg1 230 0) (sieve45Nsmul 383 126 (s45Deg2
      326 181 234 328))) s45Zero = false := by decide +kernel
  have hnz_q2_1_1 : (1 : ℤ) • g0 + (126 : ℤ) • g1 ≠ 0 := by
    intro h0; have heq := hM.2.2.2.2.2.1 _ s45Zero h_q2_1_1_c1.1 hM.1
      (by rw [hj_q2_1_1_c1, hM.2.1]; exact h0)
    have h1 : sieve45DivEq (sieve45Add 383 (s45Deg1 230 0) (sieve45Nsmul 383 126 (s45Deg2 326 181
        234 328))) s45Zero = true := by rw [heq]; rfl
    rw [h1] at hnz_q2_1_1_eq; cases hnz_q2_1_1_eq
  have hnz_q3_chk : (sieve45DivCanonical 383 (sieve45Nsmul 383 84 (s45Deg2 326 181 234 328)) &&
      !(sieve45DivEq (sieve45Nsmul 383 84 (s45Deg2 326 181 234 328)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (84 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 383 (sieve45Nsmul 383 84 (s45Deg2 326 181 234 328)) hnz_q3_chk.1
    rcases hComb.2.2.1 383 h2 valid toJ hM 84
        (by decide) (s45Deg2 326 181 234 328) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 383 84 (s45Deg2 326 181 234 328)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 383 84 (s45Deg2 326 181 234 328)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 383 (sieve45Nsmul 383 36 (s45Deg2 326 181 234 328)) &&
      !(sieve45DivEq (sieve45Nsmul 383 36 (s45Deg2 326 181 234 328)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (36 : ℤ) • g1 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 383 (sieve45Nsmul 383 36 (s45Deg2 326 181 234 328)) hnz_q7_chk.1
    rcases hComb.2.2.1 383 h2 valid toJ hM 36
        (by decide) (s45Deg2 326 181 234 328) hvg1 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 383 36 (s45Deg2 326 181 234 328)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 383 36 (s45Deg2 326 181 234 328)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 252 → q = 2 ∨ q = 3 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 252 := Nat.le_of_dvd (by omega) hqd
    have hprod : 252 = 2 * 2 * 3 * 3 * 7 := by decide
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
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 d1 : ℕ, d0 < 2 → d1 < 252 → (d0 : ℤ) • g0 + (d1 : ℤ) • g1 = 0 →
      d0 = 0 ∧ d1 = 0 := by
    intro d0 d1 hd0 hd1 h0; by_contra hne
    set o0 := 2 / Nat.gcd d0 2
    have ho0_mul : o0 * Nat.gcd d0 2 = 2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d0 2)
    have ho0_dvd_s : o0 ∣ 252 := dvd_trans ⟨Nat.gcd d0 2, ho0_mul.symm⟩ (by decide : 2 ∣ 252)
    set o1 := 252 / Nat.gcd d1 252
    have ho1_mul : o1 * Nat.gcd d1 252 = 252 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 252)
    have ho1_dvd_s : o1 ∣ 252 := dvd_trans ⟨Nat.gcd d1 252, ho1_mul.symm⟩ (by decide : 252 ∣ 252)
    set L := Nat.lcm o0 o1
    have hL_dvd : L ∣ 252 := Nat.lcm_dvd ho0_dvd_s ho1_dvd_s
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
        have hgeq : Nat.gcd d1 252 = 252 := by rw [ho1, one_mul] at ho1_mul; exact ho1_mul
        exact Nat.eq_zero_of_dvd_of_lt (hgeq ▸ Nat.gcd_dvd_left d1 252) hd1
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hL_ne1
    have hqs : q ∣ 252 := dvd_trans hqd hL_dvd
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
    set r1 := (t * d1) % 252
    have hr1_lt : r1 < 252 := Nat.mod_lt _ (by omega)
    have hsdvd1 : 252 ∣ q * (t * d1) := by
      rcases ho1_dvd_L with ⟨u, hu⟩
      rcases Nat.gcd_dvd_left d1 252 with ⟨k, hk⟩
      exact ⟨u * k, by
          calc q * (t * d1) = L * (Nat.gcd d1 252 * k) := by (conv_lhs => rw [← mul_assoc, hqt, hk])
        _ = (o1 * Nat.gcd d1 252) * (u * k) := by rw [hu]; ring
        _ = 252 * (u * k) := by rw [ho1_mul]⟩
    have hqr1 : 252 ∣ q * r1 := by
      have hdiv := Nat.div_add_mod (t * d1) 252
      have h1 : q * (t * d1) = 252 * (q * ((t * d1) / 252)) + q * r1 := by
        calc q * (t * d1) = q * (252 * ((t * d1) / 252) + r1) := by conv_lhs => rw [← hdiv]
          _ = 252 * (q * ((t * d1) / 252)) + q * r1 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d1) / 252), rfl⟩).mp (h1 ▸ hsdvd1)
    have hr1_smul : (t : ℤ) • ((d1 : ℤ) • g1) = (r1 : ℤ) • g1 := by
      have hdiv := Nat.div_add_mod (t * d1) 252
      have h1 : (t : ℤ) • ((d1 : ℤ) • g1) = ((t * d1 : ℕ) : ℤ) • g1 := by push_cast; rw [mul_zsmul]
      have hcast : ((t * d1 : ℕ) : ℤ) = ((252 * ((t * d1) / 252) : ℕ) : ℤ) + (r1 : ℤ) := by
        exact_mod_cast hdiv.symm
      rw [h1, hcast, add_zsmul]; push_cast; rw [mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero,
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
        have hpos : 0 < Nat.gcd d1 252 := Nat.gcd_pos_of_pos_right d1 (by omega)
        have hcop : Nat.Coprime (d1 / Nat.gcd d1 252) o1 := by
          simpa [o1] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o1 ∣ t * (d1 / Nat.gcd d1 252) := ⟨k, Nat.eq_of_mul_eq_mul_left hpos (by
          calc Nat.gcd d1 252 * (t * (d1 / Nat.gcd d1 252)) = t * (Nat.gcd d1 252 *
              (d1 / Nat.gcd d1 252)) := by ring
            _ = t * d1 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 252)]
            _ = 252 * k := hk
            _ = (o1 * Nat.gcd d1 252) * k := by rw [ho1_mul]
            _ = Nat.gcd d1 252 * (o1 * k) := by ring)⟩
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hLt : L ∣ t := Nat.lcm_dvd ho0_t ho1_t
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hLt
      have := hqp.two_le; nlinarith
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_0 : 1 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 1 = 2 by decide]; exact hqr0)
      rcases hdvd_0 with ⟨c0, hc0⟩
      have hc0_lt : c0 < 2 := by omega
      have hdvd_1 : 126 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 126 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 2 := by omega
      have hc0_cases : c0 = 0 ∨ c0 = 1 := by omega
      have hc1_cases : c1 = 0 ∨ c1 = 1 := by omega
      rcases hc0_cases with rfl | rfl
      · rcases hc1_cases with rfl | rfl
        · exact hr_not_all0 ⟨(by omega : r0 = 0), (by omega : r1 = 0)⟩
        · have hrv_0 : r0 = 0 := by omega
          have hrv_1 : r1 = 126 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, zero_add, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_0_1 hr_sum0
      · rcases hc1_cases with rfl | rfl
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 0 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_zero, zero_zsmul, add_zero, Nat.cast_one] at hr_sum0
          exact hnz_q2_1_0 hr_sum0
        · have hrv_0 : r0 = 1 := by omega
          have hrv_1 : r1 = 126 := by omega
          simp only [hrv_0, hrv_1, Nat.cast_one, Nat.cast_ofNat] at hr_sum0
          exact hnz_q2_1_1 hr_sum0
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 3 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 84 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 84 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 3 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (84 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 3 * ((k * c1) / 3) + 1 := by linarith [Nat.div_add_mod (k * c1) 3]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 3 : ℕ) : ℤ) • ((252 : ℤ) • g1) +
            (84 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (84 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 84)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (84 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 3 : ℕ) : ℤ) * (252 : ℤ) + (84 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (84 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c1) / 3 : ℕ) : ℤ) + 1) * (84 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (84 : ℤ)) + (84 : ℤ) := by ring
              _ = (((k * c1) / 3 : ℕ) : ℤ) * (252 : ℤ) + (84 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hr0_z : r0 = 0 := by
        have hcop : Nat.Coprime 2 7 := by decide
        exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hqr0) hr0_lt
      have hdvd_1 : 36 ∣ r1 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 36 = 252 by decide]; exact hqr1)
      rcases hdvd_1 with ⟨c1, hc1⟩
      have hc1_lt : c1 < 7 := by omega
      have hc_pos : 0 < c1 := by
        by_contra h0c; apply hr_not_all0; exact ⟨hr0_z, by omega⟩
      have hr_last0 : (r1 : ℤ) • g1 = 0 := by
        simp only [hr0_z, Nat.cast_zero, zero_zsmul, zero_add] at hr_sum0; exact hr_sum0
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c1 hc1_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g1 = 0 := by
        have hkm : k * c1 = 7 * ((k * c1) / 7) + 1 := by linarith [Nat.div_add_mod (k * c1) 7]
        have h2 : (k : ℤ) • ((r1 : ℤ) • g1) = (((k * c1) / 7 : ℕ) : ℤ) • ((252 : ℤ) • g1) +
            (36 : ℤ) • g1 := by
          have hrc : (r1 : ℤ) = (c1 : ℤ) * (36 : ℤ) := by
            exact_mod_cast (by linarith : r1 = c1 * 36)
          have hkmz : (k : ℤ) * (c1 : ℤ) = (7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (36 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r1 : ℤ) = (((k * c1) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r1 : ℤ) = ((k : ℤ) * (c1 : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c1) / 7 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c1) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c1) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr_last0, smul_zero, hord1, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 u1 v0 v1 : ℕ, u0 < 2 → u1 < 252 → v0 < 2 → v1 < 252 →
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
    set d1 := (((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ)).toNat
    have hd1_lt : d1 < 252 := by
      have := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos ((u1 : ℤ) - (v1 : ℤ)) (by omega : (0 : ℤ) < 252); omega
    have hd1_smul : ((u1 : ℤ) - (v1 : ℤ)) • g1 = (d1 : ℤ) • g1 := by
      have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have hca : (d1 : ℤ) = ((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u1 : ℤ) - (v1 : ℤ)) (252 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord1, smul_zero, zero_add, hca]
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
    · have hnn := Int.emod_nonneg ((u1 : ℤ) - (v1 : ℤ)) (by omega : (252 : ℤ) ≠ 0)
      have hmod0 : ((u1 : ℤ) - (v1 : ℤ)) % (252 : ℤ) = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hmod0 with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 383 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 383 a2 b2 w
        match Nat.beq r.1 383 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 383 a2 b2 w).1 383 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 383 a2 b2 w).1 ≠ 383 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 383 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 383)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 383 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 326 181 234 328, 0), (s45Deg2 267 223 38 336,
      0), (s45Deg2 179 215 138 284, 213), (s45Deg2 86 99 171 364, 31), (s45Deg2 66 4 78 241, 114),
      (s45Deg2 41 127 126 335, 359), (s45Deg2 275 310 356 194, 332), (s45Deg2 356 132 73 307, 263),
      (s45Deg2 27 85 6 157, 213), (s45Deg2 48 250 325 95, 335), (s45Deg2 107 0 325 5, 280),
      (s45Deg2 181 208 183 197, 382), (s45Deg2 109 115 344 175, 346), (s45Deg2 86 133 376 194,
      153), (s45Deg2 293 146 373 55, 15)]
  have hbaby_chk : chkChain (s45Deg2 326 181 234 328) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 16 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g1 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g1 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 326 181 234 328) g1 hvg1 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 383 (s45Deg2 188 366 297 280) && sieve45DivEq (stepAdd
      (getBaby 15) (s45Deg2 326 181 234 328) 246) (s45Deg2 188 366 297 280)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 188 366 297 280) ∧ toJ (s45Deg2 188 366 297 280) =
      (16 : ℤ) • g1 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 15) (s45Deg2 326 181 234 328) 246 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 383 _ hstepB_chk.1
    rcases hgetBaby 15 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 15) (s45Deg2 326 181 234 328) 246 hvb hvg1 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 188 366 297 280, 0),
      (s45Deg2 218 238 204 69, 0), (s45Deg2 272 196 127 137, 231), (s45Deg2 354 206 152 327, 171),
      (s45Deg2 361 312 211 62, 164), (s45Deg2 99 60 258 175, 313), (s45Deg2 131 344 168 128, 224),
      (s45Deg2 159 61 146 86, 31), (s45Deg2 233 149 349 39, 330), (s45Deg2 323 29 372 160, 357),
      (s45Deg2 94 278 49 118, 329), (s45Deg2 365 170 335 358, 370), (s45Deg2 131 285 231 23, 309),
      (s45Deg2 315 168 200 289, 93), (s45Deg2 181 208 200 186, 160)]
  have hgiant_chk : chkChain (s45Deg2 188 366 297 280) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 16 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((16 * j : ℕ) : ℤ) • g1 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((16 : ℤ) • g1) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 188 366 297 280) ((16 : ℤ) • g1) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let extTail0 : List (Sieve45Div × Nat) := [(s45Deg1 230 0, 0)]
  have hext_chk0 : chkChain (s45Deg1 230 0) extTail0 s45Zero = true := by decide +kernel
  let getExt0 (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | k + 1 => (extTail0.getD k (s45Zero, 0)).1
  have hgetExt0 : ∀ i : ℕ, i < 2 → valid (getExt0 i) ∧ toJ (getExt0 i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getExt0, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg1 230 0) g0 hvg0 rfl extTail0 s45Zero 0 hext_chk0 hM.1 h0z k
          (by simp only [extTail0, List.length_cons, List.length_nil]; omega)
      simpa only [getExt0, Nat.zero_add] using this
  let bst : Sieve45NatBST :=
      BinaryTree.node 10245435823 (BinaryTree.node 4465604454 (BinaryTree.node 2408627614
      (BinaryTree.node 1086075129 (BinaryTree.node 609592098 (BinaryTree.node 204250110
      (BinaryTree.node 171352 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 549562886 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 813194488 (BinaryTree.node 799207081 (BinaryTree.node 795855211
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 877923713
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1636524682 (BinaryTree.node 1203853157
      (BinaryTree.node 1141506230 (BinaryTree.node 1098738614 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1411800412 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1823723238 (BinaryTree.node 1787202439 (BinaryTree.node 1720024307
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2013197073
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3514494920 (BinaryTree.node 2933006215
      (BinaryTree.node 2702461161 (BinaryTree.node 2619287127 (BinaryTree.node 2613793855
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2828340324
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3144260565 (BinaryTree.node 3112076785
      (BinaryTree.node 3089528083 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3386082545 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4315494604
      (BinaryTree.node 4041488134 (BinaryTree.node 4002946172 (BinaryTree.node 3584081566
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4087808680
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4326540910 (BinaryTree.node 4320032952
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 4347926771 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 7494699896 (BinaryTree.node 6046190317 (BinaryTree.node
      4853229088 (BinaryTree.node 4812379684 (BinaryTree.node 4783212241 (BinaryTree.node 4752510472
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4847708373
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5598459767 (BinaryTree.node 4990061213
      (BinaryTree.node 4902620248 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5662689679 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 6732042304
      (BinaryTree.node 6499884246 (BinaryTree.node 6382039258 (BinaryTree.node 6359423597
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6519421288
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 7268421282 (BinaryTree.node 6911050509
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7437313834 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 9070546612 (BinaryTree.node 8092832694 (BinaryTree.node
      7898434519 (BinaryTree.node 7692324302 (BinaryTree.node 7613589137 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7951483879 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 8669071436 (BinaryTree.node 8373302245 (BinaryTree.node
      8217562868 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8687218921
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 9617931036 (BinaryTree.node 9307167589
      (BinaryTree.node 9252128043 (BinaryTree.node 9221930418 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 9567194963 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 9869845756 (BinaryTree.node 9777644678 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 9882482085 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      16086270569 (BinaryTree.node 12752587487 (BinaryTree.node 11328880777 (BinaryTree.node
      10638778567 (BinaryTree.node 10497079922 (BinaryTree.node 10486137805 (BinaryTree.node
      10471643503 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 10517911052
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 11056259682 (BinaryTree.node 10935383725
      (BinaryTree.node 10776246759 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 11088149461 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 12267058231
      (BinaryTree.node 11704338390 (BinaryTree.node 11689661280 (BinaryTree.node 11653556929
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11956447074
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 12322035435 (BinaryTree.node 12318991144
      (BinaryTree.node 12288089705 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 12352273678 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      13960822167 (BinaryTree.node 13481306420 (BinaryTree.node 13356665294 (BinaryTree.node
      13037278773 (BinaryTree.node 12886924991 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 13426121253 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 13722078992
      (BinaryTree.node 13675927473 (BinaryTree.node 13622773997 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 13882013346 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 15074443052 (BinaryTree.node 14305972746 (BinaryTree.node 14079569106
      (BinaryTree.node 13980070407 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 14344338798 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 15192180598
      (BinaryTree.node 15077540189 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 15757649726
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 18560322935 (BinaryTree.node
      17730829414 (BinaryTree.node 16821788014 (BinaryTree.node 16720955944 (BinaryTree.node
      16584359773 (BinaryTree.node 16189133906 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 16761959002 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 17258745208
      (BinaryTree.node 17254188838 (BinaryTree.node 17226340837 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 17486381940 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 18429328727 (BinaryTree.node 18059882782 (BinaryTree.node 17991190606
      (BinaryTree.node 17990114878 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 18237385470 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 18462200501
      (BinaryTree.node 18430134499 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 18484832011
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 20047787843 (BinaryTree.node
      19561015387 (BinaryTree.node 18954867545 (BinaryTree.node 18871696253 (BinaryTree.node
      18828934475 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 19165792218
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 19854305243 (BinaryTree.node 19787116251
      (BinaryTree.node 19750585928 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 19937737700 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 20775021723
      (BinaryTree.node 20475475380 (BinaryTree.node 20370531275 (BinaryTree.node 20162468526
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 20696487747
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 20964744494 (BinaryTree.node 20778417547
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 21025643571 (BinaryTree.nil)
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat × Nat × Nat) := BinaryTree.node (10245435823, 1, 125, 0,
      331) (BinaryTree.node (4465604454, 1, 36, 0, 178) (BinaryTree.node (2408627614, 1, 52, 0,
      120) (BinaryTree.node (1086075129, 0, 72, 0, 101) (BinaryTree.node (609592098, 1, 7, 0,
      0) (BinaryTree.node (204250110, 0, 77, 0, 199) (BinaryTree.node (171352, 1, 126, 0,
      256) (BinaryTree.node (0, 0, 0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (549562886, 1, 220,
      0, 224) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (813194488, 1, 14, 0,
      0) (BinaryTree.node (799207081, 1, 109, 0, 111) (BinaryTree.node (795855211, 0, 181, 0,
      229) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (877923713, 0, 97,
      0, 78) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1636524682, 1, 31, 0,
      134) (BinaryTree.node (1203853157, 0, 221, 0, 280) (BinaryTree.node (1141506230, 1, 25, 0,
      343) (BinaryTree.node (1098738614, 0, 248, 0,
      274) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1411800412, 0,
      60, 0, 241) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1823723238, 0, 199, 0,
      307) (BinaryTree.node (1787202439, 1, 135, 0, 93) (BinaryTree.node (1720024307, 0, 99, 0,
      217) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2013197073, 1,
      184, 0, 134) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3514494920, 0, 80, 0,
      0) (BinaryTree.node (2933006215, 0, 17, 0, 138) (BinaryTree.node (2702461161, 1, 214, 0,
      295) (BinaryTree.node (2619287127, 1, 164, 0, 217) (BinaryTree.node (2613793855, 0, 25, 0,
      343) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2828340324, 1,
      13, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3144260565, 1, 191, 0,
      361) (BinaryTree.node (3112076785, 0, 251, 0, 237) (BinaryTree.node (3089528083, 1, 111, 0,
      115) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3386082545, 1,
      18, 0, 108) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (4315494604, 0, 244, 0,
      217) (BinaryTree.node (4041488134, 1, 153, 0, 44) (BinaryTree.node (4002946172, 0, 195, 0,
      227) (BinaryTree.node (3584081566, 0, 37, 0,
      44) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4087808680, 1,
      223, 0, 142) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4326540910, 1, 175, 0,
      30) (BinaryTree.node (4320032952, 0, 129, 0,
      336) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4347926771, 1, 81, 0,
      57) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (7494699896, 0, 51, 0,
      12) (BinaryTree.node (6046190317, 0, 55, 0, 30) (BinaryTree.node (4853229088, 0, 128, 0,
      0) (BinaryTree.node (4812379684, 0, 66, 0, 337) (BinaryTree.node (4783212241, 1, 87, 0,
      124) (BinaryTree.node (4752510472, 0, 103, 0,
      38) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4847708373, 1,
      243, 0, 148) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5598459767, 0, 113, 0,
      377) (BinaryTree.node (4990061213, 0, 231, 0, 2) (BinaryTree.node (4902620248, 0, 101, 0,
      14) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5662689679, 0, 82,
      0, 102) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6732042304, 0, 86, 0,
      288) (BinaryTree.node (6499884246, 1, 176, 0, 0) (BinaryTree.node (6382039258, 1, 225, 0,
      374) (BinaryTree.node (6359423597, 0, 202, 0,
      68) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6519421288, 1,
      114, 0, 11) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (7268421282, 0, 150, 0,
      227) (BinaryTree.node (6911050509, 1, 4, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7437313834, 1, 118, 0,
      170) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (9070546612, 1, 194, 0,
      222) (BinaryTree.node (8092832694, 1, 236, 0, 285) (BinaryTree.node (7898434519, 1, 89, 0,
      212) (BinaryTree.node (7692324302, 1, 157, 0, 257) (BinaryTree.node (7613589137, 0, 114, 0,
      11) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7951483879, 1, 62,
      0, 208) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8669071436, 0, 120, 0,
      269) (BinaryTree.node (8373302245, 0, 146, 0, 55) (BinaryTree.node (8217562868, 0, 179, 0,
      340) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8687218921, 0,
      164, 0, 217) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (9617931036, 1, 156, 0,
      181) (BinaryTree.node (9307167589, 1, 85, 0, 255) (BinaryTree.node (9252128043, 0, 89, 0,
      212) (BinaryTree.node (9221930418, 0, 36, 0,
      178) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9567194963, 0,
      152, 0, 89) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (9869845756, 0, 96, 0,
      0) (BinaryTree.node (9777644678, 1, 161, 0,
      25) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9882482085, 0, 13, 0,
      0) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (16086270569, 1, 208, 0,
      0) (BinaryTree.node (12752587487, 0, 243, 0, 148) (BinaryTree.node (11328880777, 1, 127, 0,
      331) (BinaryTree.node (10638778567, 0, 158, 0, 369) (BinaryTree.node (10497079922, 1, 188, 0,
      76) (BinaryTree.node (10486137805, 0, 116, 0, 167) (BinaryTree.node (10471643503, 0, 182, 0,
      318) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10517911052, 1,
      181, 0, 229) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (11056259682, 1, 71, 0,
      14) (BinaryTree.node (10935383725, 0, 94, 0, 292) (BinaryTree.node (10776246759, 0, 177, 0,
      91) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11088149461, 0,
      136, 0, 137) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (12267058231, 1, 167, 0,
      101) (BinaryTree.node (11704338390, 0, 156, 0, 181) (BinaryTree.node (11689661280, 0, 34, 0,
      113) (BinaryTree.node (11653556929, 1, 242, 0,
      54) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11956447074, 1,
      96, 0, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12322035435, 0, 163, 0,
      211) (BinaryTree.node (12318991144, 0, 131, 0, 114) (BinaryTree.node (12288089705, 0, 134, 0,
      4) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (12352273678, 0,
      216, 0, 4) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (13960822167, 0, 138, 0,
      166) (BinaryTree.node (13481306420, 1, 16, 0, 0) (BinaryTree.node (13356665294, 0, 73, 0,
      369) (BinaryTree.node (13037278773, 0, 213, 0, 167) (BinaryTree.node (12886924991, 0, 88, 0,
      290) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13426121253, 1,
      26, 0, 95) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (13722078992, 1, 92, 0,
      225) (BinaryTree.node (13675927473, 1, 163, 0, 211) (BinaryTree.node (13622773997, 1, 190, 0,
      109) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13882013346, 1,
      95, 0, 359) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (15074443052, 1, 76, 0,
      294) (BinaryTree.node (14305972746, 0, 102, 0, 179) (BinaryTree.node (14079569106, 0, 201, 0,
      139) (BinaryTree.node (13980070407, 1, 129, 0,
      336) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (14344338798, 0,
      137, 0, 349) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (15192180598, 1, 27, 0,
      11) (BinaryTree.node (15077540189, 1, 211, 0,
      188) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (15757649726, 1, 70, 0,
      343) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (18560322935, 1, 206, 0,
      328) (BinaryTree.node (17730829414, 1, 172, 0, 226) (BinaryTree.node (16821788014, 0, 149, 0,
      91) (BinaryTree.node (16720955944, 0, 124, 0, 21) (BinaryTree.node (16584359773, 0, 21, 0,
      166) (BinaryTree.node (16189133906, 0, 242, 0,
      54) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (16761959002, 0,
      186, 0, 82) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17258745208, 0, 8, 0,
      0) (BinaryTree.node (17254188838, 0, 123, 0, 151) (BinaryTree.node (17226340837, 1, 171, 0,
      87) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17486381940, 1,
      29, 0, 6) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (18429328727, 0, 237, 0,
      313) (BinaryTree.node (18059882782, 0, 172, 0, 226) (BinaryTree.node (17991190606, 1, 119, 0,
      143) (BinaryTree.node (17990114878, 0, 215, 0,
      238) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (18237385470, 1,
      28, 0, 191) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (18462200501, 0, 1, 0,
      0) (BinaryTree.node (18430134499, 1, 61, 0,
      243) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18484832011, 1, 141, 0,
      117) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (20047787843, 0, 90, 0,
      375) (BinaryTree.node (19561015387, 1, 68, 0, 207) (BinaryTree.node (18954867545, 1, 88, 0,
      290) (BinaryTree.node (18871696253, 1, 38, 0, 168) (BinaryTree.node (18828934475, 1, 116, 0,
      167) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (19165792218, 1,
      200, 0, 148) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19854305243, 0, 153, 0,
      44) (BinaryTree.node (19787116251, 1, 117, 0, 236) (BinaryTree.node (19750585928, 0, 53, 0,
      350) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (19937737700, 1,
      221, 0, 280) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (20775021723, 1, 143, 0,
      250) (BinaryTree.node (20475475380, 0, 4, 0, 0) (BinaryTree.node (20370531275, 0, 31, 0,
      134) (BinaryTree.node (20162468526, 0, 192, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (20696487747, 0,
      155, 0, 104) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (20964744494, 1, 245, 0,
      266) (BinaryTree.node (20778417547, 0, 71, 0,
      14) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (21025643571, 0, 196, 0,
      321) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, c1, w0, w1) lw rw =>
          let d1 := stepAdd (getGiant (c1 / 16)) (getBaby (c1 % 16)) w1
          let dc := stepAdd (getExt0 c0) d1 w0
          Nat.beq pk pk' && Nat.blt c0 2 && Nat.blt c1 252 && Nat.testBit
            0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (c0 * 252 + c1) &&
            sieve45DivCanonical 383 d1 && sieve45DivCanonical 383 dc && Nat.beq (sieve45DivPack 383
              dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 c1 : ℕ, c0 < 2 ∧ c1 <
        252 ∧ Nat.testBit
        0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (c0 * 252 + c1) = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 +
          (c1 : ℤ) • g1 ∧ sieve45DivPack 383 dc = pk := by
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
          have hc1_lt : c1 < 252 := Nat.blt_eq.mp hchk.1.1.1.1.1.1.2
          rcases hgetGiant (c1 / 16) (by omega) with ⟨hvg, hjg⟩
          rcases hgetBaby (c1 % 16) (Nat.mod_lt _ (by omega)) with ⟨hvb, hjb⟩
          rcases hstepAdd _ _ w1 hvg hvb (hComb.2.1 383 _ hchk.1.1.1.1.2) with ⟨hvd1, hjd1⟩
          rcases hgetExt0 c0 hc0_lt with ⟨hve0, hje0⟩
          rcases hstepAdd _ _ w0 hve0 hvd1 (hComb.2.1 383 _ hchk.1.1.1.2) with ⟨hvd, hjd⟩
          refine ⟨c0, c1, hc0_lt, hc1_lt, hchk.1.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((16 * (c1 / 16) : ℕ) : ℤ) + ((c1 % 16 : ℕ) : ℤ) = (c1 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c1 16
          rw [hjd, hje0, hjd1, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 383 287 230 true bst 0 ([(true,
      0x34004e0018009d0000007d00000021006c0046000000000019000500050005), (true,
      0x2a002800600000000e00000020000d0095001b00420000000b00000000), (true,
      0x4c000000000050000000be009e0000002c00000000), (true,
      0x29002d00000000007800b500000020000000220000000000ad0000005b0000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x34004e0018009d0000007d00000021006c0046000000000019000500050005), (true,
      0x2a002800600000000e00000020000d0095001b00420000000b00000000), (true,
      0x4c000000000050000000be009e0000002c00000000), (true,
      0x29002d00000000007800b500000020000000220000000000ad0000005b0000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 383 287 230 true bst 64 ([(true,
      0x62004300000000001300000000000000ab00000000000000000000), (true,
      0x69001b0090000000630000000000160000000000b500a20000002a00b50057), (true,
      0x4a0000008d007a00ad0000007300000000004100b3009f0000000000000061), (true,
      0x31000000000082003f0000000000000068000d00000000000000370000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x62004300000000001300000000000000ab00000000000000000000), (true,
      0x69001b0090000000630000000000160000000000b500a20000002a00b50057), (true,
      0x4a0000008d007a00ad0000007300000000004100b3009f0000000000000061), (true,
      0x31000000000082003f0000000000000068000d00000000000000370000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 383 287 230 true bst 128 ([(true,
      0x7e000000080018000000ac000e000600000031006500b200000000), (true,
      0x49003e00170000009c004400510000009f00a9003000000000000000a60000), (true,
      0x5d00170000000000000096002f0064000000000080000000000013008e0000), (true,
      0x3000000003002a0000000000000000000000bc0000007900000069005c0000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x7e000000080018000000ac000e000600000031006500b200000000), (true,
      0x49003e00170000009c004400510000009f00a9003000000000000000a60000), (true,
      0x5d00170000000000000096002f0064000000000080000000000013008e0000), (true,
      0x3000000003002a0000000000000000000000bc0000007900000069005c0000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 383 287 230 true bst 192 ([(true,
      0x4100000000001b00a300000000008500000000008a002e000000000000), (true,
      0x56003900380000001e0000001200a2006d003f002400080000001d00000000), (true,
      0xac0000000000000000000000880000000000630000000000060000), (true,
      0x7a0000003e00000000000000000000000f00a100000000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x4100000000001b00a300000000008500000000008a002e000000000000), (true,
      0x56003900380000001e0000001200a2006d003f002400080000001d00000000), (true,
      0xac0000000000000000000000880000000000630000000000060000), (true,
      0x7a0000003e00000000000000000000000f00a100000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 383 287 230 true bst 256 ([(true,
      0xb00000005d000f000000000000000000730065002f008900000000007a0000), (true,
      0x5f00bc0018000000000000005c000000870000004400530031000000000000), (true,
      0x6e002e00000000006e00a70000000000bf0000009c0015000000790000), (true,
      0x8f0000000000a7003a009e0000008b0038002700000000002c000f0000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xb00000005d000f000000000000000000730065002f008900000000007a0000), (true,
      0x5f00bc0018000000000000005c000000870000004400530031000000000000), (true,
      0x6e002e00000000006e00a70000000000bf0000009c0015000000790000), (true,
      0x8f0000000000a7003a009e0000008b0038002700000000002c000f0000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 383 287 230 true bst 320 (([(true,
      0xb1001f0000005300000000007f000000aa003d006e00970000007b00210075), (true,
      0x8600850062000000000000007400930000000000ae004a001a000000000000), (true,
      0xb000000000000000790066000000aa00000000000000000000002e0000), (false, 94), (false, 0),
      (false, 0), (false, 0), (false, 176), (false, 53)] ++ [(false, 0), (false, 45), (false, 0),
      (false, 106), (false, 8), (false, 0), (false, 0), (false, 5), (false, 5)])) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen (([(true,
      0xb1001f0000005300000000007f000000aa003d006e00970000007b00210075), (true,
      0x8600850062000000000000007400930000000000ae004a001a000000000000), (true,
      0xb000000000000000790066000000aa00000000000000000000002e0000), (false, 94), (false, 0),
      (false, 0), (false, 0), (false, 176), (false, 53)] ++ [(false, 0), (false, 45), (false, 0),
      (false, 106), (false, 8), (false, 0), (false, 0), (false, 5), (false, 5)])) = 63 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (287 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 383 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x34004e0018009d0000007d00000021006c0046000000000019000500050005), (true,
                    0x2a002800600000000e00000020000d0095001b00420000000b00000000), (true,
                    0x4c000000000050000000be009e0000002c00000000), (true,
                    0x29002d00000000007800b500000020000000220000000000ad0000005b0000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x62004300000000001300000000000000ab00000000000000000000), (true,
                    0x69001b0090000000630000000000160000000000b500a20000002a00b50057), (true,
                    0x4a0000008d007a00ad0000007300000000004100b3009f0000000000000061), (true,
                    0x31000000000082003f0000000000000068000d00000000000000370000)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x7e000000080018000000ac000e000600000031006500b200000000), (true,
                    0x49003e00170000009c004400510000009f00a9003000000000000000a60000), (true,
                    0x5d00170000000000000096002f0064000000000080000000000013008e0000), (true,
                    0x3000000003002a0000000000000000000000bc0000007900000069005c0000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x4100000000001b00a300000000008500000000008a002e000000000000), (true,
                    0x56003900380000001e0000001200a2006d003f002400080000001d00000000), (true,
                    0xac0000000000000000000000880000000000630000000000060000), (true,
                    0x7a0000003e00000000000000000000000f00a100000000)]) hyt_3 x y W hy hs (by omega)
                    (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0xb00000005d000f000000000000000000730065002f008900000000007a0000), (true,
                    0x5f00bc0018000000000000005c000000870000004400530031000000000000), (true,
                    0x6e002e00000000006e00a70000000000bf0000009c0015000000790000), (true,
                    0x8f0000000000a7003a009e0000008b0038002700000000002c000f0000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 383 287 230 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 (([(true,
                    0xb1001f0000005300000000007f000000aa003d006e00970000007b00210075), (true,
                    0x8600850062000000000000007400930000000000ae004a001a000000000000), (true,
                    0xb000000000000000790066000000aa00000000000000000000002e0000), (false, 94),
                    (false, 0), (false, 0), (false, 0), (false, 176), (false, 53)] ++ [(false, 0),
                    (false, 45), (false, 0), (false, 106), (false, 8), (false, 0), (false, 0),
                    (false, 5), (false, 5)])) hyt_5 x y W hy hs
                      (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 383 d) hmem with ⟨c0, c1, hc0, hc1, hbit, dc,
      hvdc, hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 383 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 + (a1 : ℤ) • g1 = (c0 : ℤ) • g0 + (c1 : ℤ) • g1 := by
    rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  rcases hinj a0 a1 c0 c1 ha0_lt ha1_lt hc0 hc1 hj_eq with ⟨heq0, heq1⟩
  have hcode : ((((m 1 + m 2) % (2 : ℤ)) * (252 : ℤ) + (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 +
      (141 : ℤ) * m 2 + m 3) % (252 : ℤ))).toNat) = c0 * 252 + c1 := by
    have hnn0 := Int.emod_nonneg (m 1 + m 2) (by omega : (2 : ℤ) ≠ 0)
    have hnn1 := Int.emod_nonneg ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3)
        (by omega : (252 : ℤ) ≠ 0)
    have h0 : (m 1 + m 2) % (2 : ℤ) = (c0 : ℤ) := by
      rw [← heq0]; exact (Int.toNat_of_nonneg hnn0).symm
    have h1 : ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ) = (c1 : ℤ) :=
        by rw [← heq1]; exact (Int.toNat_of_nonneg hnn1).symm
    rw [h0, h1]; exact_mod_cast (rfl : ((c0 * 252 + c1 : ℕ) : ℤ).toNat = c0 * 252 + c1)
  rw [hcode]; exact hbit

end SingmastersConjecture
