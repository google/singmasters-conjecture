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
# Mordell–Weil Sieve Stage 1 Batch20 (Pillar 6)

Proves `sieve45_stage1_batch_20` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch20`). -/
theorem sieve45_stage1_batch_20 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xeffffffffffffff ((((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 +
      m 3) % (60 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 563 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 563) ≠ 0 := by decide
  have h2 : (2 : ZMod 563) ≠ 0 := by decide
  have : Fact (Nat.Prime 563) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 563) ≠ 0) := ⟨h5⟩
  rcases hgp 563 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 563 := x.val_lt
  rcases hArith 563 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 563 h2 0
  set P1 := sieve45BasisModP 563 h2 1
  set P2 := sieve45BasisModP 563 h2 2
  set P3 := sieve45BasisModP 563 h2 3
  have hkr_0 : sieve45LinComb 563 (5122) (0) (0) (61464) = s45Zero := by decide +kernel
  have hk0 : (5122 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (61464 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 563 h2 valid toJ hM (5122) (0) (0) (61464)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 563 (0) (5122) (0) (189514) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (5122 : ℤ) • P1 + (0 : ℤ) • P2 + (189514 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 563 h2 valid toJ hM (0) (5122) (0) (189514)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 563 (0) (0) (5122) (240734) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (5122 : ℤ) • P2 + (240734 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 563 h2 valid toJ hM (0) (0) (5122) (240734)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 563 (0) (0) (0) (307320) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (307320 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 563 h2 valid toJ hM (0) (0) (0) (307320)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 563 (0) (0) (0) (5122) = s45Deg2 13 89 350 437 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 563 h2 valid toJ hM (0) (0) (0) (5122)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 13 89 350 437) := hdg_0.1
  set g0 : J45 (ZMod 563) := toJ (s45Deg2 13 89 350 437)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (5122 : ℤ) • P3 := hdg_0.2
  have hord0 : (60 : ℤ) • g0 = 0 := by
    have hlin : (60 : ℤ) • g0 = (0 : ℤ) • ((5122 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (61464 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (5122 : ℤ) • P1 + (0 : ℤ) • P2 +
        (189514 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5122 : ℤ) • P2 +
        (240734 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (307320 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ)).toNat
  have ha0_lt : a0 < 60 := by
    have hnn : 0 ≤ ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ) < (60 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 :=
      by
    have hnn : 0 ≤ ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 +
        m 3) (60 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (5122 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (5122 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((5122 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (61464 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (5122 : ℤ) • P1 + (0 : ℤ) • P2 + (189514 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5122 : ℤ) • P2 + (240734 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (307320 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 563 (sieve45Nsmul 563 30 (s45Deg2 13 89 350 437)) &&
      !(sieve45DivEq (sieve45Nsmul 563 30 (s45Deg2 13 89 350 437)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (30 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 563 (sieve45Nsmul 563 30 (s45Deg2 13 89 350 437)) hnz_q2_chk.1
    rcases hComb.2.2.1 563 h2 valid toJ hM 30
        (by decide) (s45Deg2 13 89 350 437) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 563 30 (s45Deg2 13 89 350 437)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 563 30 (s45Deg2 13 89 350 437)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 563 (sieve45Nsmul 563 20 (s45Deg2 13 89 350 437)) &&
      !(sieve45DivEq (sieve45Nsmul 563 20 (s45Deg2 13 89 350 437)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (20 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 563 (sieve45Nsmul 563 20 (s45Deg2 13 89 350 437)) hnz_q3_chk.1
    rcases hComb.2.2.1 563 h2 valid toJ hM 20
        (by decide) (s45Deg2 13 89 350 437) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 563 20 (s45Deg2 13 89 350 437)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 563 20 (s45Deg2 13 89 350 437)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 563 (sieve45Nsmul 563 12 (s45Deg2 13 89 350 437)) &&
      !(sieve45DivEq (sieve45Nsmul 563 12 (s45Deg2 13 89 350 437)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (12 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 563 (sieve45Nsmul 563 12 (s45Deg2 13 89 350 437)) hnz_q5_chk.1
    rcases hComb.2.2.1 563 h2 valid toJ hM 12
        (by decide) (s45Deg2 13 89 350 437) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 563 12 (s45Deg2 13 89 350 437)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 563 12 (s45Deg2 13 89 350 437)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 60 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 60 := Nat.le_of_dvd (by omega) hqd
    have hprod : 60 = 2 * 2 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 : ℕ, d0 < 60 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 60 / Nat.gcd d0 60
    have hg_dvd : Nat.gcd d0 60 ∣ 60 := Nat.gcd_dvd_right d0 60
    have hg_lt : Nat.gcd d0 60 < 60 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 60)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 60 = 60 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 60 := dvd_trans hqd ⟨Nat.gcd d0 60, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 60 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 60 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 60 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 60) * k := by rw [hqt]; ring
        _ = 60 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (60 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 60) o0 := by
          have hpos : 0 < Nat.gcd d0 60 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 60) := by
          have hpos : 0 < Nat.gcd d0 60 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 60 * (t * (d0 / Nat.gcd d0 60)) = Nat.gcd d0 60 * (o0 * k) := by
            calc Nat.gcd d0 60 * (t * (d0 / Nat.gcd d0 60)) = t * (Nat.gcd d0 60 *
                (d0 / Nat.gcd d0 60)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 60)]
              _ = 60 * k := hk
              _ = (o0 * Nat.gcd d0 60) * k := by rw [ho_mul]
              _ = Nat.gcd d0 60 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 60
    have hr0_lt : r0 < 60 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 60
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((60 * ((t * d0) / 60) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
          by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((60 * ((t * d0) / 60) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 60 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 60
      have h1 : q * (t * d0) = 60 * (q * ((t * d0) / 60)) + q * r0 := by
        calc q * (t * d0) = q * (60 * ((t * d0) / 60) + r0) := by conv_lhs => rw [← hdiv]
          _ = 60 * (q * ((t * d0) / 60)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 60), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 30 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 30 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (30 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (30 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (30 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 30)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (30 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (60 : ℤ) + (30 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (30 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (30 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (30 : ℤ)) + (30 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (60 : ℤ) + (30 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 20 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 20 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (20 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (20 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (20 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 20)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (20 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (60 : ℤ) + (20 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (20 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (20 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (20 : ℤ)) + (20 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (60 : ℤ) + (20 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 12 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 12 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (12 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (12 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (12 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 12)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (12 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (60 : ℤ) + (12 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (12 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (12 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (12 : ℤ)) + (12 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (60 : ℤ) + (12 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 60 → v0 < 60 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) < (60 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 60 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (60 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 563 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 563 a2 b2 w
        match Nat.beq r.1 563 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 563 a2 b2 w).1 563 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 563 a2 b2 w).1 ≠ 563 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 563 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 563)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 563 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 13 89 350 437, 0), (s45Deg2 139 442 463 444,
      0), (s45Deg2 365 11 87 52, 94), (s45Deg2 166 494 497 292, 425), (s45Deg2 425 339 119 519,
      369), (s45Deg2 345 237 498 233, 396), (s45Deg2 408 397 119 210, 56)]
  have hbaby_chk : chkChain (s45Deg2 13 89 350 437) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 8 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 13 89 350 437) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 563 (s45Deg2 386 509 445 238) && sieve45DivEq (stepAdd
      (getBaby 7) (s45Deg2 13 89 350 437) 451) (s45Deg2 386 509 445 238)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 386 509 445 238) ∧ toJ (s45Deg2 386 509 445 238) =
      (8 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 7) (s45Deg2 13 89 350 437) 451 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 563 _ hstepB_chk.1
    rcases hgetBaby 7 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 7) (s45Deg2 13 89 350 437) 451 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 386 509 445 238, 0),
      (s45Deg2 405 207 494 483, 0), (s45Deg2 533 57 145 559, 252), (s45Deg2 487 180 260 458, 309),
      (s45Deg2 211 153 215 52, 294), (s45Deg2 446 215 38 500, 204), (s45Deg2 166 494 66 271, 131)]
  have hgiant_chk : chkChain (s45Deg2 386 509 445 238) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 8 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((8 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((8 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 386 509 445 238) ((8 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 42613599314 (BinaryTree.node 16856877921 (BinaryTree.node 9307484275
      (BinaryTree.node 913157776 (BinaryTree.node 313 (BinaryTree.node 0 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 846656824 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 4142129100 (BinaryTree.node 1473133303 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 7993198556 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 13151707662
      (BinaryTree.node 11409420647 (BinaryTree.node 9348136099 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 12479290844 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 14571824326
      (BinaryTree.node 14298588537 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 27061141518 (BinaryTree.node 19357956171 (BinaryTree.node 18061034020
      (BinaryTree.node 17110933943 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 18834082839
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 22553028409 (BinaryTree.node 21268234948
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 26168184888 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 37513505070 (BinaryTree.node 35080350715 (BinaryTree.node
      34451248818 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 36863614936 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 41737977759 (BinaryTree.node 39470415848 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 82587681226 (BinaryTree.node
      66197595982 (BinaryTree.node 61178354782 (BinaryTree.node 58035409040 (BinaryTree.node
      52266564575 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 58910724241 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 63785059982 (BinaryTree.node 63135377216 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 65568330949 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 79380697470 (BinaryTree.node 74480599868 (BinaryTree.node 73587753152
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 78095506279 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 81814555263 (BinaryTree.node 81290529081 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 91300471049 (BinaryTree.node
      86350079803 (BinaryTree.node 83791855589 (BinaryTree.node 83538127273 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 86076861036 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 88169586230 (BinaryTree.node 87496786612 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 89239256783 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 99175657863
      (BinaryTree.node 92655618456 (BinaryTree.node 91340963289 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 96506895700 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 99801842872
      (BinaryTree.node 99735850782 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (42613599314, 8,
      0) (BinaryTree.node (16856877921, 26, 423) (BinaryTree.node (9307484275, 3,
      0) (BinaryTree.node (913157776, 15, 209) (BinaryTree.node (313, 30, 0) (BinaryTree.node (0,
      0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (846656824, 36,
      433) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4142129100, 50,
      203) (BinaryTree.node (1473133303, 35,
      380) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7993198556, 55,
      88) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (13151707662, 42,
      221) (BinaryTree.node (11409420647, 12, 8) (BinaryTree.node (9348136099, 40,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (12479290844, 31,
      270) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (14571824326, 17,
      266) (BinaryTree.node (14298588537, 44,
      412) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (27061141518,
      37, 179) (BinaryTree.node (19357956171, 9, 132) (BinaryTree.node (18061034020, 41,
      71) (BinaryTree.node (17110933943, 46,
      32) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18834082839, 28,
      319) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (22553028409, 59,
      300) (BinaryTree.node (21268234948, 58,
      539) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (26168184888, 39,
      508) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (37513505070, 7,
      0) (BinaryTree.node (35080350715, 33, 554) (BinaryTree.node (34451248818, 49,
      52) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (36863614936, 47,
      239) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (41737977759, 6,
      0) (BinaryTree.node (39470415848, 38,
      181) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (82587681226,
      19, 194) (BinaryTree.node (66197595982, 11, 27) (BinaryTree.node (61178354782, 22,
      31) (BinaryTree.node (58035409040, 52, 332) (BinaryTree.node (52266564575, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (58910724241, 54,
      337) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (63785059982, 13,
      193) (BinaryTree.node (63135377216, 53,
      301) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (65568330949, 27,
      354) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (79380697470, 2,
      0) (BinaryTree.node (74480599868, 21, 69) (BinaryTree.node (73587753152, 23,
      306) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (78095506279, 1,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (81814555263, 32,
      0) (BinaryTree.node (81290529081, 51,
      336) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (91300471049,
      20, 461) (BinaryTree.node (86350079803, 16, 0) (BinaryTree.node (83791855589, 34,
      221) (BinaryTree.node (83538127273, 14,
      476) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (86076861036, 43,
      553) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (88169586230, 29,
      499) (BinaryTree.node (87496786612, 18,
      273) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (89239256783, 48,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (99175657863, 25,
      361) (BinaryTree.node (92655618456, 5, 0) (BinaryTree.node (91340963289, 57,
      23) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (96506895700, 10,
      6) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (99801842872, 24,
      0) (BinaryTree.node (99735850782, 45,
      1) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 8)) (getBaby (c0 % 8)) w0
          Nat.beq pk pk' && Nat.blt c0 60 && Nat.testBit 0xeffffffffffffff c0 &&
            sieve45DivCanonical 563 dc && Nat.beq (sieve45DivPack 563 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 60 ∧ Nat.testBit 0xeffffffffffffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 563 dc = pk := by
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
          have hc0_lt : c0 < 60 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 8 < 8 := by omega
          have hb_lt : c0 % 8 < 8 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 8) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 8) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 563 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((8 * (c0 / 8) : ℕ) : ℤ) + ((c0 % 8 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 8
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 563 5122 338 true bst 0 ([(true,
      0xf00a20000000000000000011300000000002c0019000500050005), (true,
      0xa20000000000bd00ac00520000000600000000000000000050006a00000000), (true,
      0xbe003100fc0060000000010000000000000000006c00000000), (true,
      0xe8000000ce0000000000be004d00bc00430000000000360000005c0000002d)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0xf00a20000000000000000011300000000002c0019000500050005), (true,
      0xa20000000000bd00ac00520000000600000000000000000050006a00000000), (true,
      0xbe003100fc0060000000010000000000000000006c00000000), (true,
      0xe8000000ce0000000000be004d00bc00430000000000360000005c0000002d)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 563 5122 338 true bst 64 ([(true,
      0x65000000fa00000065000000b900600000000000c5010400000000), (true,
      0x54010f009f007f004d0000000000b60000000000b000d600ed00cb00000000), (true,
      0xe4000b0000003d007c0000000000a200000000000000890000006c00e400e8), (true,
      0x2000710109002c00a00051000000be004800e10028008d0000000000000000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x65000000fa00000065000000b900600000000000c5010400000000), (true,
      0x54010f009f007f004d0000000000b60000000000b000d600ed00cb00000000), (true,
      0xe4000b0000003d007c0000000000a200000000000000890000006c00e400e8), (true,
      0x2000710109002c00a00051000000be004800e10028008d0000000000000000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 563 5122 338 true bst 128 ([(true,
      0xc5000000d10085002f0000002e00e800fa0081000000000000000d0000), (true,
      0x10c00c800000000001e00e900b10000000000bd00000000007b006900000000), (true,
      0x5500000049000000260000001a0073007e0000000000e600dd006c008c), (true,
      0xe90000000000c1002200000000001a000000280000000000000000007f00ef)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0xc5000000d10085002f0000002e00e800fa0081000000000000000d0000), (true,
      0x10c00c800000000001e00e900b10000000000bd00000000007b006900000000), (true,
      0x5500000049000000260000001a0073007e0000000000e600dd006c008c), (true,
      0xe90000000000c1002200000000001a000000280000000000000000007f00ef)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 563 5122 338 true bst 192 ([(true,
      0xc007d000700fe0000006400cb006800000000000000000000000000000000), (true,
      0x9100c20027000000df0115008a00f600000000002a000000b80086000000bf), (true,
      0x50000000410000010c0107000000eb001a00a700000000000000ae00a10017), (true,
      0x950074008c0000000000000000010b000000000000000000bd000000000000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0xc007d000700fe0000006400cb006800000000000000000000000000000000), (true,
      0x9100c20027000000df0115008a00f600000000002a000000b80086000000bf), (true,
      0x50000000410000010c0107000000eb001a00a700000000000000ae00a10017), (true,
      0x950074008c0000000000000000010b000000000000000000bd000000000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 563 5122 338 true bst 256 ([(true,
      0xd400000000009000000000000000000000000000ed0000000000e700000109), (true,
      0xed00000018000000000044000000d7000000000056008f0025000000240000), (true,
      0xf9008f00fe000000d700e80000000000ea000000bf004c0043000000000000), (true,
      0xff007a004900a9000000000000004000db00000000004800f00000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xd400000000009000000000000000000000000000ed0000000000e700000109), (true,
      0xed00000018000000000044000000d7000000000056008f0025000000240000), (true,
      0xf9008f00fe000000d700e80000000000ea000000bf004c0043000000000000), (true,
      0xff007a004900a9000000000000004000db00000000004800f00000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 563 5122 338 true bst 320 ([(true,
      0xe9008a000000000000000001020000000000d5000600e2002500f700000013), (true,
      0x3400c9000e005a00000000010300c8008d0004), (true,
      0x11600b90000000000860000000000000001006b00550000009f00cb0047), (true,
      0xfc00000085000000000020000000ec0000000000000000000000000043)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0xe9008a000000000000000001020000000000d5000600e2002500f700000013), (true,
      0x3400c9000e005a00000000010300c8008d0004), (true,
      0x11600b90000000000860000000000000001006b00550000009f00cb0047), (true,
      0xfc00000085000000000020000000ec0000000000000000000000000043)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 563 5122 338 true bst 384 ([(true,
      0x3f00000000001e0000000000000016010b0000000c00000000003200000003), (true,
      0x13000000000000000000730038000000a100000040008700890000), (true,
      0xca004d0000000000d20114000000000000000b000001100000000000000000), (true,
      0xae00000000000000dc000000000000000000000063000000650000000000fc)]) = true := by
        decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x3f00000000001e0000000000000016010b0000000c00000000003200000003), (true,
      0x13000000000000000000730038000000a100000040008700890000), (true,
      0xca004d0000000000d20114000000000000000b000001100000000000000000), (true,
      0xae00000000000000dc000000000000000000000063000000650000000000fc)]) = 64 := by decide
  have hyt_7 : sieve45CheckM1Tree 563 5122 338 true bst 448 ([(true,
      0xdd000f005c002a00000006000000bc00660000000000580000000000000000), (true,
      0x59009b0000011800000000008100320000000000000000005800870000), (true,
      0x4600000000000000ce000000370000005b000000260000000000d70086008f), (true,
      0x360000007c008100dc000000000000004b0000000000fe00820000)]) = true := by decide +kernel
  have hytlen_7 : sieve45YTreeLen ([(true,
      0xdd000f005c002a00000006000000bc00660000000000580000000000000000), (true,
      0x59009b0000011800000000008100320000000000000000005800870000), (true,
      0x4600000000000000ce000000370000005b000000260000000000d70086008f), (true,
      0x360000007c008100dc000000000000004b0000000000fe00820000)]) = 64 := by decide
  have hyt_8 : sieve45CheckM1Tree 563 5122 338 true bst 512 ([(true,
      0x42000000360007000000000000000000dc000000000000006e000000000000), (true,
      0x51005b00ce0000000000e50000001300e8000000000000007a00870000), (true,
      0xf7000000b7000000000000000000000000003700e6001600a800e2), (false, 0), (false, 5), (false,
      5)]) = true := by decide +kernel
  have hytlen_8 : sieve45YTreeLen ([(true,
      0x42000000360007000000000000000000dc000000000000006e000000000000), (true,
      0x51005b00ce0000000000e50000001300e8000000000000007a00870000), (true,
      0xf7000000b7000000000000000000000000003700e6001600a800e2), (false, 0), (false, 5), (false,
      5)]) = 51 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (5122 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 563 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0xf00a20000000000000000011300000000002c0019000500050005), (true,
                    0xa20000000000bd00ac00520000000600000000000000000050006a00000000), (true,
                    0xbe003100fc0060000000010000000000000000006c00000000), (true,
                    0xe8000000ce0000000000be004d00bc00430000000000360000005c0000002d)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x65000000fa00000065000000b900600000000000c5010400000000), (true,
                    0x54010f009f007f004d0000000000b60000000000b000d600ed00cb00000000), (true,
                    0xe4000b0000003d007c0000000000a200000000000000890000006c00e400e8), (true,
                    0x2000710109002c00a00051000000be004800e10028008d0000000000000000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0xc5000000d10085002f0000002e00e800fa0081000000000000000d0000), (true,
                    0x10c00c800000000001e00e900b10000000000bd00000000007b006900000000), (true,
                    0x5500000049000000260000001a0073007e0000000000e600dd006c008c), (true,
                    0xe90000000000c1002200000000001a000000280000000000000000007f00ef)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0xc007d000700fe0000006400cb006800000000000000000000000000000000), (true,
                    0x9100c20027000000df0115008a00f600000000002a000000b80086000000bf), (true,
                    0x50000000410000010c0107000000eb001a00a700000000000000ae00a10017), (true,
                    0x950074008c0000000000000000010b000000000000000000bd000000000000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0xd400000000009000000000000000000000000000ed0000000000e700000109), (true,
                    0xed00000018000000000044000000d7000000000056008f0025000000240000), (true,
                    0xf9008f00fe000000d700e80000000000ea000000bf004c0043000000000000), (true,
                    0xff007a004900a9000000000000004000db00000000004800f00000)]) hyt_4 x y W hy hs
                    (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0xe9008a000000000000000001020000000000d5000600e2002500f700000013), (true,
                    0x3400c9000e005a00000000010300c8008d0004), (true,
                    0x11600b90000000000860000000000000001006b00550000009f00cb0047), (true,
                    0xfc00000085000000000020000000ec0000000000000000000000000043)]) hyt_5 x y W hy
                    hs (by omega) (by rw [hytlen_5]; omega) hW
    by_cases hxc_6 : x.val < 448
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(true,
                    0x3f00000000001e0000000000000016010b0000000c00000000003200000003), (true,
                    0x13000000000000000000730038000000a100000040008700890000), (true,
                    0xca004d0000000000d20114000000000000000b000001100000000000000000), (true,
                    0xae00000000000000dc000000000000000000000063000000650000000000fc)]) hyt_6 x y W
                    hy hs (by omega) (by rw [hytlen_6]; omega) hW
    by_cases hxc_7 : x.val < 512
    · exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 448 ([(true,
                    0xdd000f005c002a00000006000000bc00660000000000580000000000000000), (true,
                    0x59009b0000011800000000008100320000000000000000005800870000), (true,
                    0x4600000000000000ce000000370000005b000000260000000000d70086008f), (true,
                    0x360000007c008100dc000000000000004b0000000000fe00820000)]) hyt_7 x y W hy hs
                    (by omega) (by rw [hytlen_7]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 563 5122 338 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 512 ([(true,
                    0x42000000360007000000000000000000dc000000000000006e000000000000), (true,
                    0x51005b00ce0000000000e50000001300e8000000000000007a00870000), (true,
                    0xf7000000b7000000000000000000000000003700e6001600a800e2), (false, 0), (false,
                    5), (false, 5)]) hyt_8 x y W hy hs (by omega) (by rw [hytlen_8]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 563 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 563 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
