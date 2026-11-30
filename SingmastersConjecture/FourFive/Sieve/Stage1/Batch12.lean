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
# Mordell–Weil Sieve Stage 1 Batch12 (Pillar 6)

Proves `sieve45_stage1_batch_12` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch12`). -/
theorem sieve45_stage1_batch_12 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x1fffff ((((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 331 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 331) ≠ 0 := by decide
  have h2 : (2 : ZMod 331) ≠ 0 := by decide
  have : Fact (Nat.Prime 331) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 331) ≠ 0) := ⟨h5⟩
  rcases hgp 331 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 331 := x.val_lt
  rcases hArith 331 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 331 h2 0
  set P1 := sieve45BasisModP 331 h2 1
  set P2 := sieve45BasisModP 331 h2 2
  set P3 := sieve45BasisModP 331 h2 3
  have hkr_0 : sieve45LinComb 331 (2546) (0) (0) (0) = s45Zero := by decide +kernel
  have hk0 : (2546 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 331 h2 valid toJ hM (2546) (0) (0) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 331 (0) (7638) (0) (12730) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (7638 : ℤ) • P1 + (0 : ℤ) • P2 + (12730 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 331 h2 valid toJ hM (0) (7638) (0) (12730)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 331 (0) (0) (2546) (0) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (2546 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 331 h2 valid toJ hM (0) (0) (2546) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 331 (0) (0) (0) (17822) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (17822 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 331 h2 valid toJ hM (0) (0) (0) (17822)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 331 (0) (5092) (0) (7638) = s45Deg2 156 306 83 280 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 331 h2 valid toJ hM (0) (5092) (0) (7638)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 156 306 83 280) := hdg_0.1
  set g0 : J45 (ZMod 331) := toJ (s45Deg2 156 306 83 280)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (5092 : ℤ) • P1 + (0 : ℤ) • P2 + (7638 : ℤ) • P3 := hdg_0.2
  have hord0 : (21 : ℤ) • g0 = 0 := by
    have hlin : (21 : ℤ) • g0 = (0 : ℤ) • ((2546 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (0 : ℤ) • P3) + (14 : ℤ) • ((0 : ℤ) • P0 + (7638 : ℤ) • P1 + (0 : ℤ) • P2 +
        (12730 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2546 : ℤ) • P2 +
        (0 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (17822 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat
  have ha0_lt : a0 < 21 := by
    have hnn : 0 ≤ ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ) < (21 : ℤ) := Int.emod_lt_of_pos _
        (by omega)
    omega
  have ha0_smul : ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) (21 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (21 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (2546 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (2546 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((5 : ℤ) * m 1 + (18 : ℤ) * m 3) • g0) + ((m 0) • ((2546 : ℤ) • P0 + (0 : ℤ) • P1 +
        (0 : ℤ) • P2 + (0 : ℤ) • P3) + ((-3 : ℤ) * m 1 + (-12 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (7638 : ℤ) • P1 + (0 : ℤ) • P2 + (12730 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (2546 : ℤ) • P2 + (0 : ℤ) • P3) + (m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (17822 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q3_chk : (sieve45DivCanonical 331 (sieve45Nsmul 331 7 (s45Deg2 156 306 83 280)) &&
      !(sieve45DivEq (sieve45Nsmul 331 7 (s45Deg2 156 306 83 280)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (7 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 331 (sieve45Nsmul 331 7 (s45Deg2 156 306 83 280)) hnz_q3_chk.1
    rcases hComb.2.2.1 331 h2 valid toJ hM 7
        (by decide) (s45Deg2 156 306 83 280) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 331 7 (s45Deg2 156 306 83 280)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 331 7 (s45Deg2 156 306 83 280)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 331 (sieve45Nsmul 331 3 (s45Deg2 156 306 83 280)) &&
      !(sieve45DivEq (sieve45Nsmul 331 3 (s45Deg2 156 306 83 280)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (3 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 331 (sieve45Nsmul 331 3 (s45Deg2 156 306 83 280)) hnz_q7_chk.1
    rcases hComb.2.2.1 331 h2 valid toJ hM 3
        (by decide) (s45Deg2 156 306 83 280) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 331 3 (s45Deg2 156 306 83 280)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 331 3 (s45Deg2 156 306 83 280)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 21 → q = 3 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 21 := Nat.le_of_dvd (by omega) hqd
    have hprod : 21 = 3 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (h0 | h1)
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
  have hker : ∀ d0 : ℕ, d0 < 21 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 21 / Nat.gcd d0 21
    have hg_dvd : Nat.gcd d0 21 ∣ 21 := Nat.gcd_dvd_right d0 21
    have hg_lt : Nat.gcd d0 21 < 21 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 21)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 21 = 21 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 21 := dvd_trans hqd ⟨Nat.gcd d0 21, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 21 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 21 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 21 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 21) * k := by rw [hqt]; ring
        _ = 21 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (21 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 21) o0 := by
          have hpos : 0 < Nat.gcd d0 21 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 21) := by
          have hpos : 0 < Nat.gcd d0 21 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 21 * (t * (d0 / Nat.gcd d0 21)) = Nat.gcd d0 21 * (o0 * k) := by
            calc Nat.gcd d0 21 * (t * (d0 / Nat.gcd d0 21)) = t * (Nat.gcd d0 21 *
                (d0 / Nat.gcd d0 21)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 21)]
              _ = 21 * k := hk
              _ = (o0 * Nat.gcd d0 21) * k := by rw [ho_mul]
              _ = Nat.gcd d0 21 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 21
    have hr0_lt : r0 < 21 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 21
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((21 * ((t * d0) / 21) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
          by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((21 * ((t * d0) / 21) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (21 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 21 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 21
      have h1 : q * (t * d0) = 21 * (q * ((t * d0) / 21)) + q * r0 := by
        calc q * (t * d0) = q * (21 * ((t * d0) / 21) + r0) := by conv_lhs => rw [← hdiv]
          _ = 21 * (q * ((t * d0) / 21)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 21), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl
    · have hdvd_sq : 7 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 7 = 21 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (7 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((21 : ℤ) • g0) +
            (7 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (7 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 7)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (7 : ℤ) = (21 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (21 : ℤ) + (7 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (7 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (7 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (7 : ℤ)) + (7 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (21 : ℤ) + (7 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 3 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 3 = 21 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (3 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((21 : ℤ) • g0) +
            (3 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (3 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 3)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (3 : ℤ) = (21 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (21 : ℤ) + (3 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (3 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (3 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (3 : ℤ)) + (3 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (21 : ℤ) + (3 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 21 → v0 < 21 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (21 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (21 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (21 : ℤ) < (21 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 21 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (21 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (21 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (21 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (21 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 331 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 331 a2 b2 w
        match Nat.beq r.1 331 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 331 a2 b2 w).1 331 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 331 a2 b2 w).1 ≠ 331 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 331 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 331)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 331 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 156 306 83 280, 0), (s45Deg2 76 145 29 67,
      0), (s45Deg2 78 162 133 227, 74), (s45Deg2 282 18 2 285, 91)]
  have hbaby_chk : chkChain (s45Deg2 156 306 83 280) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 5 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 156 306 83 280) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 331 (s45Deg2 287 88 56 17) && sieve45DivEq (stepAdd
      (getBaby 4) (s45Deg2 156 306 83 280) 304) (s45Deg2 287 88 56 17)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 287 88 56 17) ∧ toJ (s45Deg2 287 88 56 17) = (5 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 4) (s45Deg2 156 306 83 280) 304 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 331 _ hstepB_chk.1
    rcases hgetBaby 4 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 4) (s45Deg2 156 306 83 280) 304 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 287 88 56 17, 0), (s45Deg2 117 250 254 68,
      0), (s45Deg2 243 94 297 221, 246), (s45Deg2 156 306 248 51, 327)]
  have hgiant_chk : chkChain (s45Deg2 287 88 56 17) giantTail s45Zero = true := by decide +kernel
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
          hchkChain (s45Deg2 287 88 56 17) ((5 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
          0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 4152370226 (BinaryTree.node 2494019911 (BinaryTree.node 1704337157
      (BinaryTree.node 622774140 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2433069199 (BinaryTree.node 1876881373 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3793384204 (BinaryTree.node 3252985336
      (BinaryTree.node 2519053987 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3992982003 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 9546242359
      (BinaryTree.node 8246819732 (BinaryTree.node 8047177247 (BinaryTree.node 7887742960
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 9521097497
      (BinaryTree.node 8787130568 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 10335771859 (BinaryTree.node 10163418047 (BinaryTree.node 9607123479
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11417381226
      (BinaryTree.nil) (BinaryTree.nil))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (4152370226, 7,
      276) (BinaryTree.node (2494019911, 10, 0) (BinaryTree.node (1704337157, 17,
      207) (BinaryTree.node (622774140, 5, 0) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2433069199, 2,
      0) (BinaryTree.node (1876881373, 20,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3793384204, 18,
      277) (BinaryTree.node (3252985336, 9, 264) (BinaryTree.node (2519053987, 13,
      298) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3992982003, 6,
      32) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (9546242359, 11,
      198) (BinaryTree.node (8246819732, 3, 0) (BinaryTree.node (8047177247, 15,
      0) (BinaryTree.node (7887742960, 14,
      273) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9521097497, 8,
      303) (BinaryTree.node (8787130568, 12,
      310) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (10335771859, 4,
      0) (BinaryTree.node (10163418047, 1, 0) (BinaryTree.node (9607123479, 19,
      322) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11417381226, 16,
      59) (BinaryTree.nil) (BinaryTree.nil))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 5)) (getBaby (c0 % 5)) w0
          Nat.beq pk pk' && Nat.blt c0 21 && Nat.testBit 0x1fffff c0 &&
            sieve45DivCanonical 331 dc && Nat.beq (sieve45DivPack 331 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 21 ∧ Nat.testBit 0x1fffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 331 dc = pk := by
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
          have hc0_lt : c0 < 21 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 5 < 5 := by omega
          have hb_lt : c0 % 5 < 5 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 5) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 5) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 331 _ hchk.1.1.1.2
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
  have hyt_0 : sieve45CheckM1Tree 331 2546 265 true bst 0 ([(true,
      0x4b00000000002900000000000000110038002b000000000019000500050005), (true,
      0x4900830006000000000000000000790000003d00000000000100000008), (true,
      0x5800000000000000000000004c007c00510000007f005e000000110000), (true,
      0x9900000016007600a000550062000000540000003100000000003900880000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x4b00000000002900000000000000110038002b000000000019000500050005), (true,
      0x4900830006000000000000000000790000003d00000000000100000008), (true,
      0x5800000000000000000000004c007c00510000007f005e000000110000), (true,
      0x9900000016007600a000550062000000540000003100000000003900880000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 331 2546 265 true bst 64 ([(true,
      0x180000002b0000009d00030092000d0000000000000072007e009f009a0043), (true,
      0x80065005100a20031001f00000036000000000000004500000084), (true,
      0x1b008c000000000000004e0000000000230049002a00470099000000230000), (true,
      0x54007a0000000000000000000f003600760000000000000000004900300000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x180000002b0000009d00030092000d0000000000000072007e009f009a0043), (true,
      0x80065005100a20031001f00000036000000000000004500000084), (true,
      0x1b008c000000000000004e0000000000230049002a00470099000000230000), (true,
      0x54007a0000000000000000000f003600760000000000000000004900300000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 331 2546 265 true bst 128 ([(true,
      0x9007800000000000000000062000000000000000e00a200590000), (true,
      0x11006100210000006100000081000000000000000000000003000000000030), (true,
      0x5000000000003200090001000700000017000000000039), (true,
      0x900000001b007b00000014002100000000007f002600000000003c00040000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x9007800000000000000000062000000000000000e00a200590000), (true,
      0x11006100210000006100000081000000000000000000000003000000000030), (true,
      0x5000000000003200090001000700000017000000000039), (true,
      0x900000001b007b00000014002100000000007f002600000000003c00040000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 331 2546 265 true bst 192 ([(true,
      0x9200000028000000000000000000000000004000250000000000000048), (true,
      0xa30000000000000000000000670012000000110000000000a0005a00000000), (true,
      0x150000009c00410003004c00000000000000510067004c007e000000000034), (true,
      0xd0000000000110000000000a00000008600700000002a)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x9200000028000000000000000000000000004000250000000000000048), (true,
      0xa30000000000000000000000670012000000110000000000a0005a00000000), (true,
      0x150000009c00410003004c00000000000000510067004c007e000000000034), (true,
      0xd0000000000110000000000a00000008600700000002a)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 331 2546 265 true bst 256 ([(true,
      0x6b0000001000000019005c0000008a0084000000000000), (true,
      0x4100000000005000000000007000a100280000002500000036), (true,
      0x1a000000670000008a00000000000000000000002a00000023008500000008), (true,
      0x95005c00a500000000005d00070000007f00000000008e0000007b005b008c)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true, 0x6b0000001000000019005c0000008a0084000000000000),
      (true, 0x4100000000005000000000007000a100280000002500000036), (true,
      0x1a000000670000008a00000000000000000000002a00000023008500000008), (true,
      0x95005c00a500000000005d00070000007f00000000008e0000007b005b008c)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 331 2546 265 true bst 320 ([(false, 0), (false, 97), (false, 62),
      (false, 0), (false, 104), (false, 0), (false, 0), (false, 0), (false, 114), (false, 5),
      (false, 5)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(false, 0), (false, 97), (false, 62), (false, 0), (false, 104),
      (false, 0), (false, 0), (false, 0), (false, 114), (false, 5), (false, 5)]) = 11 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (2546 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 331 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x4b00000000002900000000000000110038002b000000000019000500050005), (true,
                    0x4900830006000000000000000000790000003d00000000000100000008), (true,
                    0x5800000000000000000000004c007c00510000007f005e000000110000), (true,
                    0x9900000016007600a000550062000000540000003100000000003900880000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x180000002b0000009d00030092000d0000000000000072007e009f009a0043), (true,
                    0x80065005100a20031001f00000036000000000000004500000084), (true,
                    0x1b008c000000000000004e0000000000230049002a00470099000000230000), (true,
                    0x54007a0000000000000000000f003600760000000000000000004900300000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x9007800000000000000000062000000000000000e00a200590000), (true,
                    0x11006100210000006100000081000000000000000000000003000000000030), (true,
                    0x5000000000003200090001000700000017000000000039), (true,
                    0x900000001b007b00000014002100000000007f002600000000003c00040000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x9200000028000000000000000000000000004000250000000000000048), (true,
                    0xa30000000000000000000000670012000000110000000000a0005a00000000), (true,
                    0x150000009c00410003004c00000000000000510067004c007e000000000034), (true,
                    0xd0000000000110000000000a00000008600700000002a)]) hyt_3 x y W hy hs (by omega)
                    (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true, 0x6b0000001000000019005c0000008a0084000000000000),
                    (true, 0x4100000000005000000000007000a100280000002500000036), (true,
                    0x1a000000670000008a00000000000000000000002a00000023008500000008), (true,
                    0x95005c00a500000000005d00070000007f00000000008e0000007b005b008c)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 331 2546 265 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(false, 0), (false, 97), (false, 62), (false, 0), (false,
                    104), (false, 0), (false, 0), (false, 0), (false, 114), (false, 5), (false,
                    5)]) hyt_5 x y W hy hs (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 331 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 331 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
