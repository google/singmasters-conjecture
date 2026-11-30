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
# Mordell–Weil Sieve Stage 1 Batch15 (Pillar 6)

Proves `sieve45_stage1_batch_15` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch15`). -/
theorem sieve45_stage1_batch_15 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x3ffffffffff ((((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 +
      m 3) % (42 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 389 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 389) ≠ 0 := by decide
  have h2 : (2 : ZMod 389) ≠ 0 := by decide
  have : Fact (Nat.Prime 389) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 389) ≠ 0) := ⟨h5⟩
  rcases hgp 389 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 389 := x.val_lt
  rcases hArith 389 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 389 h2 0
  set P1 := sieve45BasisModP 389 h2 1
  set P2 := sieve45BasisModP 389 h2 2
  set P3 := sieve45BasisModP 389 h2 3
  have hkr_0 : sieve45LinComb 389 (3538) (0) (0) (130906) = s45Zero := by decide +kernel
  have hk0 : (3538 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (130906 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 389 h2 valid toJ hM (3538) (0) (0) (130906)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 389 (0) (3538) (0) (42456) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (3538 : ℤ) • P1 + (0 : ℤ) • P2 + (42456 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 389 h2 valid toJ hM (0) (3538) (0) (42456)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 389 (0) (0) (3538) (14152) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (3538 : ℤ) • P2 + (14152 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 389 h2 valid toJ hM (0) (0) (3538) (14152)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 389 (0) (0) (0) (148596) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (148596 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 389 h2 valid toJ hM (0) (0) (0) (148596)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 389 (0) (0) (0) (3538) = s45Deg2 346 26 350 89 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 389 h2 valid toJ hM (0) (0) (0) (3538)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 346 26 350 89) := hdg_0.1
  set g0 : J45 (ZMod 389) := toJ (s45Deg2 346 26 350 89)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3538 : ℤ) • P3 := hdg_0.2
  have hord0 : (42 : ℤ) • g0 = 0 := by
    have hlin : (42 : ℤ) • g0 = (0 : ℤ) • ((3538 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (130906 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (3538 : ℤ) • P1 + (0 : ℤ) • P2 +
        (42456 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (3538 : ℤ) • P2 +
        (14152 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (148596 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ)).toNat
  have ha0_lt : a0 < 42 := by
    have hnn : 0 ≤ ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ) < (42 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 +
        m 3) (42 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (3538 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (3538 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((3538 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (130906 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (3538 : ℤ) • P1 + (0 : ℤ) • P2 + (42456 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (3538 : ℤ) • P2 + (14152 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (148596 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 389 (sieve45Nsmul 389 21 (s45Deg2 346 26 350 89)) &&
      !(sieve45DivEq (sieve45Nsmul 389 21 (s45Deg2 346 26 350 89)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (21 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 389 (sieve45Nsmul 389 21 (s45Deg2 346 26 350 89)) hnz_q2_chk.1
    rcases hComb.2.2.1 389 h2 valid toJ hM 21
        (by decide) (s45Deg2 346 26 350 89) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 389 21 (s45Deg2 346 26 350 89)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 389 21 (s45Deg2 346 26 350 89)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 389 (sieve45Nsmul 389 14 (s45Deg2 346 26 350 89)) &&
      !(sieve45DivEq (sieve45Nsmul 389 14 (s45Deg2 346 26 350 89)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (14 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 389 (sieve45Nsmul 389 14 (s45Deg2 346 26 350 89)) hnz_q3_chk.1
    rcases hComb.2.2.1 389 h2 valid toJ hM 14
        (by decide) (s45Deg2 346 26 350 89) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 389 14 (s45Deg2 346 26 350 89)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 389 14 (s45Deg2 346 26 350 89)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 389 (sieve45Nsmul 389 6 (s45Deg2 346 26 350 89)) &&
      !(sieve45DivEq (sieve45Nsmul 389 6 (s45Deg2 346 26 350 89)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (6 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 389 (sieve45Nsmul 389 6 (s45Deg2 346 26 350 89)) hnz_q7_chk.1
    rcases hComb.2.2.1 389 h2 valid toJ hM 6
        (by decide) (s45Deg2 346 26 350 89) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 389 6 (s45Deg2 346 26 350 89)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 389 6 (s45Deg2 346 26 350 89)) s45Zero = true := by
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
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 42)
              hd0))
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
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((42 * ((t * d0) / 42) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
          by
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
          have hrc : (r0 : ℤ) = (c : ℤ) * (21 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 21)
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
          have hrc : (r0 : ℤ) = (c : ℤ) * (14 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 14)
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
    | true => sieve45Add 389 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 389 a2 b2 w
        match Nat.beq r.1 389 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 389 a2 b2 w).1 389 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 389 a2 b2 w).1 ≠ 389 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 389 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 389)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 389 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 346 26 350 89, 0), (s45Deg2 276 220 301 72,
      0), (s45Deg2 249 36 365 348, 344), (s45Deg2 307 359 43 378, 348), (s45Deg2 378 12 34 357,
      196), (s45Deg2 206 216 126 162, 328)]
  have hbaby_chk : chkChain (s45Deg2 346 26 350 89) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 346 26 350 89) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 389 (s45Deg2 269 233 72 324) && sieve45DivEq (stepAdd
      (getBaby 6) (s45Deg2 346 26 350 89) 64) (s45Deg2 269 233 72 324)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 269 233 72 324) ∧ toJ (s45Deg2 269 233 72 324) = (7 : ℤ) • g0 :=
      by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 6) (s45Deg2 346 26 350 89) 64 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 389 _ hstepB_chk.1
    rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 6) (s45Deg2 346 26 350 89) 64 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 269 233 72 324, 0),
      (s45Deg2 228 178 130 250, 0), (s45Deg1 175 0, 0), (s45Deg2 228 178 259 139, 0),
      (s45Deg2 269 233 317 65, 98)]
  have hgiant_chk : chkChain (s45Deg2 269 233 72 324) giantTail s45Zero = true := by decide +kernel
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
          hchkChain (s45Deg2 269 233 72 324) ((7 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 11411400594 (BinaryTree.node 4283983367 (BinaryTree.node 2250634655
      (BinaryTree.node 700150905 (BinaryTree.node 176 (BinaryTree.node 0 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2215309777 (BinaryTree.node 1937519131
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3170121952
      (BinaryTree.node 2444189601 (BinaryTree.node 2417215908 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3874362470 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 7185711553 (BinaryTree.node 6245627448 (BinaryTree.node 5517312111
      (BinaryTree.node 5292008473 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 7032585032 (BinaryTree.node 6962466524 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 9555248776 (BinaryTree.node 8249604537 (BinaryTree.node
      8221490722 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 10561280375
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 17665224001 (BinaryTree.node
      15771665093 (BinaryTree.node 13402131238 (BinaryTree.node 12396198821 (BinaryTree.node
      11546076284 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 14735859772
      (BinaryTree.node 14707682175 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 16711593092 (BinaryTree.node 15994817014 (BinaryTree.node 15924812276
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 17440196343
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 20540024152 (BinaryTree.node 19787286246
      (BinaryTree.node 19083030896 (BinaryTree.node 18673399899 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 20513127569 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 21019702515 (BinaryTree.node 20742145091 (BinaryTree.node 20706651741
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 22257340565
      (BinaryTree.nil) (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (11411400594, 16,
      194) (BinaryTree.node (4283983367, 2, 0) (BinaryTree.node (2250634655, 22,
      0) (BinaryTree.node (700150905, 38, 270) (BinaryTree.node (176, 21, 0) (BinaryTree.node (0,
      0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2215309777, 12,
      236) (BinaryTree.node (1937519131, 37,
      294) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3170121952, 33,
      172) (BinaryTree.node (2444189601, 25, 0) (BinaryTree.node (2417215908, 39,
      28) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3874362470, 35,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7185711553, 23,
      0) (BinaryTree.node (6245627448, 15, 76) (BinaryTree.node (5517312111, 29,
      219) (BinaryTree.node (5292008473, 1,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7032585032, 8,
      200) (BinaryTree.node (6962466524, 24,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (9555248776, 6,
      0) (BinaryTree.node (8249604537, 31, 289) (BinaryTree.node (8221490722, 28,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (10561280375, 32,
      337) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (17665224001, 41,
      320) (BinaryTree.node (15771665093, 19, 150) (BinaryTree.node (13402131238, 36,
      361) (BinaryTree.node (12396198821, 10, 327) (BinaryTree.node (11546076284, 26,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (14735859772, 14,
      0) (BinaryTree.node (14707682175, 11,
      277) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (16711593092, 27,
      0) (BinaryTree.node (15994817014, 18, 149) (BinaryTree.node (15924812276, 34,
      7) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (17440196343, 13,
      305) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (20540024152, 3,
      0) (BinaryTree.node (19787286246, 9, 303) (BinaryTree.node (19083030896, 7,
      0) (BinaryTree.node (18673399899, 40,
      275) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (20513127569, 17,
      192) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (21019702515, 5,
      0) (BinaryTree.node (20742145091, 30, 188) (BinaryTree.node (20706651741, 20,
      326) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (22257340565, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 7)) (getBaby (c0 % 7)) w0
          Nat.beq pk pk' && Nat.blt c0 42 && Nat.testBit 0x3ffffffffff c0 &&
            sieve45DivCanonical 389 dc && Nat.beq (sieve45DivPack 389 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 42 ∧ Nat.testBit 0x3ffffffffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 389 dc = pk := by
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
          have hne := hComb.2.1 389 _ hchk.1.1.1.2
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
  have hyt_0 : sieve45CheckM1Tree 389 3538 78 true bst 0 ([(true,
      0xb10000000000b9000000100000002b0072002e000000000019000500050005), (true,
      0x1c0000000000000000002b000000b500000000008e00000000006200000000), (true,
      0x700000000000000000000000150000000000af00be0000), (true,
      0x5600000014004200ab0070008d0000002500a900af00000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0xb10000000000b9000000100000002b0072002e000000000019000500050005), (true,
      0x1c0000000000000000002b000000b500000000008e00000000006200000000), (true,
      0x700000000000000000000000150000000000af00be0000), (true,
      0x5600000014004200ab0070008d0000002500a900af00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 389 3538 78 true bst 64 ([(true,
      0x67000000730000006c00000086003300000000000000b90000000000000000), (true,
      0x37007800120000007800000063000000a50000000000700093007f00a40035), (true,
      0x9c000000000000009d00000000000000280000000000650040000000000073), (true,
      0x610000000000000000009500bd006f00c1000000000000000000920000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x67000000730000006c00000086003300000000000000b90000000000000000), (true,
      0x37007800120000007800000063000000a50000000000700093007f00a40035), (true,
      0x9c000000000000009d00000000000000280000000000650040000000000073), (true,
      0x610000000000000000009500bd006f00c1000000000000000000920000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 389 3538 78 true bst 128 ([(true,
      0x9800000062000000ad0000001900790000008400000000003a006700000000), (true,
      0x7e006900090000006600ab0039000000230000000600000000000000000000), (true,
      0x370000000000110096000000000000009600ad00000000), (true,
      0x2b000300510033000000000000000000a90076003300000068008d)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x9800000062000000ad0000001900790000008400000000003a006700000000), (true,
      0x7e006900090000006600ab0039000000230000000600000000000000000000), (true,
      0x370000000000110096000000000000009600ad00000000), (true,
      0x2b000300510033000000000000000000a90076003300000068008d)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 389 3538 78 true bst 192 ([(true,
      0x460041004e00a00000007a006e000000000000000000000000005000710000), (true,
      0x41005b008c00000000003900b9000000410000000000000017000000000064), (true,
      0x4f00370047000000940000000000000000003b0075005b00000043), (true,
      0xa100000000000000750091002e002600000000008700000000007c0000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x460041004e00a00000007a006e000000000000000000000000005000710000), (true,
      0x41005b008c00000000003900b9000000410000000000000017000000000064), (true,
      0x4f00370047000000940000000000000000003b0075005b00000043), (true,
      0xa100000000000000750091002e002600000000008700000000007c0000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 389 3538 78 true bst 256 ([(true,
      0xa300000081007b000000000000000000000086000000180000002b), (true,
      0x9001c000000ae00380000007b009d0025008f000000240000000000000017), (true,
      0xa400140000002b000000a0000000000039000000140000000000000000), (true,
      0x7700bf00000000007b00000025000000000000005800a50000000f003e0026)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xa300000081007b000000000000000000000086000000180000002b), (true,
      0x9001c000000ae00380000007b009d0025008f000000240000000000000017), (true,
      0xa400140000002b000000a0000000000039000000140000000000000000), (true,
      0x7700bf00000000007b00000025000000000000005800a50000000f003e0026)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 389 3538 78 true bst 320 ([(true,
      0x3e0047000000000000008300a0001e000000000000002a002600000000), (true,
      0x490000006600950057003e006d001e003f00a000bf00670000006400000000), (true,
      0x630000002700000000000000a2006d00720028006b00480000001700a20000), (true,
      0x62000000000000001f00000000006100000074004e0000002e006b000000aa)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x3e0047000000000000008300a0001e000000000000002a002600000000), (true,
      0x490000006600950057003e006d001e003f00a000bf00670000006400000000), (true,
      0x630000002700000000000000a2006d00720028006b00480000001700a20000), (true,
      0x62000000000000001f00000000006100000074004e0000002e006b000000aa)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 389 3538 78 true bst 384 ([(false, 111), (false, 160), (false,
      0), (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(false, 111), (false, 160), (false, 0), (false, 5), (false,
      5)]) = 5 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (3538 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 389 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0xb10000000000b9000000100000002b0072002e000000000019000500050005), (true,
                    0x1c0000000000000000002b000000b500000000008e00000000006200000000), (true,
                    0x700000000000000000000000150000000000af00be0000), (true,
                    0x5600000014004200ab0070008d0000002500a900af00000000)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x67000000730000006c00000086003300000000000000b90000000000000000), (true,
                    0x37007800120000007800000063000000a50000000000700093007f00a40035), (true,
                    0x9c000000000000009d00000000000000280000000000650040000000000073), (true,
                    0x610000000000000000009500bd006f00c1000000000000000000920000)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x9800000062000000ad0000001900790000008400000000003a006700000000), (true,
                    0x7e006900090000006600ab0039000000230000000600000000000000000000), (true,
                    0x370000000000110096000000000000009600ad00000000), (true,
                    0x2b000300510033000000000000000000a90076003300000068008d)]) hyt_2 x y W hy hs
                    (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x460041004e00a00000007a006e000000000000000000000000005000710000), (true,
                    0x41005b008c00000000003900b9000000410000000000000017000000000064), (true,
                    0x4f00370047000000940000000000000000003b0075005b00000043), (true,
                    0xa100000000000000750091002e002600000000008700000000007c0000)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0xa300000081007b000000000000000000000086000000180000002b), (true,
                    0x9001c000000ae00380000007b009d0025008f000000240000000000000017), (true,
                    0xa400140000002b000000a0000000000039000000140000000000000000), (true,
                    0x7700bf00000000007b00000025000000000000005800a50000000f003e0026)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x3e0047000000000000008300a0001e000000000000002a002600000000), (true,
                    0x490000006600950057003e006d001e003f00a000bf00670000006400000000), (true,
                    0x630000002700000000000000a2006d00720028006b00480000001700a20000), (true,
                    0x62000000000000001f00000000006100000074004e0000002e006b000000aa)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 389 3538 78 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(false, 111), (false, 160), (false, 0), (false, 5),
                    (false, 5)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 389 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 389 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
