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
# Mordell–Weil Sieve Stage 1 Batch16 (Pillar 6)

Proves `sieve45_stage1_batch_16` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch16`). -/
theorem sieve45_stage1_batch_16 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x3fffffff ((((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 +
      m 3) % (30 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 397 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 397) ≠ 0 := by decide
  have h2 : (2 : ZMod 397) ≠ 0 := by decide
  have : Fact (Nat.Prime 397) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 397) ≠ 0) := ⟨h5⟩
  rcases hgp 397 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 397 := x.val_lt
  rcases hArith 397 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 397 h2 0
  set P1 := sieve45BasisModP 397 h2 1
  set P2 := sieve45BasisModP 397 h2 2
  set P3 := sieve45BasisModP 397 h2 3
  have hkr_0 : sieve45LinComb 397 (5906) (0) (0) (35436) = s45Zero := by decide +kernel
  have hk0 : (5906 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (35436 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 397 h2 valid toJ hM (5906) (0) (0) (35436)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 397 (0) (5906) (0) (153556) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (5906 : ℤ) • P1 + (0 : ℤ) • P2 + (153556 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 397 h2 valid toJ hM (0) (5906) (0) (153556)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 397 (0) (0) (5906) (23624) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (5906 : ℤ) • P2 + (23624 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 397 h2 valid toJ hM (0) (0) (5906) (23624)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 397 (0) (0) (0) (177180) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (177180 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 397 h2 valid toJ hM (0) (0) (0) (177180)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 397 (0) (0) (0) (5906) = s45Deg2 242 171 261 364 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 397 h2 valid toJ hM (0) (0) (0) (5906)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 242 171 261 364) := hdg_0.1
  set g0 : J45 (ZMod 397) := toJ (s45Deg2 242 171 261 364)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (5906 : ℤ) • P3 := hdg_0.2
  have hord0 : (30 : ℤ) • g0 = 0 := by
    have hlin : (30 : ℤ) • g0 = (0 : ℤ) • ((5906 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (35436 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (5906 : ℤ) • P1 + (0 : ℤ) • P2 +
        (153556 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5906 : ℤ) • P2 +
        (23624 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (177180 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ)).toNat
  have ha0_lt : a0 < 30 := by
    have hnn : 0 ≤ ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ) < (30 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 +
        m 3) (30 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (30 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (5906 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (5906 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((5906 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (35436 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (5906 : ℤ) • P1 + (0 : ℤ) • P2 + (153556 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5906 : ℤ) • P2 + (23624 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (177180 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 397 (sieve45Nsmul 397 15 (s45Deg2 242 171 261 364)) &&
      !(sieve45DivEq (sieve45Nsmul 397 15 (s45Deg2 242 171 261 364)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (15 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 397 (sieve45Nsmul 397 15 (s45Deg2 242 171 261 364)) hnz_q2_chk.1
    rcases hComb.2.2.1 397 h2 valid toJ hM 15
        (by decide) (s45Deg2 242 171 261 364) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 397 15 (s45Deg2 242 171 261 364)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 397 15 (s45Deg2 242 171 261 364)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 397 (sieve45Nsmul 397 10 (s45Deg2 242 171 261 364)) &&
      !(sieve45DivEq (sieve45Nsmul 397 10 (s45Deg2 242 171 261 364)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (10 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 397 (sieve45Nsmul 397 10 (s45Deg2 242 171 261 364)) hnz_q3_chk.1
    rcases hComb.2.2.1 397 h2 valid toJ hM 10
        (by decide) (s45Deg2 242 171 261 364) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 397 10 (s45Deg2 242 171 261 364)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 397 10 (s45Deg2 242 171 261 364)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 397 (sieve45Nsmul 397 6 (s45Deg2 242 171 261 364)) &&
      !(sieve45DivEq (sieve45Nsmul 397 6 (s45Deg2 242 171 261 364)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (6 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 397 (sieve45Nsmul 397 6 (s45Deg2 242 171 261 364)) hnz_q5_chk.1
    rcases hComb.2.2.1 397 h2 valid toJ hM 6
        (by decide) (s45Deg2 242 171 261 364) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 397 6 (s45Deg2 242 171 261 364)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 397 6 (s45Deg2 242 171 261 364)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 30 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 30 := Nat.le_of_dvd (by omega) hqd
    have hprod : 30 = 2 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((h0 | h1) | h2)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
  have hker : ∀ d0 : ℕ, d0 < 30 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 30 / Nat.gcd d0 30
    have hg_dvd : Nat.gcd d0 30 ∣ 30 := Nat.gcd_dvd_right d0 30
    have hg_lt : Nat.gcd d0 30 < 30 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 30)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 30 = 30 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 30 := dvd_trans hqd ⟨Nat.gcd d0 30, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 30 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 30 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 30 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 30) * k := by rw [hqt]; ring
        _ = 30 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (30 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 30) o0 := by
          have hpos : 0 < Nat.gcd d0 30 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 30) := by
          have hpos : 0 < Nat.gcd d0 30 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 30 * (t * (d0 / Nat.gcd d0 30)) = Nat.gcd d0 30 * (o0 * k) := by
            calc Nat.gcd d0 30 * (t * (d0 / Nat.gcd d0 30)) = t * (Nat.gcd d0 30 *
                (d0 / Nat.gcd d0 30)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 30)]
              _ = 30 * k := hk
              _ = (o0 * Nat.gcd d0 30) * k := by rw [ho_mul]
              _ = Nat.gcd d0 30 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 30
    have hr0_lt : r0 < 30 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 30
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((30 * ((t * d0) / 30) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
          by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((30 * ((t * d0) / 30) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (30 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 30 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 30
      have h1 : q * (t * d0) = 30 * (q * ((t * d0) / 30)) + q * r0 := by
        calc q * (t * d0) = q * (30 * ((t * d0) / 30) + r0) := by conv_lhs => rw [← hdiv]
          _ = 30 * (q * ((t * d0) / 30)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 30), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 15 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 15 = 30 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (15 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((30 : ℤ) • g0) +
            (15 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (15 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 15)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (15 : ℤ) = (30 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (30 : ℤ) + (15 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (15 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (15 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (15 : ℤ)) + (15 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (30 : ℤ) + (15 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 10 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 10 = 30 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (10 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((30 : ℤ) • g0) +
            (10 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (10 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 10)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (10 : ℤ) = (30 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (30 : ℤ) + (10 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (10 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (10 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (10 : ℤ)) + (10 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (30 : ℤ) + (10 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 6 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 6 = 30 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (6 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((30 : ℤ) • g0) +
            (6 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (6 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 6)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (6 : ℤ) = (30 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (30 : ℤ) + (6 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (6 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (6 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (6 : ℤ)) + (6 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (30 : ℤ) + (6 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 30 → v0 < 30 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (30 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (30 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (30 : ℤ) < (30 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 30 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (30 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (30 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (30 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (30 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 397 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 397 a2 b2 w
        match Nat.beq r.1 397 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 397 a2 b2 w).1 397 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 397 a2 b2 w).1 ≠ 397 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 397 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 397)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 397 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 242 171 261 364, 0), (s45Deg2 291 66 91 359,
      0), (s45Deg2 207 44 328 275, 210), (s45Deg2 304 238 280 208, 21), (s45Deg2 345 378 24 353,
      41)]
  have hbaby_chk : chkChain (s45Deg2 242 171 261 364) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 6 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 242 171 261 364) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 397 (s45Deg2 143 203 313 101) && sieve45DivEq (stepAdd
      (getBaby 5) (s45Deg2 242 171 261 364) 212) (s45Deg2 143 203 313 101)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 143 203 313 101) ∧ toJ (s45Deg2 143 203 313 101) =
      (6 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 5) (s45Deg2 242 171 261 364) 212 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 397 _ hstepB_chk.1
    rcases hgetBaby 5 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 5) (s45Deg2 242 171 261 364) 212 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 143 203 313 101, 0), (s45Deg2 374 56 62 244,
      0), (s45Deg2 374 56 335 153, 188), (s45Deg2 143 203 84 296, 65)]
  have hgiant_chk : chkChain (s45Deg2 143 203 313 101) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 5 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((6 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((6 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 143 203 313 101) ((6 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 11844568750 (BinaryTree.node 6369218034 (BinaryTree.node 2426101831
      (BinaryTree.node 113 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      2086496072 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2933728427 (BinaryTree.node
      2812210190 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 4643816028 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 8186500682 (BinaryTree.node 7467759199 (BinaryTree.node
      7343415732 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7644684612 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 9626307500 (BinaryTree.node 8781401154 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 10566213735 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 17560261548 (BinaryTree.node 16122197938 (BinaryTree.node 14337481887
      (BinaryTree.node 13059103704 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 15277220586
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 17258833612 (BinaryTree.node 16717245416
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 17435898013 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 22091573506 (BinaryTree.node 20259715748 (BinaryTree.node
      18534426308 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 21970058665 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 22817123060 (BinaryTree.node 22477434029 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (11844568750, 26,
      341) (BinaryTree.node (6369218034, 6, 0) (BinaryTree.node (2426101831, 28,
      290) (BinaryTree.node (113, 15, 0) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2086496072, 29,
      125) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2933728427, 9,
      229) (BinaryTree.node (2812210190, 25,
      199) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4643816028, 23,
      241) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8186500682, 14,
      243) (BinaryTree.node (7467759199, 20, 142) (BinaryTree.node (7343415732, 19,
      114) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7644684612, 27,
      143) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (9626307500, 18,
      0) (BinaryTree.node (8781401154, 8,
      202) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (10566213735, 13,
      173) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (17560261548, 11,
      230) (BinaryTree.node (16122197938, 22, 138) (BinaryTree.node (14337481887, 17,
      166) (BinaryTree.node (13059103704, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (15277220586, 12,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (17258833612, 3,
      0) (BinaryTree.node (16717245416, 16,
      57) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (17435898013, 10,
      263) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (22091573506, 5,
      0) (BinaryTree.node (20259715748, 7, 55) (BinaryTree.node (18534426308, 24,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (21970058665, 21,
      207) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (22817123060, 1,
      0) (BinaryTree.node (22477434029, 2, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 6)) (getBaby (c0 % 6)) w0
          Nat.beq pk pk' && Nat.blt c0 30 && Nat.testBit 0x3fffffff c0 &&
            sieve45DivCanonical 397 dc && Nat.beq (sieve45DivPack 397 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 30 ∧ Nat.testBit 0x3fffffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 397 dc = pk := by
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
          have hc0_lt : c0 < 30 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 6 < 5 := by omega
          have hb_lt : c0 % 6 < 6 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 6) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 6) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 397 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((6 * (c0 / 6) : ℕ) : ℤ) + ((c0 % 6 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 6
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 397 5906 159 true bst 0 ([(true,
      0x90019000000c500000004009c0000007a004700c200000019000500050005), (true,
      0x8000000058008c0000003c0000009f00a10000001c0000001600c200000000), (true,
      0xc300a5000000bd0007000000000000000000000000007800690000), (true,
      0x3f0001000000590016008c0000000000000000000c0000006e004300630029)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x90019000000c500000004009c0000007a004700c200000019000500050005), (true,
      0x8000000058008c0000003c0000009f00a10000001c0000001600c200000000), (true,
      0xc300a5000000bd0007000000000000000000000000007800690000), (true,
      0x3f0001000000590016008c0000000000000000000c0000006e004300630029)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 397 5906 159 true bst 64 ([(true,
      0x20000000100000000000a2009a00000000007900a7000000000000), (true,
      0x8500000035002a00000000009f008200b30000002b00000000000000430000), (true,
      0xc2008d00000058000000a5003f004b00000000000000620000000000c20000), (true,
      0x4d002c00ac001f006f0055003700000053001b0000000000000000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x20000000100000000000a2009a00000000007900a7000000000000), (true,
      0x8500000035002a00000000009f008200b30000002b00000000000000430000), (true,
      0xc2008d00000058000000a5003f004b00000000000000620000000000c20000), (true,
      0x4d002c00ac001f006f0055003700000053001b0000000000000000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 397 5906 159 true bst 128 ([(true,
      0x5d0000002b00000019000000000000001f008200000055000000810000), (true,
      0x9c0000004b000000ab00b5000000760081008e00c1000000740010008a00ad), (true,
      0x880000000000360027000000430000004c00c200c000000012000000000000), (true,
      0x6700af008f000000ab00b20000005600c000a000a700000059000000a30000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x5d0000002b00000019000000000000001f008200000055000000810000), (true,
      0x9c0000004b000000ab00b5000000760081008e00c1000000740010008a00ad), (true,
      0x880000000000360027000000430000004c00c200c000000012000000000000), (true,
      0x6700af008f000000ab00b20000005600c000a000a700000059000000a30000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 397 5906 159 true bst 192 ([(true,
      0x5a00470028000000000000000000a30000007600420057000000000000), (true,
      0x7a00940000002c004100800000000000400000005c0000), (true,
      0x1100c1003d00000078000000ba0080004e00a500a600000084000000c300ab), (true,
      0x2f009a0000007500900078009c000000b90000005d0000000000000000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x5a00470028000000000000000000a30000007600420057000000000000), (true,
      0x7a00940000002c004100800000000000400000005c0000), (true,
      0x1100c1003d00000078000000ba0080004e00a500a600000084000000c300ab), (true,
      0x2f009a0000007500900078009c000000b90000005d0000000000000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 397 5906 159 true bst 256 ([(true,
      0x5e00b90000006d0000008500000000007f005c0033000000000000), (true,
      0x31004e00000045009800860000005400000058006d00060000000000a70062), (true,
      0xbc0082002f004e00350000004d0025000000a300000000004c000000370000), (true,
      0xb60000003d0000007a0000001f00000085000000470000003e0000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x5e00b90000006d0000008500000000007f005c0033000000000000), (true,
      0x31004e00000045009800860000005400000058006d00060000000000a70062), (true,
      0xbc0082002f004e00350000004d0025000000a300000000004c000000370000), (true,
      0xb60000003d0000007a0000001f00000085000000470000003e0000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 397 5906 159 true bst 320 ([(true,
      0x70000000000000000002c0000007c007200ad0000000000ac007500000000), (true,
      0x35008f00bf0000000000440042000000000071004f000000c500870094000e), (true,
      0xc000bc00b700000000000000000000007f007c000100000013004c0036), (true,
      0x33009500000000004e0087000f000000b80000000000000048003a00c50037)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x70000000000000000002c0000007c007200ad0000000000ac007500000000), (true,
      0x35008f00bf0000000000440042000000000071004f000000c500870094000e), (true,
      0xc000bc00b700000000000000000000007f007c000100000013004c0036), (true,
      0x33009500000000004e0087000f000000b80000000000000048003a00c50037)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 397 5906 159 true bst 384 ([(false, 0), (false, 140), (false,
      28), (false, 35), (false, 193), (false, 102), (false, 0), (false, 0), (false, 78), (false,
      0), (false, 51), (false, 5), (false, 5)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(false, 0), (false, 140), (false, 28), (false, 35), (false,
      193), (false, 102), (false, 0), (false, 0), (false, 78), (false, 0), (false, 51), (false, 5),
      (false, 5)]) = 13 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (5906 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 397 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x90019000000c500000004009c0000007a004700c200000019000500050005), (true,
                    0x8000000058008c0000003c0000009f00a10000001c0000001600c200000000), (true,
                    0xc300a5000000bd0007000000000000000000000000007800690000), (true,
                    0x3f0001000000590016008c0000000000000000000c0000006e004300630029)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x20000000100000000000a2009a00000000007900a7000000000000), (true,
                    0x8500000035002a00000000009f008200b30000002b00000000000000430000), (true,
                    0xc2008d00000058000000a5003f004b00000000000000620000000000c20000), (true,
                    0x4d002c00ac001f006f0055003700000053001b0000000000000000)]) hyt_1 x y W hy hs
                    (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x5d0000002b00000019000000000000001f008200000055000000810000), (true,
                    0x9c0000004b000000ab00b5000000760081008e00c1000000740010008a00ad), (true,
                    0x880000000000360027000000430000004c00c200c000000012000000000000), (true,
                    0x6700af008f000000ab00b20000005600c000a000a700000059000000a30000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x5a00470028000000000000000000a30000007600420057000000000000), (true,
                    0x7a00940000002c004100800000000000400000005c0000), (true,
                    0x1100c1003d00000078000000ba0080004e00a500a600000084000000c300ab), (true,
                    0x2f009a0000007500900078009c000000b90000005d0000000000000000)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x5e00b90000006d0000008500000000007f005c0033000000000000), (true,
                    0x31004e00000045009800860000005400000058006d00060000000000a70062), (true,
                    0xbc0082002f004e00350000004d0025000000a300000000004c000000370000), (true,
                    0xb60000003d0000007a0000001f00000085000000470000003e0000)]) hyt_4 x y W hy hs
                    (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x70000000000000000002c0000007c007200ad0000000000ac007500000000), (true,
                    0x35008f00bf0000000000440042000000000071004f000000c500870094000e), (true,
                    0xc000bc00b700000000000000000000007f007c000100000013004c0036), (true,
                    0x33009500000000004e0087000f000000b80000000000000048003a00c50037)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 397 5906 159 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(false, 0), (false, 140), (false, 28), (false, 35),
                    (false, 193), (false, 102), (false, 0), (false, 0), (false, 78), (false, 0),
                    (false, 51), (false, 5), (false, 5)]) hyt_6 x y W hy hs
                      (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 397 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 397 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
