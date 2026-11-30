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
# Mordell–Weil Sieve Stage 1 Batch35 (Pillar 6)

Proves `sieve45_stage1_batch_35` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch35`). -/
theorem sieve45_stage1_batch_35 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1103) [Fact (Nat.Prime 1103)] [Fact ((5 : ZMod 1103) ≠ 0)]
    (h2 : (2 : ZMod 1103) ≠ 0)
    (x y W : ZMod 1103)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1103)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1103)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1103 h2 0 + m 1 • sieve45BasisModP 1103 h2 1 +
      m 2 • sieve45BasisModP 1103 h2 2 + m 3 • sieve45BasisModP 1103 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1103)⁻¹ * y + 5)
    (hlo : 368 ≤ x.val) (hhi : x.val < 736) :
    Nat.testBit
      0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat) = true :=
  by
  rcases hArith 1103 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1103 h2 0
  set P1 := sieve45BasisModP 1103 h2 1
  set P2 := sieve45BasisModP 1103 h2 2
  set P3 := sieve45BasisModP 1103 h2 3
  have hkr_0 : sieve45LinComb 1103 (1937) (0) (0) (707005) = s45Zero := by decide +kernel
  have hk0 : (1937 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (707005 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1103 h2 valid toJ hM (1937) (0) (0) (707005)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1103 (0) (1937) (0) (960752) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (1937 : ℤ) • P1 + (0 : ℤ) • P2 + (960752 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1103 h2 valid toJ hM (0) (1937) (0) (960752)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1103 (0) (0) (1937) (703131) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (1937 : ℤ) • P2 + (703131 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1103 h2 valid toJ hM (0) (0) (1937) (703131)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1103 (0) (0) (0) (1220310) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1220310 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1103 h2 valid toJ hM (0) (0) (0) (1220310)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1103 (0) (0) (0) (1937) = s45Deg2 484 1029 363 794 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1103 h2 valid toJ hM (0) (0) (0) (1937)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 484 1029 363 794) := hdg_0.1
  set g0 : J45 (ZMod 1103) := toJ (s45Deg2 484 1029 363 794)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1937 : ℤ) • P3 := hdg_0.2
  have hord0 : (630 : ℤ) • g0 = 0 := by
    have hlin : (630 : ℤ) • g0 = (0 : ℤ) • ((1937 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (707005 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (1937 : ℤ) • P1 + (0 : ℤ) • P2 +
        (960752 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1937 : ℤ) • P2 +
        (703131 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1220310 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat
  have ha0_lt : a0 < 630 := by
    have hnn : 0 ≤ ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ) <
        (630 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 +
        m 3) % (630 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 +
        m 3) (630 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (630 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (1937 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (1937 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((1937 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (707005 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (1937 : ℤ) • P1 + (0 : ℤ) • P2 + (960752 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1937 : ℤ) • P2 + (703131 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1220310 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1103 (sieve45Nsmul 1103 315 (s45Deg2 484 1029 363 794)) &&
      !(sieve45DivEq (sieve45Nsmul 1103 315 (s45Deg2 484 1029 363 794)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (315 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1103 (sieve45Nsmul 1103 315 (s45Deg2 484 1029 363 794)) hnz_q2_chk.1
    rcases hComb.2.2.1 1103 h2 valid toJ hM 315
        (by decide) (s45Deg2 484 1029 363 794) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1103 315 (s45Deg2 484 1029 363 794)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1103 315 (s45Deg2 484 1029 363 794)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 1103 (sieve45Nsmul 1103 210 (s45Deg2 484 1029 363 794)) &&
      !(sieve45DivEq (sieve45Nsmul 1103 210 (s45Deg2 484 1029 363 794)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (210 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1103 (sieve45Nsmul 1103 210 (s45Deg2 484 1029 363 794)) hnz_q3_chk.1
    rcases hComb.2.2.1 1103 h2 valid toJ hM 210
        (by decide) (s45Deg2 484 1029 363 794) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1103 210 (s45Deg2 484 1029 363 794)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1103 210 (s45Deg2 484 1029 363 794)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 1103 (sieve45Nsmul 1103 126 (s45Deg2 484 1029 363 794)) &&
      !(sieve45DivEq (sieve45Nsmul 1103 126 (s45Deg2 484 1029 363 794)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (126 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 1103 (sieve45Nsmul 1103 126 (s45Deg2 484 1029 363 794)) hnz_q5_chk.1
    rcases hComb.2.2.1 1103 h2 valid toJ hM 126
        (by decide) (s45Deg2 484 1029 363 794) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1103 126 (s45Deg2 484 1029 363 794)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1103 126 (s45Deg2 484 1029 363 794)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 1103 (sieve45Nsmul 1103 90 (s45Deg2 484 1029 363 794)) &&
      !(sieve45DivEq (sieve45Nsmul 1103 90 (s45Deg2 484 1029 363 794)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (90 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 1103 (sieve45Nsmul 1103 90 (s45Deg2 484 1029 363 794)) hnz_q7_chk.1
    rcases hComb.2.2.1 1103 h2 valid toJ hM 90
        (by decide) (s45Deg2 484 1029 363 794) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1103 90 (s45Deg2 484 1029 363 794)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1103 90 (s45Deg2 484 1029 363 794)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 630 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 630 := Nat.le_of_dvd (by omega) hqd
    have hprod : 630 = 2 * 3 * 3 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 : ℕ, d0 < 630 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 630 / Nat.gcd d0 630
    have hg_dvd : Nat.gcd d0 630 ∣ 630 := Nat.gcd_dvd_right d0 630
    have hg_lt : Nat.gcd d0 630 < 630 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 630)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 630 = 630 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 630 := dvd_trans hqd ⟨Nat.gcd d0 630, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 630 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 630 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 630 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 630) * k := by rw [hqt]; ring
        _ = 630 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (630 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 630) o0 := by
          have hpos : 0 < Nat.gcd d0 630 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 630) := by
          have hpos : 0 < Nat.gcd d0 630 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 630 * (t * (d0 / Nat.gcd d0 630)) = Nat.gcd d0 630 * (o0 * k) := by
            calc Nat.gcd d0 630 * (t * (d0 / Nat.gcd d0 630)) = t * (Nat.gcd d0 630 *
                (d0 / Nat.gcd d0 630)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 630)]
              _ = 630 * k := hk
              _ = (o0 * Nat.gcd d0 630) * k := by rw [ho_mul]
              _ = Nat.gcd d0 630 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 630
    have hr0_lt : r0 < 630 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 630
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((630 * ((t * d0) / 630) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((630 * ((t * d0) / 630) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (630 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 630 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 630
      have h1 : q * (t * d0) = 630 * (q * ((t * d0) / 630)) + q * r0 := by
        calc q * (t * d0) = q * (630 * ((t * d0) / 630) + r0) := by conv_lhs => rw [← hdiv]
          _ = 630 * (q * ((t * d0) / 630)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 630), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl | rfl
    · have hdvd_sq : 315 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 315 = 630 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (315 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((630 : ℤ) • g0) +
            (315 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (315 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 315)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (315 : ℤ) = (630 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (630 : ℤ) + (315 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (315 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (315 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (315 : ℤ)) + (315 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (630 : ℤ) + (315 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 210 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 210 = 630 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (210 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((630 : ℤ) • g0) +
            (210 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (210 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 210)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (210 : ℤ) = (630 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (630 : ℤ) + (210 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (210 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (210 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (210 : ℤ)) + (210 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (630 : ℤ) + (210 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 126 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 126 = 630 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (126 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((630 : ℤ) • g0) +
            (126 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (126 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 126)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (126 : ℤ) = (630 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (630 : ℤ) + (126 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (126 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (126 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (126 : ℤ)) + (126 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (630 : ℤ) + (126 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hdvd_sq : 90 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 90 = 630 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (90 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((630 : ℤ) • g0) +
            (90 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (90 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 90)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (90 : ℤ) = (630 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (630 : ℤ) + (90 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (90 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (90 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (90 : ℤ)) + (90 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (630 : ℤ) + (90 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 630 → v0 < 630 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (630 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (630 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (630 : ℤ) < (630 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 630 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (630 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (630 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (630 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (630 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 1103 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 1103 a2 b2 w
        match Nat.beq r.1 1103 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 1103 a2 b2 w).1 1103 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 1103 a2 b2 w).1 ≠ 1103 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1103 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1103)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1103 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 484 1029 363 794, 0),
      (s45Deg2 1000 99 311 806, 0), (s45Deg2 1053 797 444 668, 131), (s45Deg2 137 1062 889 232,
      244), (s45Deg2 89 1003 741 552, 694), (s45Deg2 703 27 816 277, 1022),
      (s45Deg2 600 107 847 647, 540), (s45Deg2 459 405 66 731, 211), (s45Deg2 285 747 601 92, 757),
      (s45Deg2 969 793 89 631, 312), (s45Deg2 916 1035 699 325, 784), (s45Deg2 510 183 252 589,
      22), (s45Deg2 49 364 986 487, 533), (s45Deg2 656 73 479 51, 818), (s45Deg2 19 977 313 879,
      876), (s45Deg2 514 442 951 775, 752), (s45Deg2 315 464 545 1064, 754),
      (s45Deg2 160 492 143 979, 640), (s45Deg2 62 496 1027 45, 26), (s45Deg2 637 1014 297 773,
      273), (s45Deg2 306 792 849 225, 393), (s45Deg2 222 978 863 492, 693),
      (s45Deg2 1015 897 902 651, 47), (s45Deg2 220 624 722 775, 873), (s45Deg2 661 359 701 186,
      533)]
  have hbaby_chk : chkChain (s45Deg2 484 1029 363 794) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 26 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 484 1029 363 794) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1103 (s45Deg2 434 725 775 685) && sieve45DivEq (stepAdd
      (getBaby 25) (s45Deg2 484 1029 363 794) 1001) (s45Deg2 434 725 775 685)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 434 725 775 685) ∧ toJ (s45Deg2 434 725 775 685) =
      (26 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 25) (s45Deg2 484 1029 363 794) 1001 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1103 _ hstepB_chk.1
    rcases hgetBaby 25 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 25) (s45Deg2 484 1029 363 794) 1001 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 434 725 775 685, 0),
      (s45Deg2 903 525 295 667, 0), (s45Deg2 605 100 422 816, 731), (s45Deg2 1038 796 18 804, 339),
      (s45Deg2 917 378 128 788, 1063), (s45Deg2 1081 250 661 709, 730), (s45Deg2 136 519 510 950,
      125), (s45Deg2 921 688 718 831, 606), (s45Deg2 102 923 394 569, 1050),
      (s45Deg2 253 470 1071 173, 408), (s45Deg2 110 1077 47 737, 985), (s45Deg2 909 514 934 145,
      823), (s45Deg2 184 625 352 301, 1062), (s45Deg2 198 107 967 1059, 658),
      (s45Deg2 785 896 90 754, 879), (s45Deg2 285 934 48 770, 509), (s45Deg2 280 403 686 95, 477),
      (s45Deg2 400 338 306 197, 445), (s45Deg2 323 449 843 112, 1072), (s45Deg2 41 1042 468 365,
      372), (s45Deg2 357 249 1073 684, 10), (s45Deg2 1013 412 904 863, 266),
      (s45Deg2 1055 238 1008 734, 901), (s45Deg2 703 27 287 826, 1043)]
  have hgiant_chk : chkChain (s45Deg2 434 725 775 685) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 25 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((26 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((26 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 434 725 775 685) ((26 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 660088848705 (BinaryTree.node 371244472065 (BinaryTree.node 229976198439
      (BinaryTree.node 148307162509 (BinaryTree.node 124189837729 (BinaryTree.node 69021959573
      (BinaryTree.node 31066935808 (BinaryTree.node 21855604154 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 102203261126 (BinaryTree.node 89728580060 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 143015490394 (BinaryTree.node
      138882427882 (BinaryTree.node 131890608711 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 147379194035 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 175426960328 (BinaryTree.node 154700102087 (BinaryTree.node 151322322991
      (BinaryTree.node 150209286547 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 167567750234 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      220195328822 (BinaryTree.node 214637629368 (BinaryTree.node 194744321924 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 226602351520 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 266808380271 (BinaryTree.node 253414504100
      (BinaryTree.node 246490675420 (BinaryTree.node 243776405011 (BinaryTree.node 236355880358
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 250451525379
      (BinaryTree.node 246560431048 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 265900464535 (BinaryTree.node 258531980586 (BinaryTree.node 258303492113
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 265949331186
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 329692614570 (BinaryTree.node
      323310363958 (BinaryTree.node 322304511730 (BinaryTree.node 290983659361 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 329469528219 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 354236565696 (BinaryTree.node 347745971710
      (BinaryTree.node 339381877189 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 361423704189 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      536993326963 (BinaryTree.node 465425263742 (BinaryTree.node 415555838384 (BinaryTree.node
      395461052496 (BinaryTree.node 380009121755 (BinaryTree.node 372705764417 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 406738197163 (BinaryTree.node
      399515040054 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      440336299674 (BinaryTree.node 432417530276 (BinaryTree.node 419469237571 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 443816432453 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 498611355563 (BinaryTree.node 492429763837
      (BinaryTree.node 490372439344 (BinaryTree.node 470981785917 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 498586457352 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 529255607057 (BinaryTree.node 506029963611 (BinaryTree.node 500054495778
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 535047320276
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 605911298183 (BinaryTree.node
      560859368079 (BinaryTree.node 554815625844 (BinaryTree.node 540428380676 (BinaryTree.node
      537914410099 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      560686193732 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 592846733822
      (BinaryTree.node 572510978956 (BinaryTree.node 562302355497 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 594539432576 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 641077211236 (BinaryTree.node 625622829012 (BinaryTree.node 620660021471
      (BinaryTree.node 608433290182 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 637992366186 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      655426536075 (BinaryTree.node 654716101674 (BinaryTree.node 644654699490 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 657461837828 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 1081966992168 (BinaryTree.node 908971497560
      (BinaryTree.node 821394169579 (BinaryTree.node 735750019573 (BinaryTree.node 701980478675
      (BinaryTree.node 690783492906 (BinaryTree.node 673388000368 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 733029120747 (BinaryTree.node 722145986684 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 808095815284 (BinaryTree.node
      779502804155 (BinaryTree.node 745733513027 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 820207234923 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 846861718196 (BinaryTree.node 836827823912 (BinaryTree.node 826766513236
      (BinaryTree.node 826055948325 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 843489792376 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      885716114826 (BinaryTree.node 869253866423 (BinaryTree.node 863147074574 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 888636013556 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 973242812595 (BinaryTree.node 941055291158
      (BinaryTree.node 919180006339 (BinaryTree.node 916478216782 (BinaryTree.node 915028951113
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 920797591296
      (BinaryTree.node 920159901689 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 952226758433 (BinaryTree.node 946436353972 (BinaryTree.node 943568348969
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 968958536452
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1037667617533 (BinaryTree.node
      982872835141 (BinaryTree.node 981427745590 (BinaryTree.node 975453679825 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1008926686264 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1065928244386 (BinaryTree.node 1062013981267
      (BinaryTree.node 1041146488234 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1074744134011 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      1234992787574 (BinaryTree.node 1190500556037 (BinaryTree.node 1158171791938 (BinaryTree.node
      1101472858063 (BinaryTree.node 1095521233745 (BinaryTree.node 1090551596292 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1151789380922 (BinaryTree.node
      1106029696516 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1182776571128 (BinaryTree.node 1172697064759 (BinaryTree.node 1159178210996 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1186410974669 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1223179057487 (BinaryTree.node 1216750499859
      (BinaryTree.node 1215583016717 (BinaryTree.node 1201933480070 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1222950100976 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1231909227212 (BinaryTree.node 1231031079725
      (BinaryTree.node 1228069172616 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1234921416558 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      1334103410559 (BinaryTree.node 1306055769080 (BinaryTree.node 1261286581610 (BinaryTree.node
      1254880278320 (BinaryTree.node 1237707026523 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1266846255198 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1331273838003 (BinaryTree.node 1330160479977 (BinaryTree.node 1313915147266
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1333174833699
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1392969684522 (BinaryTree.node
      1370105037927 (BinaryTree.node 1361912532608 (BinaryTree.node 1357293622551 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1391753264732 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1459627087828 (BinaryTree.node 1420883557391
      (BinaryTree.node 1393095456510 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1464387577992 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (660088848705, 317,
      261) (BinaryTree.node (371244472065, 353, 923) (BinaryTree.node (229976198439, 580,
      217) (BinaryTree.node (148307162509, 119, 816) (BinaryTree.node (124189837729, 9,
      0) (BinaryTree.node (69021959573, 14, 0) (BinaryTree.node (31066935808, 80,
      93) (BinaryTree.node (21855604154, 161,
      118) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (102203261126,
      402, 921) (BinaryTree.node (89728580060, 465,
      877) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (143015490394,
      196, 368) (BinaryTree.node (138882427882, 421, 540) (BinaryTree.node (131890608711, 146,
      846) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (147379194035,
      523, 553) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (175426960328, 311,
      327) (BinaryTree.node (154700102087, 368, 1024) (BinaryTree.node (151322322991, 494,
      0) (BinaryTree.node (150209286547, 379,
      455) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (167567750234,
      612, 278) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (220195328822, 93,
      141) (BinaryTree.node (214637629368, 114, 356) (BinaryTree.node (194744321924, 189,
      398) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (226602351520,
      233, 99) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (266808380271, 432,
      560) (BinaryTree.node (253414504100, 171, 543) (BinaryTree.node (246490675420, 82,
      470) (BinaryTree.node (243776405011, 225, 3) (BinaryTree.node (236355880358, 375,
      924) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (250451525379, 25,
      0) (BinaryTree.node (246560431048, 305,
      292) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (265900464535,
      457, 69) (BinaryTree.node (258531980586, 308, 933) (BinaryTree.node (258303492113, 450,
      859) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (265949331186,
      492, 569) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (329692614570, 467,
      736) (BinaryTree.node (323310363958, 529, 816) (BinaryTree.node (322304511730, 58,
      717) (BinaryTree.node (290983659361, 275,
      1050) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (329469528219,
      518, 231) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (354236565696, 483,
      549) (BinaryTree.node (347745971710, 61, 171) (BinaryTree.node (339381877189, 284,
      28) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (361423704189, 567,
      340) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (536993326963, 56,
      732) (BinaryTree.node (465425263742, 461, 641) (BinaryTree.node (415555838384, 629,
      339) (BinaryTree.node (395461052496, 454, 727) (BinaryTree.node (380009121755, 367,
      893) (BinaryTree.node (372705764417, 6,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (406738197163, 562,
      965) (BinaryTree.node (399515040054, 628,
      256) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (440336299674,
      614, 697) (BinaryTree.node (432417530276, 327, 58) (BinaryTree.node (419469237571, 221,
      321) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (443816432453,
      610, 104) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (498611355563, 365,
      582) (BinaryTree.node (492429763837, 344, 205) (BinaryTree.node (490372439344, 520,
      0) (BinaryTree.node (470981785917, 358,
      1089) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (498586457352,
      203, 807) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (529255607057, 474,
      183) (BinaryTree.node (506029963611, 126, 340) (BinaryTree.node (500054495778, 210,
      10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (535047320276, 554,
      35) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (605911298183, 487,
      434) (BinaryTree.node (560859368079, 86, 596) (BinaryTree.node (554815625844, 602,
      242) (BinaryTree.node (540428380676, 166, 145) (BinaryTree.node (537914410099, 513,
      43) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (560686193732, 158,
      244) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (592846733822, 401,
      390) (BinaryTree.node (572510978956, 328, 537) (BinaryTree.node (562302355497, 84,
      336) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (594539432576,
      589, 1004) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (641077211236, 584,
      1097) (BinaryTree.node (625622829012, 471, 438) (BinaryTree.node (620660021471, 475,
      321) (BinaryTree.node (608433290182, 549,
      807) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (637992366186, 94,
      1082) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (655426536075, 164,
      1088) (BinaryTree.node (654716101674, 13, 0) (BinaryTree.node (644654699490, 414,
      985) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (657461837828,
      525, 178) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (1081966992168, 2,
      0) (BinaryTree.node (908971497560, 302, 343) (BinaryTree.node (821394169579, 313,
      365) (BinaryTree.node (735750019573, 596, 954) (BinaryTree.node (701980478675, 403,
      466) (BinaryTree.node (690783492906, 618, 152) (BinaryTree.node (673388000368, 281,
      674) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (733029120747,
      153, 887) (BinaryTree.node (722145986684, 252,
      145) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (808095815284,
      349, 519) (BinaryTree.node (779502804155, 227, 314) (BinaryTree.node (745733513027, 34,
      369) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (820207234923,
      608, 336) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (846861718196, 10,
      0) (BinaryTree.node (836827823912, 216, 178) (BinaryTree.node (826766513236, 617,
      274) (BinaryTree.node (826055948325, 466,
      768) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (843489792376,
      536, 333) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (885716114826, 510,
      169) (BinaryTree.node (869253866423, 7, 0) (BinaryTree.node (863147074574, 376,
      624) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (888636013556,
      229, 327) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (973242812595, 301,
      1048) (BinaryTree.node (941055291158, 464, 891) (BinaryTree.node (919180006339, 546,
      0) (BinaryTree.node (916478216782, 493, 1017) (BinaryTree.node (915028951113, 106,
      760) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (920797591296,
      472, 526) (BinaryTree.node (920159901689, 26,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (952226758433, 156,
      0) (BinaryTree.node (946436353972, 76, 307) (BinaryTree.node (943568348969, 117,
      35) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (968958536452, 207,
      730) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1037667617533, 20,
      0) (BinaryTree.node (982872835141, 265, 695) (BinaryTree.node (981427745590, 420,
      434) (BinaryTree.node (975453679825, 504,
      117) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1008926686264,
      361, 747) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1065928244386, 1,
      0) (BinaryTree.node (1062013981267, 409, 1044) (BinaryTree.node (1041146488234, 16,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1074744134011, 68,
      292) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (1234992787574, 548,
      277) (BinaryTree.node (1190500556037, 355, 972) (BinaryTree.node (1158171791938, 101,
      147) (BinaryTree.node (1101472858063, 263, 1012) (BinaryTree.node (1095521233745, 78,
      0) (BinaryTree.node (1090551596292, 530,
      771) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1151789380922,
      163, 307) (BinaryTree.node (1106029696516, 388,
      122) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1182776571128,
      140, 774) (BinaryTree.node (1172697064759, 531, 565) (BinaryTree.node (1159178210996, 572,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1186410974669, 79,
      1055) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1223179057487, 180,
      496) (BinaryTree.node (1216750499859, 162, 577) (BinaryTree.node (1215583016717, 173,
      285) (BinaryTree.node (1201933480070, 429,
      682) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1222950100976,
      322, 319) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1231909227212, 332,
      641) (BinaryTree.node (1231031079725, 605, 926) (BinaryTree.node (1228069172616, 459,
      756) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1234921416558,
      325, 279) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1334103410559, 107,
      968) (BinaryTree.node (1306055769080, 319, 518) (BinaryTree.node (1261286581610, 537,
      986) (BinaryTree.node (1254880278320, 397, 24) (BinaryTree.node (1237707026523, 405,
      76) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1266846255198,
      516, 460) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1331273838003, 251,
      739) (BinaryTree.node (1330160479977, 136, 394) (BinaryTree.node (1313915147266, 18,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1333174833699, 511,
      546) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1392969684522, 309,
      705) (BinaryTree.node (1370105037927, 57, 521) (BinaryTree.node (1361912532608, 440,
      167) (BinaryTree.node (1357293622551, 621,
      328) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1391753264732,
      165, 517) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1459627087828, 469,
      365) (BinaryTree.node (1420883557391, 512, 514) (BinaryTree.node (1393095456510, 177,
      130) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1464387577992,
      47, 1058) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 26)) (getBaby (c0 % 26)) w0
          Nat.beq pk pk' && Nat.blt c0 630 && Nat.testBit
            0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee c0 &&
            sieve45DivCanonical 1103 dc && Nat.beq (sieve45DivPack 1103 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        630 ∧ Nat.testBit
        0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1103 dc = pk := by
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
          have hc0_lt : c0 < 630 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 26 < 25 := by omega
          have hb_lt : c0 % 26 < 26 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 26) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 26) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1103 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((26 * (c0 / 26) : ℕ) : ℤ) + ((c0 % 26 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 26
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 1103 1937 662 true bst 368 ([(true,
      0x7e000001e401ec011a0000017600000016000000000000000001e500000000), (true,
      0x9b00fb005101240000017701db0000020601b60178000000000000), (true,
      0x19c00000205007100030102000001ee01a701cc01bd00fd0000004f0127), (true,
      0x18300e601af015b0000000001630000005701de00fb00af00000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x7e000001e401ec011a0000017600000016000000000000000001e500000000), (true,
      0x9b00fb005101240000017701db0000020601b60178000000000000), (true,
      0x19c00000205007100030102000001ee01a701cc01bd00fd0000004f0127), (true,
      0x18300e601af015b0000000001630000005701de00fb00af00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1103 1937 662 true bst 432 ([(true,
      0x6801e4019b000000000000000001b5000e0000000000000000017b000000a7), (true,
      0xe90000007401dd001b0142000001e4020600b2005c00280000005c0000), (true,
      0xfa000000000000009b0000001f000000000000021000000000009900000000), (true,
      0x1da000001a7008f00000000000000160038000001e201130000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x6801e4019b000000000000000001b5000e0000000000000000017b000000a7), (true,
      0xe90000007401dd001b0142000001e4020600b2005c00280000005c0000), (true,
      0xfa000000000000009b0000001f000000000000021000000000009900000000), (true,
      0x1da000001a7008f00000000000000160038000001e201130000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1103 1937 662 true bst 496 ([(true,
      0x189000001fc000000930000000000db00000000000000f100a4), (true,
      0x1cd0139001700940000000000dc000001c4000001cd00000225000000000000), (true,
      0x1a400000000007e01c500cb0052016c000001d9000000b3017400000000), (true,
      0x198000000c50000000000000215003e0147000000490000000001360000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true, 0x189000001fc000000930000000000db00000000000000f100a4),
      (true, 0x1cd0139001700940000000000dc000001c4000001cd00000225000000000000), (true,
      0x1a400000000007e01c500cb0052016c000001d9000000b3017400000000), (true,
      0x198000000c50000000000000215003e0147000000490000000001360000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1103 1937 662 true bst 560 ([(true,
      0x1ac00000000000000000000000000000042000000000000014f005900fb0000), (true,
      0x1e0021c000c00000000015b0064017e006a00000000021c), (true,
      0x1b0000020d000000ad01130000000001a601f2000000560000020200000000), (true,
      0xdb0100000000000000008600d6016300000000008c021d0184016b007e)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1ac00000000000000000000000000000042000000000000014f005900fb0000), (true,
      0x1e0021c000c00000000015b0064017e006a00000000021c), (true,
      0x1b0000020d000000ad01130000000001a601f2000000560000020200000000), (true,
      0xdb0100000000000000008600d6016300000000008c021d0184016b007e)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1103 1937 662 true bst 624 ([(true,
      0x7100a300000000016f006101780000003c00000000000c0000), (true,
      0x214000001b901700200000000bc00a400000167000000000000), (true,
      0xf800000000002c000001b00000000000000096000001110000012702000000), (true,
      0x20a00dd01a400e10000002600000000000000dc021300df001100cb0000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true, 0x7100a300000000016f006101780000003c00000000000c0000),
      (true, 0x214000001b901700200000000bc00a400000167000000000000), (true,
      0xf800000000002c000001b00000000000000096000001110000012702000000), (true,
      0x20a00dd01a400e10000002600000000000000dc021300df001100cb0000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1103 1937 662 true bst 688 ([(true,
      0x19b000000f9000001ce0000000000e8015f000000850000007b000000000000), (true,
      0x17e001f0172017000000000000000000000000001a4003c00000151), (true,
      0x1b50130004c020a014c001200000000000000cd000000000200011c0000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x19b000000f9000001ce0000000000e8015f000000850000007b000000000000), (true,
      0x17e001f0172017000000000000000000000000001a4003c00000151), (true,
      0x1b50130004c020a014c001200000000000000cd000000000200011c0000)]) = 48 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1937 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1103 d) = true := by
    by_cases hxc_0 : x.val < 432
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 368 ([(true,
                    0x7e000001e401ec011a0000017600000016000000000000000001e500000000), (true,
                    0x9b00fb005101240000017701db0000020601b60178000000000000), (true,
                    0x19c00000205007100030102000001ee01a701cc01bd00fd0000004f0127), (true,
                    0x18300e601af015b0000000001630000005701de00fb00af00000000)]) hyt_0 x y W hy hs
                    (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 496
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 432 ([(true,
                    0x6801e4019b000000000000000001b5000e0000000000000000017b000000a7), (true,
                    0xe90000007401dd001b0142000001e4020600b2005c00280000005c0000), (true,
                    0xfa000000000000009b0000001f000000000000021000000000009900000000), (true,
                    0x1da000001a7008f00000000000000160038000001e201130000)]) hyt_1 x y W hy hs
                      (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 560
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 496 ([(true,
                    0x189000001fc000000930000000000db00000000000000f100a4), (true,
                    0x1cd0139001700940000000000dc000001c4000001cd00000225000000000000), (true,
                    0x1a400000000007e01c500cb0052016c000001d9000000b3017400000000), (true,
                    0x198000000c50000000000000215003e0147000000490000000001360000)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 624
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 560 ([(true,
                    0x1ac00000000000000000000000000000042000000000000014f005900fb0000), (true,
                    0x1e0021c000c00000000015b0064017e006a00000000021c), (true,
                    0x1b0000020d000000ad01130000000001a601f2000000560000020200000000), (true,
                    0xdb0100000000000000008600d6016300000000008c021d0184016b007e)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 688
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 624 ([(true,
                    0x7100a300000000016f006101780000003c00000000000c0000), (true,
                    0x214000001b901700200000000bc00a400000167000000000000), (true,
                    0xf800000000002c000001b00000000000000096000001110000012702000000), (true,
                    0x20a00dd01a400e10000002600000000000000dc021300df001100cb0000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 688 ([(true,
                    0x19b000000f9000001ce0000000000e8015f000000850000007b000000000000), (true,
                    0x17e001f0172017000000000000000000000000001a4003c00000151), (true,
                    0x1b50130004c020a014c001200000000000000cd000000000200011c0000)]) hyt_5 x y W hy
                    hs (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1103 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1103 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
