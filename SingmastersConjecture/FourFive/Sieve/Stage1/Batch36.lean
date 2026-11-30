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
# Mordell–Weil Sieve Stage 1 Batch36 (Pillar 6)

Proves `sieve45_stage1_batch_36` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch36`). -/
theorem sieve45_stage1_batch_36 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 736 ≤ x.val) (hhi : x.val < 1103) :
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
      BinaryTree.node 686157283762 (BinaryTree.node 365472536604 (BinaryTree.node 207564113998
      (BinaryTree.node 91855370091 (BinaryTree.node 61637608918 (BinaryTree.node 6351834695
      (BinaryTree.node 4063299343 (BinaryTree.node 1037 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 59211261641 (BinaryTree.node 21855604154 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 69021959573 (BinaryTree.node 62552976911
      (BinaryTree.node 62031130115 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 79061572231 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      148307162509 (BinaryTree.node 124678350217 (BinaryTree.node 124189837729 (BinaryTree.node
      116389348475 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      136629407657 (BinaryTree.node 131890608711 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 195716457682 (BinaryTree.node 167567750234
      (BinaryTree.node 151322322991 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 206036956571 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      266808380271 (BinaryTree.node 236355880358 (BinaryTree.node 220195328822 (BinaryTree.node
      214637629368 (BinaryTree.node 212777267387 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 232849816779 (BinaryTree.node 227670008113 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 265900464535 (BinaryTree.node
      265384176836 (BinaryTree.node 245805826206 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 265949331186 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 313093911056 (BinaryTree.node 289294383992 (BinaryTree.node 285884623443
      (BinaryTree.node 283285362673 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 302011130522 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      353851204554 (BinaryTree.node 347745971710 (BinaryTree.node 321657775584 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 354236565696 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 499935523280 (BinaryTree.node 421040797696
      (BinaryTree.node 399515040054 (BinaryTree.node 385960799893 (BinaryTree.node 372705764417
      (BinaryTree.node 371244472065 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 395461052496 (BinaryTree.node 389242804183 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 405124839263 (BinaryTree.node 404347990364
      (BinaryTree.node 404130664319 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 419960591491 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      469564615323 (BinaryTree.node 445324179305 (BinaryTree.node 436684251827 (BinaryTree.node
      432417530276 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      457229122342 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 495285437297
      (BinaryTree.node 495050615738 (BinaryTree.node 493706187494 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 498611355563 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 594957299083 (BinaryTree.node 537914410099 (BinaryTree.node 506029963611
      (BinaryTree.node 503497181620 (BinaryTree.node 500054495778 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 536993326963 (BinaryTree.node 512523337922 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 587777030795 (BinaryTree.node
      560859368079 (BinaryTree.node 539588913508 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 594539432576 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 632049418355 (BinaryTree.node 622771140662 (BinaryTree.node 601139711117
      (BinaryTree.node 596062389921 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 624186170708 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      661276734817 (BinaryTree.node 655426536075 (BinaryTree.node 654716101674 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 684898004775 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 1060441823736 (BinaryTree.node 880344176963
      (BinaryTree.node 794189859490 (BinaryTree.node 752156422648 (BinaryTree.node 717606035854
      (BinaryTree.node 717083304681 (BinaryTree.node 696078427146 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 741643519581 (BinaryTree.node 722145986684 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 764399661909 (BinaryTree.node
      763876109342 (BinaryTree.node 757146610537 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 785404293144 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 829236040124 (BinaryTree.node 826055948325 (BinaryTree.node 796585144193
      (BinaryTree.node 795326042550 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 826766513236 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      859156085281 (BinaryTree.node 849433114475 (BinaryTree.node 843489792376 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 875572683033 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 975453679825 (BinaryTree.node 908971497560
      (BinaryTree.node 886944106072 (BinaryTree.node 886524945587 (BinaryTree.node 885420674481
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 907836700734
      (BinaryTree.node 888636013556 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 944489211859 (BinaryTree.node 943568348969 (BinaryTree.node 920159901689
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 968958536452
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 982872835141 (BinaryTree.node
      981427745590 (BinaryTree.node 981025280415 (BinaryTree.node 977986857710 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 981547228456 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 989054424073 (BinaryTree.node 987775968830
      (BinaryTree.node 986196901669 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1049065534798 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      1245126698452 (BinaryTree.node 1142100495389 (BinaryTree.node 1086773551366 (BinaryTree.node
      1077353420559 (BinaryTree.node 1077135200582 (BinaryTree.node 1061522315115 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1086022920204 (BinaryTree.node
      1081966992168 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1127245592116 (BinaryTree.node 1116010794794 (BinaryTree.node 1095521233745 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1133736216160 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1186410974669 (BinaryTree.node 1168389503800
      (BinaryTree.node 1161915504607 (BinaryTree.node 1154324615255 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1179470906028 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1214675751825 (BinaryTree.node 1198197229635
      (BinaryTree.node 1192188587252 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1215534554648 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      1371906808384 (BinaryTree.node 1328638897871 (BinaryTree.node 1275446000443 (BinaryTree.node
      1273919469280 (BinaryTree.node 1266846255198 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1326783645905 (BinaryTree.node 1323422405269
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1349592123593
      (BinaryTree.node 1334103410559 (BinaryTree.node 1333174833699 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1357293622551 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1419845297210 (BinaryTree.node 1418930885267
      (BinaryTree.node 1412460014605 (BinaryTree.node 1393095456510 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1419452888993 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1475132248561 (BinaryTree.node 1459627087828
      (BinaryTree.node 1428467370150 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1477420596267 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (686157283762, 125,
      244) (BinaryTree.node (365472536604, 422, 237) (BinaryTree.node (207564113998, 249,
      700) (BinaryTree.node (91855370091, 603, 556) (BinaryTree.node (61637608918, 19,
      0) (BinaryTree.node (6351834695, 399, 51) (BinaryTree.node (4063299343, 330,
      373) (BinaryTree.node (1037, 315,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (59211261641, 266,
      918) (BinaryTree.node (21855604154, 161,
      118) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (69021959573, 14,
      0) (BinaryTree.node (62552976911, 87, 443) (BinaryTree.node (62031130115, 186,
      601) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (79061572231, 48,
      364) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (148307162509, 119,
      816) (BinaryTree.node (124678350217, 206, 604) (BinaryTree.node (124189837729, 9,
      0) (BinaryTree.node (116389348475, 271,
      1097) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (136629407657,
      202, 360) (BinaryTree.node (131890608711, 146,
      846) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (195716457682,
      312, 0) (BinaryTree.node (167567750234, 612, 278) (BinaryTree.node (151322322991, 494,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (206036956571, 448,
      292) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (266808380271, 432,
      560) (BinaryTree.node (236355880358, 375, 924) (BinaryTree.node (220195328822, 93,
      141) (BinaryTree.node (214637629368, 114, 356) (BinaryTree.node (212777267387, 191,
      664) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (232849816779,
      542, 838) (BinaryTree.node (227670008113, 270,
      520) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (265900464535,
      457, 69) (BinaryTree.node (265384176836, 282, 637) (BinaryTree.node (245805826206, 89,
      510) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (265949331186,
      492, 569) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (313093911056, 566,
      258) (BinaryTree.node (289294383992, 430, 573) (BinaryTree.node (285884623443, 508,
      266) (BinaryTree.node (283285362673, 243,
      794) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (302011130522,
      185, 678) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (353851204554, 135,
      671) (BinaryTree.node (347745971710, 61, 171) (BinaryTree.node (321657775584, 527,
      564) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (354236565696,
      483, 549) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (499935523280, 290,
      1009) (BinaryTree.node (421040797696, 393, 604) (BinaryTree.node (399515040054, 628,
      256) (BinaryTree.node (385960799893, 552, 468) (BinaryTree.node (372705764417, 6,
      0) (BinaryTree.node (371244472065, 353,
      923) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (395461052496,
      454, 727) (BinaryTree.node (389242804183, 306,
      740) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (405124839263,
      62, 405) (BinaryTree.node (404347990364, 338, 0) (BinaryTree.node (404130664319, 215,
      176) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (419960591491,
      476, 768) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (469564615323, 240,
      953) (BinaryTree.node (445324179305, 145, 449) (BinaryTree.node (436684251827, 406,
      798) (BinaryTree.node (432417530276, 327,
      58) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (457229122342, 320,
      863) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (495285437297, 32,
      983) (BinaryTree.node (495050615738, 142, 832) (BinaryTree.node (493706187494, 232,
      904) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (498611355563,
      365, 582) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (594957299083, 345,
      354) (BinaryTree.node (537914410099, 513, 43) (BinaryTree.node (506029963611, 126,
      340) (BinaryTree.node (503497181620, 335, 756) (BinaryTree.node (500054495778, 210,
      10) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (536993326963, 56,
      732) (BinaryTree.node (512523337922, 423,
      315) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (587777030795,
      590, 468) (BinaryTree.node (560859368079, 86, 596) (BinaryTree.node (539588913508, 577,
      251) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (594539432576,
      589, 1004) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (632049418355, 356,
      562) (BinaryTree.node (622771140662, 371, 157) (BinaryTree.node (601139711117, 59,
      272) (BinaryTree.node (596062389921, 496,
      247) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (624186170708,
      600, 486) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (661276734817, 22,
      0) (BinaryTree.node (655426536075, 164, 1088) (BinaryTree.node (654716101674, 13,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (684898004775, 395,
      194) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (1060441823736, 237,
      206) (BinaryTree.node (880344176963, 571, 652) (BinaryTree.node (794189859490, 297,
      12) (BinaryTree.node (752156422648, 570, 495) (BinaryTree.node (717606035854, 323,
      181) (BinaryTree.node (717083304681, 152, 1098) (BinaryTree.node (696078427146, 157,
      699) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (741643519581, 5,
      0) (BinaryTree.node (722145986684, 252,
      145) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (764399661909,
      478, 316) (BinaryTree.node (763876109342, 307, 492) (BinaryTree.node (757146610537, 482,
      891) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (785404293144,
      473, 228) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (829236040124, 563,
      811) (BinaryTree.node (826055948325, 466, 768) (BinaryTree.node (796585144193, 235,
      640) (BinaryTree.node (795326042550, 505,
      41) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (826766513236, 617,
      274) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (859156085281, 29,
      180) (BinaryTree.node (849433114475, 274, 712) (BinaryTree.node (843489792376, 536,
      333) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (875572683033,
      143, 1076) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (975453679825, 504,
      117) (BinaryTree.node (908971497560, 302, 343) (BinaryTree.node (886944106072, 41,
      891) (BinaryTree.node (886524945587, 285, 780) (BinaryTree.node (885420674481, 134,
      668) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (907836700734,
      533, 827) (BinaryTree.node (888636013556, 229,
      327) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (944489211859,
      574, 33) (BinaryTree.node (943568348969, 117, 35) (BinaryTree.node (920159901689, 26,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (968958536452, 207,
      730) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (982872835141, 265,
      695) (BinaryTree.node (981427745590, 420, 434) (BinaryTree.node (981025280415, 8,
      0) (BinaryTree.node (977986857710, 295,
      991) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (981547228456,
      340, 712) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (989054424073, 286,
      0) (BinaryTree.node (987775968830, 398, 612) (BinaryTree.node (986196901669, 598,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1049065534798, 303,
      550) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (1245126698452, 255,
      599) (BinaryTree.node (1142100495389, 346, 113) (BinaryTree.node (1086773551366, 304,
      638) (BinaryTree.node (1077353420559, 415, 297) (BinaryTree.node (1077135200582, 292,
      350) (BinaryTree.node (1061522315115, 154,
      379) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1086022920204,
      176, 84) (BinaryTree.node (1081966992168, 2,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1127245592116,
      147, 975) (BinaryTree.node (1116010794794, 208, 0) (BinaryTree.node (1095521233745, 78,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1133736216160, 569,
      302) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1186410974669, 79,
      1055) (BinaryTree.node (1168389503800, 64, 388) (BinaryTree.node (1161915504607, 545,
      403) (BinaryTree.node (1154324615255, 486,
      585) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1179470906028,
      445, 948) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1214675751825, 198,
      466) (BinaryTree.node (1198197229635, 387, 846) (BinaryTree.node (1192188587252, 200,
      831) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1215534554648,
      138, 558) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1371906808384, 521,
      420) (BinaryTree.node (1328638897871, 111, 428) (BinaryTree.node (1275446000443, 182,
      0) (BinaryTree.node (1273919469280, 381, 546) (BinaryTree.node (1266846255198, 516,
      460) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1326783645905,
      262, 829) (BinaryTree.node (1323422405269, 39,
      446) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1349592123593,
      484, 506) (BinaryTree.node (1334103410559, 107, 968) (BinaryTree.node (1333174833699, 511,
      546) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1357293622551,
      621, 328) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1419845297210, 611,
      783) (BinaryTree.node (1418930885267, 543, 230) (BinaryTree.node (1412460014605, 616,
      603) (BinaryTree.node (1393095456510, 177,
      130) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1419452888993,
      444, 175) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1475132248561, 231,
      168) (BinaryTree.node (1459627087828, 469, 365) (BinaryTree.node (1428467370150, 17,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1477420596267, 300,
      371) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 1103 1937 662 true bst 736 ([(true,
      0x1900000000000000cc00e4000001c001860112000001e90000004e00b50000), (true,
      0x14e000000ba01ea000001bb0014020b00de01f900fa0198000000040036), (true,
      0x19e000000000000002500000000000000000000016d00e2005b01050000), (true,
      0x16301f0014c015e01d4019001d1003d0072000000db0000009301da00ff)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x1900000000000000cc00e4000001c001860112000001e90000004e00b50000), (true,
      0x14e000000ba01ea000001bb0014020b00de01f900fa0198000000040036), (true,
      0x19e000000000000002500000000000000000000016d00e2005b01050000), (true,
      0x16301f0014c015e01d4019001d1003d0072000000db0000009301da00ff)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1103 1937 662 true bst 800 ([(true,
      0x17600fa01e3000000000000000000440000000000000000018e017901130056), (true,
      0xea0000000000000000018600b100000000000000000000000000b1005e0000), (true,
      0x270000008b0000011f01f202200149000000d5000001c901360000008b0038), (true,
      0x122010900b3000000000049016500000057018f01a6011c000000e900000000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x17600fa01e3000000000000000000440000000000000000018e017901130056), (true,
      0xea0000000000000000018600b100000000000000000000000000b1005e0000), (true,
      0x270000008b0000011f01f202200149000000d5000001c901360000008b0038), (true,
      0x122010900b3000000000049016500000057018f01a6011c000000e900000000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1103 1937 662 true bst 864 ([(true,
      0x1a8000002020000000000a600dd013101590000000001c0000000d80000), (true,
      0x2120000000000000027000000000000008201cc008b00e9012e000001c0), (true,
      0x159006f01ad000001930000000000000000000000460000006301ed00000064), (true,
      0x1d60135021000000000022701f5011b00000000000001e2000000000088)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x1a8000002020000000000a600dd013101590000000001c0000000d80000), (true,
      0x2120000000000000027000000000000008201cc008b00e9012e000001c0), (true,
      0x159006f01ad000001930000000000000000000000460000006301ed00000064), (true,
      0x1d60135021000000000022701f5011b00000000000001e2000000000088)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1103 1937 662 true bst 928 ([(true,
      0x13a00690000000e000000210000014501570000000000be0000000002130072), (true,
      0x2160000005b00000000000000000000009700000000017d015301d5015d), (true,
      0x820000000001c3018a00be0054014100710000005601e001aa000000620000), (true,
      0x9500000108000001ef00000000000000000000020101a9012d0000016b)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x13a00690000000e000000210000014501570000000000be0000000002130072), (true,
      0x2160000005b00000000000000000000009700000000017d015301d5015d), (true,
      0x820000000001c3018a00be0054014100710000005601e001aa000000620000), (true,
      0x9500000108000001ef00000000000000000000020101a9012d0000016b)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1103 1937 662 true bst 992 ([(true,
      0xcc00a6000001e60069008301b901200069000000b5000001cc), (true,
      0x1770000022200220000000000e300000202001b), (true,
      0x15f00000000015a000000000209021000a80000000001bd007b001d01fa), (true,
      0x1bd0000000000000151000000000080000001f100000000017801da0000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true, 0xcc00a6000001e60069008301b901200069000000b5000001cc),
      (true, 0x1770000022200220000000000e300000202001b), (true,
      0x15f00000000015a000000000209021000a80000000001bd007b001d01fa), (true,
      0x1bd0000000000000151000000000080000001f100000000017801da0000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1103 1937 662 true bst 1056 (([(true,
      0x49009e00f700000175002e00f8022600000000000e011700000211000000ae), (true,
      0x86000000000000000a01f1000000000000000000000000019c00000000011c), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 405), (false, 0), (false, 219),
      (false, 533), (false, 42), (false, 0), (false, 0), (false, 5), (false, 5)])) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen (([(true,
      0x49009e00f700000175002e00f8022600000000000e011700000211000000ae), (true,
      0x86000000000000000a01f1000000000000000000000000019c00000000011c), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 405), (false, 0), (false, 219),
      (false, 533), (false, 42), (false, 0), (false, 0), (false, 5), (false, 5)])) = 47 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (1937 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1103 d) = true := by
    by_cases hxc_0 : x.val < 800
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 736 ([(true,
                    0x1900000000000000cc00e4000001c001860112000001e90000004e00b50000), (true,
                    0x14e000000ba01ea000001bb0014020b00de01f900fa0198000000040036), (true,
                    0x19e000000000000002500000000000000000000016d00e2005b01050000), (true,
                    0x16301f0014c015e01d4019001d1003d0072000000db0000009301da00ff)]) hyt_0 x y W hy
                    hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 864
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 800 ([(true,
                    0x17600fa01e3000000000000000000440000000000000000018e017901130056), (true,
                    0xea0000000000000000018600b100000000000000000000000000b1005e0000), (true,
                    0x270000008b0000011f01f202200149000000d5000001c901360000008b0038), (true,
                    0x122010900b3000000000049016500000057018f01a6011c000000e900000000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 928
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 864 ([(true,
                    0x1a8000002020000000000a600dd013101590000000001c0000000d80000), (true,
                    0x2120000000000000027000000000000008201cc008b00e9012e000001c0), (true,
                    0x159006f01ad000001930000000000000000000000460000006301ed00000064), (true,
                    0x1d60135021000000000022701f5011b00000000000001e2000000000088)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 992
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 928 ([(true,
                    0x13a00690000000e000000210000014501570000000000be0000000002130072), (true,
                    0x2160000005b00000000000000000000009700000000017d015301d5015d), (true,
                    0x820000000001c3018a00be0054014100710000005601e001aa000000620000), (true,
                    0x9500000108000001ef00000000000000000000020101a9012d0000016b)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 1056
    · exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 992 ([(true,
                    0xcc00a6000001e60069008301b901200069000000b5000001cc), (true,
                    0x1770000022200220000000000e300000202001b), (true,
                    0x15f00000000015a000000000209021000a80000000001bd007b001d01fa), (true,
                    0x1bd0000000000000151000000000080000001f100000000017801da0000)]) hyt_4 x y W hy
                    hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1103 1937 662 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1056 (([(true,
                    0x49009e00f700000175002e00f8022600000000000e011700000211000000ae), (true,
                    0x86000000000000000a01f1000000000000000000000000019c00000000011c), (false, 0),
                    (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 405),
                    (false, 0), (false, 219), (false, 533), (false, 42), (false, 0), (false, 0),
                    (false, 5), (false, 5)])) hyt_5 x y W hy hs
                      (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1103 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1103 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
