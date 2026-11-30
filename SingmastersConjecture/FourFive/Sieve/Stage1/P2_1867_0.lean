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
# Mordell–Weil Sieve Stage 1 P2_1867_0 (Pillar 6)

Proves `sieve45_stage1_p2_1867_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_1867_0`). -/
theorem sieve45_stage1_p2_1867_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1867) [Fact (Nat.Prime 1867)] [Fact ((5 : ZMod 1867) ≠ 0)]
    (h2 : (2 : ZMod 1867) ≠ 0)
    (x y W : ZMod 1867)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1867)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1867)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1867 h2 0 + m 1 • sieve45BasisModP 1867 h2 1 +
      m 2 • sieve45BasisModP 1867 h2 2 + m 3 • sieve45BasisModP 1867 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1867)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 234) :
    Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff ((((166 :
      ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ)).toNat) = true :=
  by
  rcases hArith 1867 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1867 h2 0
  set P1 := sieve45BasisModP 1867 h2 1
  set P2 := sieve45BasisModP 1867 h2 2
  set P3 := sieve45BasisModP 1867 h2 3
  have hkr_0 : sieve45LinComb 1867 (6293) (12586) (0) (132153) = s45Zero := by decide +kernel
  have hk0 : (6293 : ℤ) • P0 + (12586 : ℤ) • P1 + (0 : ℤ) • P2 + (132153 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1867 h2 valid toJ hM (6293) (12586) (0) (132153)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1867 (0) (50344) (0) (6293) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (50344 : ℤ) • P1 + (0 : ℤ) • P2 + (6293 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1867 h2 valid toJ hM (0) (50344) (0) (6293)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1867 (0) (0) (6293) (119567) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (6293 : ℤ) • P2 + (119567 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1867 h2 valid toJ hM (0) (0) (6293) (119567)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1867 (0) (0) (0) (220255) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (220255 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1867 h2 valid toJ hM (0) (0) (0) (220255)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1867 (0) (6293) (0) (0) = s45Deg2 229 1143 1354 1796 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1867 h2 valid toJ hM (0) (6293) (0) (0)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 229 1143 1354 1796) := hdg_0.1
  set g0 : J45 (ZMod 1867) := toJ (s45Deg2 229 1143 1354 1796)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (6293 : ℤ) • P1 + (0 : ℤ) • P2 + (0 : ℤ) • P3 := hdg_0.2
  have hord0 : (280 : ℤ) • g0 = 0 := by
    have hlin : (280 : ℤ) • g0 = (0 : ℤ) • ((6293 : ℤ) • P0 + (12586 : ℤ) • P1 + (0 : ℤ) • P2 +
        (132153 : ℤ) • P3) + (35 : ℤ) • ((0 : ℤ) • P0 + (50344 : ℤ) • P1 + (0 : ℤ) • P2 +
        (6293 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (6293 : ℤ) • P2 +
        (119567 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (220255 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ)).toNat
  have ha0_lt : a0 < 280 := by
    have hnn : 0 ≤ ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ) <
        (280 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 +
        (272 : ℤ) * m 3) % (280 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 +
        (272 : ℤ) * m 3) (280 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (280 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (6293 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (6293 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) • g0) +
        ((m 0) • ((6293 : ℤ) • P0 + (12586 : ℤ) • P1 + (0 : ℤ) • P2 + (132153 : ℤ) • P3) +
        ((-21 : ℤ) * m 0 + (-19 : ℤ) * m 2 + (-34 : ℤ) * m 3) • ((0 : ℤ) • P0 + (50344 : ℤ) • P1 +
        (0 : ℤ) • P2 + (6293 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (6293 : ℤ) • P2 +
        (119567 : ℤ) • P3) + (m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (220255 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1867 (sieve45Nsmul 1867 140 (s45Deg2 229 1143 1354 1796))
      && !(sieve45DivEq (sieve45Nsmul 1867 140 (s45Deg2 229 1143 1354 1796)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (140 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1867 (sieve45Nsmul 1867 140 (s45Deg2 229 1143 1354 1796)) hnz_q2_chk.1
    rcases hComb.2.2.1 1867 h2 valid toJ hM 140
        (by decide) (s45Deg2 229 1143 1354 1796) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1867 140 (s45Deg2 229 1143 1354 1796)) = toJ s45Zero :=
      by rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1867 140 (s45Deg2 229 1143 1354 1796)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 1867 (sieve45Nsmul 1867 56 (s45Deg2 229 1143 1354 1796)) &&
      !(sieve45DivEq (sieve45Nsmul 1867 56 (s45Deg2 229 1143 1354 1796)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (56 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 1867 (sieve45Nsmul 1867 56 (s45Deg2 229 1143 1354 1796)) hnz_q5_chk.1
    rcases hComb.2.2.1 1867 h2 valid toJ hM 56
        (by decide) (s45Deg2 229 1143 1354 1796) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1867 56 (s45Deg2 229 1143 1354 1796)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1867 56 (s45Deg2 229 1143 1354 1796)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 1867 (sieve45Nsmul 1867 40 (s45Deg2 229 1143 1354 1796)) &&
      !(sieve45DivEq (sieve45Nsmul 1867 40 (s45Deg2 229 1143 1354 1796)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (40 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 1867 (sieve45Nsmul 1867 40 (s45Deg2 229 1143 1354 1796)) hnz_q7_chk.1
    rcases hComb.2.2.1 1867 h2 valid toJ hM 40
        (by decide) (s45Deg2 229 1143 1354 1796) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1867 40 (s45Deg2 229 1143 1354 1796)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1867 40 (s45Deg2 229 1143 1354 1796)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 280 → q = 2 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 280 := Nat.le_of_dvd (by omega) hqd
    have hprod : 280 = 2 * 2 * 2 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 : ℕ, d0 < 280 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 280 / Nat.gcd d0 280
    have hg_dvd : Nat.gcd d0 280 ∣ 280 := Nat.gcd_dvd_right d0 280
    have hg_lt : Nat.gcd d0 280 < 280 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 280)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 280 = 280 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 280 := dvd_trans hqd ⟨Nat.gcd d0 280, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 280 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 280 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 280 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 280) * k := by rw [hqt]; ring
        _ = 280 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (280 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 280) o0 := by
          have hpos : 0 < Nat.gcd d0 280 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 280) := by
          have hpos : 0 < Nat.gcd d0 280 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 280 * (t * (d0 / Nat.gcd d0 280)) = Nat.gcd d0 280 * (o0 * k) := by
            calc Nat.gcd d0 280 * (t * (d0 / Nat.gcd d0 280)) = t * (Nat.gcd d0 280 *
                (d0 / Nat.gcd d0 280)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 280)]
              _ = 280 * k := hk
              _ = (o0 * Nat.gcd d0 280) * k := by rw [ho_mul]
              _ = Nat.gcd d0 280 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 280
    have hr0_lt : r0 < 280 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 280
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((280 * ((t * d0) / 280) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((280 * ((t * d0) / 280) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (280 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 280 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 280
      have h1 : q * (t * d0) = 280 * (q * ((t * d0) / 280)) + q * r0 := by
        calc q * (t * d0) = q * (280 * ((t * d0) / 280) + r0) := by conv_lhs => rw [← hdiv]
          _ = 280 * (q * ((t * d0) / 280)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 280), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 140 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 140 = 280 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (140 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((280 : ℤ) • g0) +
            (140 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (140 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 140)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (140 : ℤ) = (280 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (280 : ℤ) + (140 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (140 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (140 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (140 : ℤ)) + (140 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (280 : ℤ) + (140 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 56 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 56 = 280 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (56 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((280 : ℤ) • g0) +
            (56 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (56 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 56)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (56 : ℤ) = (280 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (280 : ℤ) + (56 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (56 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (56 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (56 : ℤ)) + (56 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (280 : ℤ) + (56 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hdvd_sq : 40 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 40 = 280 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (40 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((280 : ℤ) • g0) +
            (40 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (40 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 40)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (40 : ℤ) = (280 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (280 : ℤ) + (40 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (40 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (40 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (40 : ℤ)) + (40 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (280 : ℤ) + (40 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 280 → v0 < 280 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (280 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (280 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (280 : ℤ) < (280 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 280 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (280 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (280 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (280 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (280 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 1867 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 1867 a2 b2 w
            match Nat.beq r.1 1867 with | true => s45Invalid | false => s45Div2ToDiv r
          | _, _ => s45Invalid
  have hstepAdd : ∀ a b w, valid a → valid b → stepAdd a b w ≠ s45Invalid →
      valid (stepAdd a b w) ∧ toJ (stepAdd a b w) = toJ a + toJ b := by
    intro a b w hva hvb hne
    dsimp only [stepAdd] at hne ⊢
    cases ha0 : sieve45DivEq a s45Zero with
    | true =>
      simp only [ha0] at hne ⊢; have ha := hComb.1 _ _ ha0; exact ⟨hvb, by
          rw [ha, hM.2.1, zero_add]⟩
    | false =>
      simp only [ha0] at hne ⊢
      cases hb0 : sieve45DivEq b s45Zero with
      | true =>
        simp only [hb0] at hne ⊢; have hb := hComb.1 _ _ hb0; exact ⟨hva, by
            rw [hb, hM.2.1, add_zero]⟩
      | false =>
        simp only [hb0] at hne ⊢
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
          cases hrp : Nat.beq (sieve45HarleyWit 1867 a2 b2 w).1 1867 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 1867 a2 b2 w).1 ≠ 1867 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1867 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1867)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1867 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 229 1143 1354 1796, 0),
      (s45Deg2 1734 709 1398 1738, 0), (s45Deg2 320 331 1408 471, 1183),
      (s45Deg2 697 1585 214 1376, 1674), (s45Deg2 1739 149 415 14, 878),
      (s45Deg2 788 1770 1001 622, 258), (s45Deg2 1336 1465 1056 1047, 762),
      (s45Deg2 648 126 570 990, 529), (s45Deg2 659 775 993 841, 756), (s45Deg2 220 1717 351 1177,
      301), (s45Deg2 449 1413 1465 1573, 1314), (s45Deg2 4 1420 1553 998, 654),
      (s45Deg2 1256 905 800 962, 192), (s45Deg2 41 366 756 1794, 1712),
      (s45Deg2 186 1078 1550 1381, 882), (s45Deg2 1008 657 664 616, 190)]
  have hbaby_chk : chkChain (s45Deg2 229 1143 1354 1796) babyTail s45Zero = true := by
    decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 17 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 229 1143 1354 1796) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1867 (s45Deg2 1479 556 226 1116) && sieve45DivEq (stepAdd
      (getBaby 16) (s45Deg2 229 1143 1354 1796) 361) (s45Deg2 1479 556 226 1116)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 1479 556 226 1116) ∧ toJ (s45Deg2 1479 556 226 1116) =
      (17 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 16) (s45Deg2 229 1143 1354 1796) 361 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1867 _ hstepB_chk.1
    rcases hgetBaby 16 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 16) (s45Deg2 229 1143 1354 1796) 361 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 1479 556 226 1116, 0),
      (s45Deg2 1833 1226 945 1349, 0), (s45Deg2 1594 1021 910 589, 277),
      (s45Deg2 1080 965 497 1157, 64), (s45Deg2 1392 1829 15 733, 898), (s45Deg2 178 229 950 170,
      1451), (s45Deg2 0 567 1175 555, 934), (s45Deg2 540 1737 1323 1765, 172),
      (s45Deg2 907 889 1822 1726, 1325), (s45Deg2 1062 714 1634 950, 1016),
      (s45Deg2 1156 1114 598 58, 1540), (s45Deg2 1115 1332 279 552, 125),
      (s45Deg2 1574 651 31 1471, 988), (s45Deg2 1855 441 640 536, 1140),
      (s45Deg2 1726 1815 924 1308, 877), (s45Deg2 648 126 1297 877, 232)]
  have hgiant_chk : chkChain (s45Deg2 1479 556 226 1116) giantTail s45Zero = true := by
    decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 17 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((17 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((17 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 1479 556 226 1116) ((17 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 5968452495198 (BinaryTree.node 3151044481378 (BinaryTree.node 1375616871369
      (BinaryTree.node 463846255130 (BinaryTree.node 92559265629 (BinaryTree.node 72387028902
      (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      168522863071 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 698833050005
      (BinaryTree.node 612100278346 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      1294793544740 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2395629449574
      (BinaryTree.node 1847127920639 (BinaryTree.node 1664520477134 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 2150046017042 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 2854428349155 (BinaryTree.node 2513039914014 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 2967497496058 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 4495660136543 (BinaryTree.node 3493382478641 (BinaryTree.node 3374250327757
      (BinaryTree.node 3281954688109 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      3490405962420 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4011112530421
      (BinaryTree.node 3894637373151 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      4036728192390 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 5039985024519
      (BinaryTree.node 4893068344483 (BinaryTree.node 4513531814413 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 4948440702967 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 5711848915564 (BinaryTree.node 5366234623912 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 5896437386001 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 8261905920897 (BinaryTree.node 7263476292043 (BinaryTree.node 6817334196826
      (BinaryTree.node 6263279398987 (BinaryTree.node 6260106290749 (BinaryTree.node 6188092730466
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6444694113680
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 7116563332135 (BinaryTree.node
      6859718942646 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7208108310997
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 8130527737584 (BinaryTree.node
      7527233501546 (BinaryTree.node 7443916336908 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 8130494898484 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      8244001809515 (BinaryTree.node 8145432482297 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 8247548589665 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      10118798525915 (BinaryTree.node 8874589318293 (BinaryTree.node 8632613945935 (BinaryTree.node
      8563273740126 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 8666138245448
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 9760918192086 (BinaryTree.node
      9643504759974 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 9855611029450
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 11457711917759 (BinaryTree.node
      10780926015265 (BinaryTree.node 10309418762475 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 11082193416400 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      12063983851679 (BinaryTree.node 11692700570754 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 12084161950816 (BinaryTree.nil) (BinaryTree.nil))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (5968452495198, 110,
      464) (BinaryTree.node (3151044481378, 36, 657) (BinaryTree.node (1375616871369, 96,
      897) (BinaryTree.node (463846255130, 279, 1356) (BinaryTree.node (92559265629, 5,
      0) (BinaryTree.node (72387028902, 31, 152) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (168522863071, 160,
      82) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (698833050005, 179,
      1853) (BinaryTree.node (612100278346, 189,
      104) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1294793544740, 154,
      605) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2395629449574, 240,
      1458) (BinaryTree.node (1847127920639, 89, 1364) (BinaryTree.node (1664520477134, 92,
      653) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2150046017042, 209,
      1231) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2854428349155, 205,
      631) (BinaryTree.node (2513039914014, 132,
      1625) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2967497496058, 24,
      1661) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (4495660136543, 270,
      781) (BinaryTree.node (3493382478641, 196, 964) (BinaryTree.node (3374250327757, 246,
      1380) (BinaryTree.node (3281954688109, 203,
      1591) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3490405962420, 238,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4011112530421, 16,
      0) (BinaryTree.node (3894637373151, 128,
      198) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4036728192390, 230,
      846) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5039985024519, 182,
      595) (BinaryTree.node (4893068344483, 263, 864) (BinaryTree.node (4513531814413, 141,
      624) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4948440702967, 19,
      1207) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5711848915564, 272,
      0) (BinaryTree.node (5366234623912, 174,
      653) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (5896437386001, 116,
      322) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (8261905920897, 152,
      418) (BinaryTree.node (7263476292043, 17, 0) (BinaryTree.node (6817334196826, 7,
      0) (BinaryTree.node (6263279398987, 13, 0) (BinaryTree.node (6260106290749, 164,
      1127) (BinaryTree.node (6188092730466, 170,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6444694113680, 8,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (7116563332135, 98,
      15) (BinaryTree.node (6859718942646, 97,
      705) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7208108310997, 261,
      968) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8130527737584, 79,
      1525) (BinaryTree.node (7527233501546, 57, 494) (BinaryTree.node (7443916336908, 251,
      1155) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (8130494898484, 227,
      1317) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8244001809515, 56,
      222) (BinaryTree.node (8145432482297, 264,
      1177) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (8247548589665, 190,
      982) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (10118798525915, 216,
      123) (BinaryTree.node (8874589318293, 77, 1482) (BinaryTree.node (8632613945935, 217,
      296) (BinaryTree.node (8563273740126, 76,
      34) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (8666138245448, 42,
      647) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (9760918192086, 40,
      1643) (BinaryTree.node (9643504759974, 148,
      865) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (9855611029450, 228,
      1095) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (11457711917759, 101,
      1319) (BinaryTree.node (10780926015265, 184, 498) (BinaryTree.node (10309418762475, 191,
      1225) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (11082193416400, 163,
      1769) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12063983851679, 275,
      620) (BinaryTree.node (11692700570754, 1,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (12084161950816, 249,
      749) (BinaryTree.nil) (BinaryTree.nil))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 17)) (getBaby (c0 % 17)) w0
          Nat.beq pk pk' && Nat.blt c0 280 && Nat.testBit
            0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff c0 &&
            sieve45DivCanonical 1867 dc && Nat.beq (sieve45DivPack 1867 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        280 ∧ Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff
        c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1867 dc = pk := by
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
          have hc0_lt : c0 < 280 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 17 < 17 := by omega
          have hb_lt : c0 % 17 < 17 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 17) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 17) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1867 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((17 * (c0 / 17) : ℕ) : ℤ) + ((c0 % 17 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 17
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 6055303155494 (BinaryTree.node 3201088938732 (BinaryTree.node 1664520477134
      (BinaryTree.node 665696643051 (BinaryTree.node 356014705035 (BinaryTree.node 92559265629
      (BinaryTree.node 72387028902 (BinaryTree.node 1461 (BinaryTree.node 0 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 78929301165 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 232844703480 (BinaryTree.node 168522863071
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 267273191642 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 470143150222 (BinaryTree.node 461768761869
      (BinaryTree.node 407015692991 (BinaryTree.node 379541327760 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 463846255130 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 482168509141 (BinaryTree.node 478944809031 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 612100278346 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      1074355043342 (BinaryTree.node 917759174548 (BinaryTree.node 828294010329 (BinaryTree.node
      733355026106 (BinaryTree.node 698833050005 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 841143395095 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1042370440365 (BinaryTree.node 943421734256 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1045477217869 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 1375616871369 (BinaryTree.node 1317181778648 (BinaryTree.node 1294793544740
      (BinaryTree.node 1109638149671 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1351960863993 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1515121508416 (BinaryTree.node 1396519067540 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1641229975463 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      2565822189833 (BinaryTree.node 2037744461387 (BinaryTree.node 1811157056333 (BinaryTree.node
      1788346190909 (BinaryTree.node 1666643977335 (BinaryTree.node 1665162904719 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1807691092191 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1852192345384 (BinaryTree.node 1847127920639
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1914695091910 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2300937832190 (BinaryTree.node 2179422035483
      (BinaryTree.node 2150046017042 (BinaryTree.node 2056617576309 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2283117815796 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2395629449574 (BinaryTree.node 2336489330746
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2513039914014 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 2992295435459 (BinaryTree.node 2720338710741
      (BinaryTree.node 2645526013266 (BinaryTree.node 2618313082735 (BinaryTree.node 2583485847433
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2681101738711
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2947135675846 (BinaryTree.node
      2854428349155 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2967497496058
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3124898501647 (BinaryTree.node
      3070076976072 (BinaryTree.node 3033527723434 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 3081944601305 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      3151044481378 (BinaryTree.node 3138338321168 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 3163892204333 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      4384841696366 (BinaryTree.node 3912545230555 (BinaryTree.node 3523932376511 (BinaryTree.node
      3418237121382 (BinaryTree.node 3337251629127 (BinaryTree.node 3281954688109 (BinaryTree.node
      3204221479300 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      3374250327757 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3490405962420
      (BinaryTree.node 3464207393749 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      3493382478641 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3836260593288
      (BinaryTree.node 3620204758051 (BinaryTree.node 3615918885319 (BinaryTree.node 3593273793256
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3641143662665
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 3900967061615 (BinaryTree.node
      3894637373151 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3908995147901
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4051335973543 (BinaryTree.node
      4011112530421 (BinaryTree.node 4002631784774 (BinaryTree.node 3981150485002 (BinaryTree.node
      3962073593310 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4008638428282 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4026054272716
      (BinaryTree.node 4026017398036 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      4036728192390 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 4260787718376
      (BinaryTree.node 4216870734755 (BinaryTree.node 4106178935098 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 4253945179748 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 4272838912269 (BinaryTree.node 4266024442453 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 4325216440598 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 5148373992981 (BinaryTree.node 4770262926239 (BinaryTree.node 4616798496938
      (BinaryTree.node 4495660136543 (BinaryTree.node 4468405287086 (BinaryTree.node 4457940096256
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4513531814413
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4629315323482 (BinaryTree.node
      4625305450085 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 4712628035800
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 5039985024519 (BinaryTree.node
      4948440702967 (BinaryTree.node 4910731872796 (BinaryTree.node 4893068344483 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4976715211033 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 5059998068339 (BinaryTree.node 5044441738463
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 5133400740024 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 5603086489353 (BinaryTree.node 5440724045486
      (BinaryTree.node 5339213833620 (BinaryTree.node 5296826622960 (BinaryTree.node 5239481155469
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5366234623912
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5593627029841 (BinaryTree.node
      5476510348734 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 5595844232362
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 5893266540259 (BinaryTree.node
      5711848915564 (BinaryTree.node 5656362647627 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 5884851209694 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      5968452495198 (BinaryTree.node 5896437386001 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 6024701164914 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      8952324810262 (BinaryTree.node 7698606073690 (BinaryTree.node 7008170330309 (BinaryTree.node
      6553459595203 (BinaryTree.node 6263279398987 (BinaryTree.node 6188092730466 (BinaryTree.node
      6131844273396 (BinaryTree.node 6101244536514 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 6260106290749 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 6444694113680 (BinaryTree.node 6271692974914 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 6500185212125 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 6790312864862 (BinaryTree.node 6680035103898 (BinaryTree.node 6562920455583
      (BinaryTree.node 6560703861696 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6715823938576 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      6859718942646 (BinaryTree.node 6817334196826 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 6917066586011 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      7386286463495 (BinaryTree.node 7179831000727 (BinaryTree.node 7112103653617 (BinaryTree.node
      7096546723479 (BinaryTree.node 7023146117240 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 7116563332135 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 7245815848030 (BinaryTree.node 7208108310997 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 7263476292043 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 7539750893400 (BinaryTree.node 7527233501546 (BinaryTree.node 7443916336908
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7531240712849 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 7660888832639 (BinaryTree.node 7643011284125
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7688143187764 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 8244001809515 (BinaryTree.node 8105213194677
      (BinaryTree.node 7895761806868 (BinaryTree.node 7883705975637 (BinaryTree.node 7831331578138
      (BinaryTree.node 7771704441838 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 7890520549811 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      7939677214669 (BinaryTree.node 7902604083254 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 8050368494780 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      8147908058538 (BinaryTree.node 8130527737584 (BinaryTree.node 8130494898484 (BinaryTree.node
      8119815487344 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      8145432482297 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 8175396402166
      (BinaryTree.node 8153913099324 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      8194473862268 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 8632613945935
      (BinaryTree.node 8515405675461 (BinaryTree.node 8261905920897 (BinaryTree.node 8255575586913
      (BinaryTree.node 8247548589665 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8320285779778 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      8540625789323 (BinaryTree.node 8536343838493 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 8563273740126 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      8738311785900 (BinaryTree.node 8666138245448 (BinaryTree.node 8663161204857 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 8692336553825 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 8819292318719 (BinaryTree.node 8782296811257 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 8874589318293 (BinaryTree.nil) (BinaryTree.nil)))))))
      (BinaryTree.node 10491380592289 (BinaryTree.node 9590726430117 (BinaryTree.node 9164251577443
      (BinaryTree.node 9031649481755 (BinaryTree.node 9005503155108 (BinaryTree.node 8992654378755
      (BinaryTree.node 8955459538516 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 9018207667708 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      9086466817986 (BinaryTree.node 9074603872507 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 9123019435056 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      9475441594401 (BinaryTree.node 9302116433795 (BinaryTree.node 9209412991198 (BinaryTree.node
      9189048021134 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      9436208735663 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 9538235341717
      (BinaryTree.node 9511022724202 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      9573059144013 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 10118798525915
      (BinaryTree.node 9873428697392 (BinaryTree.node 9820054472406 (BinaryTree.node 9760918192086
      (BinaryTree.node 9643504759974 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 9855611029450 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      10006503196544 (BinaryTree.node 9977124441201 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 10099928600345 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      10345385547751 (BinaryTree.node 10304353774986 (BinaryTree.node 10241852742594
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 10309418762475 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 10368202351337 (BinaryTree.node 10348856104719
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 10489898829255 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 11457711917759 (BinaryTree.node 11046905263235
      (BinaryTree.node 10780926015265 (BinaryTree.node 10641422161996 (BinaryTree.node
      10515313144381 (BinaryTree.node 10492027869634 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 10760027828948 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 10839366074714 (BinaryTree.node 10804584750375 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 10861755001700 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 11238786704256 (BinaryTree.node 11114178177951 (BinaryTree.node
      11111066486279 (BinaryTree.node 11082193416400 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 11213125979128 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 11328248927785 (BinaryTree.node 11315401813243 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 11423189366148 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 11777005391692 (BinaryTree.node 11686400185800 (BinaryTree.node
      11674374290619 (BinaryTree.node 11544447944874 (BinaryTree.node 11490852401451
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 11677599115159
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 11694778018781 (BinaryTree.node
      11692700570754 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 11749531355527
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 11988020208367 (BinaryTree.node
      11889271398198 (BinaryTree.node 11800528599089 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 11923699210542 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      12077618946573 (BinaryTree.node 12063983851679 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 12084161950816 (BinaryTree.nil) (BinaryTree.nil))))))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1867 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 1867 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 1867)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 1867)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 1867 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 1867 _ hchk.1.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = base + ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs, add_assoc]; exact congrArg (base + ·)
            (by push_cast; rw [add_zsmul, one_zsmul])
      cases i with
      | zero => exact ⟨hd.1, hvn, by simpa using hjn', hchk.1.2⟩
      | succ i' =>
        have hrec := ih hd.1 base (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 1867 s45Zero) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 229 1143 1354 1796, 0),
      (s45Deg2 1734 709 1398 1738, 0), (s45Deg2 320 331 1408 471, 1183),
      (s45Deg2 697 1585 214 1376, 1674), (s45Deg2 1739 149 415 14, 878),
      (s45Deg2 788 1770 1001 622, 258), (s45Deg2 1336 1465 1056 1047, 762),
      (s45Deg2 648 126 570 990, 529), (s45Deg2 659 775 993 841, 756), (s45Deg2 220 1717 351 1177,
      301), (s45Deg2 449 1413 1465 1573, 1314), (s45Deg2 4 1420 1553 998, 654),
      (s45Deg2 1256 905 800 962, 192), (s45Deg2 41 366 756 1794, 1712),
      (s45Deg2 186 1078 1550 1381, 882), (s45Deg2 1008 657 664 616, 190),
      (s45Deg2 1479 556 226 1116, 361), (s45Deg2 540 544 129 41, 1394), (s45Deg2 207 1729 723 760,
      731), (s45Deg2 667 372 1510 512, 1419), (s45Deg2 116 652 982 655, 984),
      (s45Deg2 852 967 1837 1182, 1746), (s45Deg2 285 1623 321 160, 365),
      (s45Deg2 1200 792 1851 455, 953), (s45Deg2 1726 1815 943 559, 922),
      (s45Deg2 709 1059 1546 350, 1322), (s45Deg2 1797 199 550 1813, 709),
      (s45Deg2 909 1242 1443 277, 417), (s45Deg2 260 486 284 724, 1528), (s45Deg2 32 1444 1816 647,
      1577), (s45Deg2 1754 1719 228 11, 1051), (s45Deg2 1758 101 1350 1740, 733),
      (s45Deg2 1365 1584 1165 686, 1410), (s45Deg2 1833 1226 945 1349, 39),
      (s45Deg2 999 1159 1403 611, 948), (s45Deg2 391 1360 365 484, 188),
      (s45Deg2 594 1052 1821 615, 1456), (s45Deg2 1140 150 1504 1615, 9),
      (s45Deg2 1694 1829 1071 1158, 1576), (s45Deg2 1111 1361 1649 1499, 1441),
      (s45Deg2 1420 1311 336 1259, 1591), (s45Deg2 1855 441 1227 1331, 1483),
      (s45Deg2 1355 207 31 1456, 1544), (s45Deg2 1403 1482 245 1008, 1629),
      (s45Deg2 213 624 797 1211, 1639), (s45Deg2 1504 1795 617 1214, 1114),
      (s45Deg2 1127 1049 198 1533, 33), (s45Deg2 1082 1462 1160 664, 1258),
      (s45Deg2 558 363 413 1832, 676), (s45Deg2 1035 300 1322 1247, 1225),
      (s45Deg2 1594 1021 910 589, 920), (s45Deg2 592 1688 1057 353, 1519),
      (s45Deg2 411 1771 1216 618, 925), (s45Deg2 1393 1202 855 1805, 1578),
      (s45Deg2 16 1131 1784 70, 38), (s45Deg2 903 1200 1476 1266, 1266),
      (s45Deg2 956 1678 1214 1156, 1102), (s45Deg2 846 1584 1078 473, 1792),
      (s45Deg2 1574 651 1836 396, 1319), (s45Deg2 173 307 654 1707, 1442), (s45Deg2 1660 64 169 74,
      753), (s45Deg2 1487 1382 760 1113, 1540), (s45Deg2 555 1008 923 541, 1745),
      (s45Deg2 214 115 231 313, 1718), (s45Deg2 437 1571 1242 1465, 1799),
      (s45Deg2 1133 333 1812 1508, 563), (s45Deg2 724 24 804 599, 1080),
      (s45Deg2 1080 965 497 1157, 2), (s45Deg2 388 1193 1497 459, 569), (s45Deg2 916 999 1182 1375,
      412), (s45Deg2 1067 1782 1158 1537, 567), (s45Deg2 983 1151 357 1079, 746),
      (s45Deg2 369 1232 1610 1401, 274), (s45Deg2 531 372 1275 1335, 1057),
      (s45Deg2 11 596 715 1429, 1243), (s45Deg2 1115 1332 1588 1315, 108),
      (s45Deg2 73 388 1285 1363, 611), (s45Deg2 612 1388 1663 1062, 1727),
      (s45Deg2 848 690 661 1249, 311), (s45Deg2 1800 918 1413 1385, 609),
      (s45Deg2 58 1162 763 1653, 809), (s45Deg2 1341 66 1681 1611, 133), (s45Deg2 543 1418 747 202,
      1547), (s45Deg2 1050 301 373 1331, 1817), (s45Deg2 1392 1829 15 733, 1809),
      (s45Deg2 1457 1602 373 1593, 650), (s45Deg2 1689 472 205 791, 124),
      (s45Deg2 601 1617 1330 1311, 168), (s45Deg2 1657 1104 1555 283, 597),
      (s45Deg2 79 316 1240 600, 920), (s45Deg2 639 1517 1763 1773, 451),
      (s45Deg2 802 1550 1443 255, 392), (s45Deg2 1156 1114 1269 1809, 849),
      (s45Deg2 68 1866 1346 654, 1009), (s45Deg2 943 208 453 72, 1209), (s45Deg2 289 88 709 211,
      1864), (s45Deg2 1136 805 147 1054, 647), (s45Deg2 144 1553 1019 1093, 777),
      (s45Deg2 1407 1319 986 859, 1717), (s45Deg2 567 1309 1844 1449, 117),
      (s45Deg2 935 645 1151 1760, 1045), (s45Deg2 178 229 950 170, 1777),
      (s45Deg2 218 1453 332 480, 10), (s45Deg2 698 491 582 1755, 1675), (s45Deg2 378 1636 1610 452,
      375), (s45Deg2 1215 1320 772 1043, 1069), (s45Deg2 176 623 98 615, 717),
      (s45Deg2 1098 944 1833 860, 226), (s45Deg2 711 598 989 777, 1147), (s45Deg2 1062 714 233 917,
      93), (s45Deg2 1246 818 477 1660, 1646), (s45Deg2 1427 435 520 904, 94),
      (s45Deg2 1500 1380 1806 144, 1722), (s45Deg2 108 298 343 1635, 86),
      (s45Deg2 335 954 726 1583, 80), (s45Deg2 1410 299 110 906, 1148), (s45Deg2 1279 1580 162 165,
      1269), (s45Deg2 966 771 1434 925, 1587), (s45Deg2 0 567 1175 555, 1696),
      (s45Deg2 1208 137 196 1842, 540), (s45Deg2 1102 1623 502 394, 1619),
      (s45Deg2 906 12 1296 1589, 416), (s45Deg2 147 1375 989 937, 971), (s45Deg2 1155 251 239 1612,
      579), (s45Deg2 117 1655 903 1461, 843), (s45Deg2 1687 1603 75 1669, 453),
      (s45Deg2 907 889 45 141, 550), (s45Deg2 493 197 855 598, 1265), (s45Deg2 548 1453 61 836,
      1143), (s45Deg2 1639 1304 68 1237, 423), (s45Deg2 255 759 260 775, 689),
      (s45Deg2 1540 566 296 386, 511), (s45Deg2 1696 1523 1629 1855, 1271),
      (s45Deg2 1009 1700 1395 1342, 927), (s45Deg2 472 969 44 316, 985),
      (s45Deg2 540 1737 1323 1765, 701), (s45Deg2 1222 978 500 1103, 1416),
      (s45Deg2 1784 958 404 1194, 1597), (s45Deg2 1689 144 824 1174, 1755), (s45Deg1 1460 0, 0),
      (s45Deg2 1689 144 1043 693, 0), (s45Deg2 1784 958 1463 673, 1731),
      (s45Deg2 1222 978 1367 764, 1845), (s45Deg2 540 1737 544 102, 389),
      (s45Deg2 472 969 1823 1551, 1661), (s45Deg2 1009 1700 472 525, 745),
      (s45Deg2 1696 1523 238 12, 436), (s45Deg2 1540 566 1571 1481, 728),
      (s45Deg2 255 759 1607 1092, 410), (s45Deg2 1639 1304 1799 630, 1392),
      (s45Deg2 548 1453 1806 1031, 711), (s45Deg2 493 197 1012 1269, 998),
      (s45Deg2 907 889 1822 1726, 206), (s45Deg2 1687 1603 1792 198, 605),
      (s45Deg2 117 1655 964 406, 876), (s45Deg2 1155 251 1628 255, 1639),
      (s45Deg2 147 1375 878 930, 1240), (s45Deg2 906 12 571 278, 783),
      (s45Deg2 1102 1623 1365 1473, 216), (s45Deg2 1208 137 1671 25, 317), (s45Deg2 0 567 692 1312,
      783), (s45Deg2 966 771 433 942, 523), (s45Deg2 1279 1580 1705 1702, 1280),
      (s45Deg2 1410 299 1757 961, 1023), (s45Deg2 335 954 1141 284, 132),
      (s45Deg2 108 298 1524 232, 161), (s45Deg2 1500 1380 61 1723, 436),
      (s45Deg2 1427 435 1347 963, 1127), (s45Deg2 1246 818 1390 207, 855),
      (s45Deg2 1062 714 1634 950, 1201), (s45Deg2 711 598 878 1090, 513),
      (s45Deg2 1098 944 34 1007, 1027), (s45Deg2 176 623 1769 1252, 531),
      (s45Deg2 1215 1320 1095 824, 1114), (s45Deg2 378 1636 257 1415, 94),
      (s45Deg2 698 491 1285 112, 619), (s45Deg2 218 1453 1535 1387, 218),
      (s45Deg2 178 229 917 1697, 901), (s45Deg2 935 645 716 107, 906), (s45Deg2 567 1309 23 418,
      522), (s45Deg2 1407 1319 881 1008, 242), (s45Deg2 144 1553 848 774, 433),
      (s45Deg2 1136 805 1720 813, 1440), (s45Deg2 289 88 1158 1656, 297),
      (s45Deg2 943 208 1414 1795, 1265), (s45Deg2 68 1866 521 1213, 812),
      (s45Deg2 1156 1114 598 58, 1862), (s45Deg2 802 1550 424 1612, 921), (s45Deg2 639 1517 104 94,
      224), (s45Deg2 79 316 627 1267, 1463), (s45Deg2 1657 1104 312 1584, 1639),
      (s45Deg2 601 1617 537 556, 843), (s45Deg2 1689 472 1662 1076, 1645),
      (s45Deg2 1457 1602 1494 274, 1732), (s45Deg2 1392 1829 1852 1134, 1439),
      (s45Deg2 1050 301 1494 536, 126), (s45Deg2 543 1418 1120 1665, 947),
      (s45Deg2 1341 66 186 256, 993), (s45Deg2 58 1162 1104 214, 1157), (s45Deg2 1800 918 454 482,
      551), (s45Deg2 848 690 1206 618, 1614), (s45Deg2 612 1388 204 805, 1177),
      (s45Deg2 73 388 582 504, 1255), (s45Deg2 1115 1332 279 552, 1098), (s45Deg2 11 596 1152 438,
      631), (s45Deg2 531 372 592 532, 882), (s45Deg2 369 1232 257 466, 959),
      (s45Deg2 983 1151 1510 788, 1153), (s45Deg2 1067 1782 709 330, 1481),
      (s45Deg2 916 999 685 492, 94), (s45Deg2 388 1193 370 1408, 1543), (s45Deg2 1080 965 1370 710,
      668), (s45Deg2 724 24 1063 1268, 1449), (s45Deg2 1133 333 55 359, 1519),
      (s45Deg2 437 1571 625 402, 1268), (s45Deg2 214 115 1636 1554, 706),
      (s45Deg2 555 1008 944 1326, 1124), (s45Deg2 1487 1382 1107 754, 1231),
      (s45Deg2 1660 64 1698 1793, 174), (s45Deg2 173 307 1213 160, 669), (s45Deg2 1574 651 31 1471,
      49), (s45Deg2 846 1584 789 1394, 1508), (s45Deg2 956 1678 653 711, 1758),
      (s45Deg2 903 1200 391 601, 654), (s45Deg2 16 1131 83 1797, 126), (s45Deg2 1393 1202 1012 62,
      1356), (s45Deg2 411 1771 651 1249, 138), (s45Deg2 592 1688 810 1514, 98),
      (s45Deg2 1594 1021 957 1278, 282), (s45Deg2 1035 300 545 620, 965), (s45Deg2 558 363 1454 35,
      765), (s45Deg2 1082 1462 707 1203, 426), (s45Deg2 1127 1049 1669 334, 140),
      (s45Deg2 1504 1795 1250 653, 512), (s45Deg2 213 624 1070 656, 1519),
      (s45Deg2 1403 1482 1622 859, 33), (s45Deg2 1355 207 1836 411, 1722),
      (s45Deg2 1855 441 640 536, 671), (s45Deg2 1420 1311 1531 608, 991),
      (s45Deg2 1111 1361 218 368, 229), (s45Deg2 1694 1829 796 709, 1297),
      (s45Deg2 1140 150 363 252, 787), (s45Deg2 594 1052 46 1252, 327),
      (s45Deg2 391 1360 1502 1383, 350), (s45Deg2 999 1159 464 1256, 696),
      (s45Deg2 1833 1226 922 518, 943), (s45Deg2 1365 1584 702 1181, 67),
      (s45Deg2 1758 101 517 127, 1706), (s45Deg2 1754 1719 1639 1856, 1143),
      (s45Deg2 32 1444 51 1220, 941), (s45Deg2 260 486 1583 1143, 502), (s45Deg2 909 1242 424 1590,
      1490), (s45Deg2 1797 199 1317 54, 916), (s45Deg2 709 1059 321 1517, 967),
      (s45Deg2 1726 1815 924 1308, 1174), (s45Deg2 1200 792 16 1412, 1780),
      (s45Deg2 285 1623 1546 1707, 335), (s45Deg2 852 967 30 685, 64), (s45Deg2 116 652 885 1212,
      1694), (s45Deg2 667 372 357 1355, 108), (s45Deg2 207 1729 1144 1107, 465),
      (s45Deg2 540 544 1738 1826, 1086), (s45Deg2 1479 556 1641 751, 1649),
      (s45Deg2 1008 657 1203 1251, 715), (s45Deg2 186 1078 317 486, 1732), (s45Deg2 41 366 1111 73,
      1199), (s45Deg2 1256 905 1067 905, 698), (s45Deg2 4 1420 314 869, 456),
      (s45Deg2 449 1413 402 294, 731), (s45Deg2 220 1717 1516 690, 82), (s45Deg2 659 775 874 1026,
      1855), (s45Deg2 648 126 1297 877, 680), (s45Deg2 1336 1465 811 820, 54),
      (s45Deg2 788 1770 866 1245, 1659), (s45Deg2 1739 149 1452 1853, 146),
      (s45Deg2 697 1585 1653 491, 764), (s45Deg2 320 331 459 1396, 1293),
      (s45Deg2 1734 709 469 129, 71), (s45Deg2 229 1143 513 71, 1808)]
  have hfc_chk : chkChainIn (s45Deg2 229 1143 1354 1796) fullChain s45Zero = true := by
    decide +kernel
  have hfc_len : fullChain.length = 279 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 280 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      (k : ℤ) • g0 ∧ sieve45BSTMem bstDgs (sieve45DivPack 1867 dc) = true := by
    intro k hk; cases k with
    | zero => exact ⟨s45Zero, hM.1, by rw [hM.2.1, Nat.cast_zero, zero_zsmul], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ s45Zero = (0 : J45 (ZMod 1867)) + ((0 : ℕ) : ℤ) • g0 := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero]
      rcases hchkChainIn (s45Deg2 229 1143 1354 1796) g0 hvg0 rfl fullChain s45Zero 0 0 hfc_chk hM.1
          h0z j hj with ⟨dc, hvdc, hjdc, hmem_dc⟩
      rw [zero_add, Nat.zero_add] at hjdc; exact ⟨dc, hvdc, hjdc, hmem_dc⟩
  let segs : List (Bool × ℕ × Sieve45YTree) := [(true, 0, [(false, 5), (false, 5), (false, 5),
      (false, 25), (false, 578), (false, 0), (false, 0), (false, 275), (false, 608)]), (false, 9,
      [(false, 261)]), (true, 10, [(false, 598), (false, 0), (false, 0), (false, 0), (false, 642),
      (false, 0), (false, 0), (false, 340)]), (false, 18, [(false, 809), (false, 0)]), (true, 20,
      [(false, 2), (false, 0), (false, 147), (false, 0), (false, 314), (false, 923)]), (false, 26,
      [(false, 760)]), (true, 27, [(false, 52), (false, 0)]), (false, 29, [(false, 739), (false,
      0), (false, 0)]), (true, 32, [(false, 574), (false, 0), (false, 918)]), (false, 35, [(false,
      903), (false, 0), (false, 669)]), (true, 38, [(false, 793)]), (false, 39, [(false, 757)]),
      (true, 40, [(true, 0x1b7019e0153000000000000000001b100000000013701db0000005303330237), (true,
      0x27400f20370035c02dc000002cf0000024601bc02b902ca), (false, 770), (false, 0), (false, 0),
      (false, 0), (false, 0)]), (false, 77, [(false, 434), (false, 0), (false, 141), (false, 182),
      (false, 0)]), (true, 82, [(false, 50), (false, 0), (false, 0), (false, 0), (false, 0),
      (false, 714), (false, 0), (false, 0), (false, 302), (false, 0), (false, 0), (false, 362)]),
      (false, 94, [(false, 39), (false, 487), (false, 0), (false, 101), (false, 0)]), (true, 99,
      [(false, 17), (false, 239)]), (false, 101, [(false, 446)]), (true, 102, [(false, 326),
      (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)]), (false, 108, [(false, 660),
      (false, 612), (false, 349), (false, 465), (false, 0), (false, 777)]), (true, 114, [(false,
      243), (false, 0)]), (false, 116, [(false, 321), (false, 0), (false, 0), (false, 145), (false,
      0)]), (true, 121, [(false, 882)]), (false, 122, [(false, 57), (false, 0), (false, 0), (false,
      0), (false, 306), (false, 0), (false, 417), (false, 0)]), (true, 130, [(false, 660), (false,
      0), (false, 0)]), (false, 133, [(false, 80)]), (true, 134, [(false, 872), (false, 0), (false,
      0)]), (false, 137, [(false, 879)]), (true, 138, [(false, 755), (false, 0), (false, 0),
      (false, 0), (false, 156), (false, 0), (false, 880), (false, 122), (false, 0)]), (false, 147,
      [(false, 831)]), (true, 148, [(false, 578), (false, 448), (false, 396)]), (false, 151,
      [(false, 353), (false, 766), (false, 258), (false, 38), (false, 120), (false, 0), (false,
      354), (false, 0), (false, 233), (false, 833), (false, 0), (false, 0), (false, 417)]), (true,
      164, [(false, 477), (false, 0), (false, 0), (false, 0), (false, 691), (false, 683), (false,
      852), (false, 0)]), (false, 172, [(false, 232), (false, 0), (false, 0), (false, 152), (false,
      0), (false, 864), (false, 487), (false, 0), (false, 0), (false, 0), (false, 226), (false,
      92), (false, 0), (false, 0)]), (true, 186, [(false, 614), (false, 0), (false, 249), (false,
      0), (false, 0), (false, 0)]), (false, 192, [(false, 320), (false, 133), (false, 0)]), (true,
      195, [(false, 594), (false, 0)]), (false, 197, [(false, 677), (false, 0), (false, 308),
      (false, 0), (false, 0), (false, 402), (false, 294), (false, 0), (false, 0), (false, 0),
      (false, 0)]), (true, 208, [(false, 917), (false, 0), (false, 0), (false, 0), (false, 0)]),
      (false, 213, [(false, 57), (false, 0), (false, 0), (false, 0)]), (true, 217, [(false, 126),
      (false, 0), (false, 0)]), (false, 220, [(false, 220), (false, 497)]), (true, 222, [(false,
      194)]), (false, 223, [(false, 263), (false, 0), (false, 0), (false, 556), (false, 831)]),
      (true, 228, [(false, 418), (false, 315), (false, 766), (false, 811), (false, 0), (false,
      237)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 1867 6293 747 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 234) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 0 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 234) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree
        1867 6293 747 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 234 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 1867 6293 747 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
    clear * -; intro xs; induction xs with
    | nil => intro pos hc _ hlo' hhi'; simp only [Nat.beq_eq] at hc; omega
    | cons hd tl ih =>
      intro pos hc ha hlo' hhi'
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc ha
      rcases hc with ⟨rfl, hctl⟩
      by_cases hlt : x.val < hd.2.1 + sieve45YTreeLen hd.2.2
      · exact ⟨hd, hlo', hlt, ha.1⟩
      · exact ih (hd.2.1 + sieve45YTreeLen hd.2.2) hctl ha.2 (Nat.le_of_not_lt hlt) hhi'
  rcases hfind_seg segs 0 hcov_segs hall_segs hlo hhi with ⟨⟨w_seg, cx_seg, yt_seg⟩, hcx0, hcx1,
      hyt_ok⟩
  rcases hComb.2.2.2.2.2.2.2.2.2 1867 6293 747 h2 valid toJ hM
      (by
          decide)
            (by
                decide) w_seg (if w_seg then bst else bstDgs) cx_seg yt_seg hyt_ok x y W hy hs hcx0
                  hcx1 hW with ⟨d, hvd, hjd, hmem⟩
  cases w_seg with
  | false =>
    rw [if_neg Bool.false_ne_true] at hmem
    rcases hex_in a0 ha0_lt with ⟨dc, hvdc, hjdc, hmem_dc⟩
    have hd_eq : dc = d := hM.2.2.2.2.2.1 dc d hvdc hvd (hjdc.trans (hphi_m.symm.trans hjd.symm))
    rw [← hd_eq, hmem_dc] at hmem; cases hmem
  | true =>
    rw [if_pos rfl] at hmem
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1867 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 1867 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
