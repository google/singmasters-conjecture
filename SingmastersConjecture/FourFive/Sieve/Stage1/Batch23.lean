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
# Mordell–Weil Sieve Stage 1 Batch23 (Pillar 6)

Proves `sieve45_stage1_batch_23` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch23`). -/
theorem sieve45_stage1_batch_23 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 617) [Fact (Nat.Prime 617)] [Fact ((5 : ZMod 617) ≠ 0)]
    (h2 : (2 : ZMod 617) ≠ 0)
    (x y W : ZMod 617)
    (hy : y ^ 2 = (curvePoly45 (ZMod 617)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 617)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 617 h2 0 + m 1 • sieve45BasisModP 617 h2 1 +
      m 2 • sieve45BasisModP 617 h2 2 + m 3 • sieve45BasisModP 617 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 617)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 309) :
    Nat.testBit
      0x18045a2ef1f78e3a60ad5d784c2f28715b16717a2814286a5222a77651250ef11600815a38739a91ca5391c58c5191e7329009d5f42c86baac05971a42f7bd37b147 ((((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ)).toNat) = true :=
  by
  rcases hArith 617 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 617 h2 0
  set P1 := sieve45BasisModP 617 h2 1
  set P2 := sieve45BasisModP 617 h2 2
  set P3 := sieve45BasisModP 617 h2 3
  have hkr_0 : sieve45LinComb 617 (362) (0) (0) (6154) = s45Zero := by decide +kernel
  have hk0 : (362 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (6154 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 617 h2 valid toJ hM (362) (0) (0) (6154)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 617 (0) (362) (0) (119098) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (362 : ℤ) • P1 + (0 : ℤ) • P2 + (119098 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 617 h2 valid toJ hM (0) (362) (0) (119098)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 617 (0) (0) (362) (87966) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (362 : ℤ) • P2 + (87966 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 617 h2 valid toJ hM (0) (0) (362) (87966)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 617 (0) (0) (0) (190050) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (190050 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 617 h2 valid toJ hM (0) (0) (0) (190050)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 617 (0) (0) (0) (362) = s45Deg2 326 296 431 291 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 617 h2 valid toJ hM (0) (0) (0) (362)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 326 296 431 291) := hdg_0.1
  set g0 : J45 (ZMod 617) := toJ (s45Deg2 326 296 431 291)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (362 : ℤ) • P3 := hdg_0.2
  have hord0 : (525 : ℤ) • g0 = 0 := by
    have hlin : (525 : ℤ) • g0 = (0 : ℤ) • ((362 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (6154 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (362 : ℤ) • P1 + (0 : ℤ) • P2 +
        (119098 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (362 : ℤ) • P2 +
        (87966 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (190050 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ)).toNat
  have ha0_lt : a0 < 525 := by
    have hnn : 0 ≤ ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ) <
        (525 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 +
        m 3) % (525 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 +
        m 3) (525 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (525 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (362 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (362 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((362 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (6154 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (362 : ℤ) • P1 + (0 : ℤ) • P2 + (119098 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (362 : ℤ) • P2 + (87966 : ℤ) • P3) + (-m 0 + -m 1 +
        -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (190050 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q3_chk : (sieve45DivCanonical 617 (sieve45Nsmul 617 175 (s45Deg2 326 296 431 291)) &&
      !(sieve45DivEq (sieve45Nsmul 617 175 (s45Deg2 326 296 431 291)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (175 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 617 (sieve45Nsmul 617 175 (s45Deg2 326 296 431 291)) hnz_q3_chk.1
    rcases hComb.2.2.1 617 h2 valid toJ hM 175
        (by decide) (s45Deg2 326 296 431 291) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 617 175 (s45Deg2 326 296 431 291)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 617 175 (s45Deg2 326 296 431 291)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 617 (sieve45Nsmul 617 105 (s45Deg2 326 296 431 291)) &&
      !(sieve45DivEq (sieve45Nsmul 617 105 (s45Deg2 326 296 431 291)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (105 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 617 (sieve45Nsmul 617 105 (s45Deg2 326 296 431 291)) hnz_q5_chk.1
    rcases hComb.2.2.1 617 h2 valid toJ hM 105
        (by decide) (s45Deg2 326 296 431 291) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 617 105 (s45Deg2 326 296 431 291)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 617 105 (s45Deg2 326 296 431 291)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 617 (sieve45Nsmul 617 75 (s45Deg2 326 296 431 291)) &&
      !(sieve45DivEq (sieve45Nsmul 617 75 (s45Deg2 326 296 431 291)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (75 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 617 (sieve45Nsmul 617 75 (s45Deg2 326 296 431 291)) hnz_q7_chk.1
    rcases hComb.2.2.1 617 h2 valid toJ hM 75
        (by decide) (s45Deg2 326 296 431 291) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 617 75 (s45Deg2 326 296 431 291)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 617 75 (s45Deg2 326 296 431 291)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 525 → q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 525 := Nat.le_of_dvd (by omega) hqd
    have hprod : 525 = 3 * 5 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 : ℕ, d0 < 525 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 525 / Nat.gcd d0 525
    have hg_dvd : Nat.gcd d0 525 ∣ 525 := Nat.gcd_dvd_right d0 525
    have hg_lt : Nat.gcd d0 525 < 525 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 525)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 525 = 525 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 525 := dvd_trans hqd ⟨Nat.gcd d0 525, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 525 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 525 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 525 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 525) * k := by rw [hqt]; ring
        _ = 525 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (525 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 525) o0 := by
          have hpos : 0 < Nat.gcd d0 525 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 525) := by
          have hpos : 0 < Nat.gcd d0 525 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 525 * (t * (d0 / Nat.gcd d0 525)) = Nat.gcd d0 525 * (o0 * k) := by
            calc Nat.gcd d0 525 * (t * (d0 / Nat.gcd d0 525)) = t * (Nat.gcd d0 525 *
                (d0 / Nat.gcd d0 525)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 525)]
              _ = 525 * k := hk
              _ = (o0 * Nat.gcd d0 525) * k := by rw [ho_mul]
              _ = Nat.gcd d0 525 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 525
    have hr0_lt : r0 < 525 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 525
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((525 * ((t * d0) / 525) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((525 * ((t * d0) / 525) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (525 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 525 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 525
      have h1 : q * (t * d0) = 525 * (q * ((t * d0) / 525)) + q * r0 := by
        calc q * (t * d0) = q * (525 * ((t * d0) / 525) + r0) := by conv_lhs => rw [← hdiv]
          _ = 525 * (q * ((t * d0) / 525)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 525), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 175 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 175 = 525 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (175 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((525 : ℤ) • g0) +
            (175 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (175 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 175)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (175 : ℤ) = (525 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (525 : ℤ) + (175 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (175 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (175 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (175 : ℤ)) + (175 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (525 : ℤ) + (175 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 105 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 105 = 525 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (105 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((525 : ℤ) • g0) +
            (105 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (105 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 105)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (105 : ℤ) = (525 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (525 : ℤ) + (105 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (105 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (105 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (105 : ℤ)) + (105 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (525 : ℤ) + (105 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hdvd_sq : 75 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 75 = 525 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (75 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((525 : ℤ) • g0) +
            (75 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (75 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 75)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (75 : ℤ) = (525 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (525 : ℤ) + (75 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (75 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (75 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (75 : ℤ)) + (75 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (525 : ℤ) + (75 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 525 → v0 < 525 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (525 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (525 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (525 : ℤ) < (525 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 525 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (525 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (525 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (525 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (525 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 617 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 617 a2 b2 w
        match Nat.beq r.1 617 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 617 a2 b2 w).1 617 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 617 a2 b2 w).1 ≠ 617 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 617 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 617)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 617 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 326 296 431 291, 0), (s45Deg2 49 588 353 288,
      0), (s45Deg2 527 314 154 398, 233), (s45Deg2 71 599 193 317, 253), (s45Deg2 448 410 165 215,
      544), (s45Deg2 413 498 75 276, 39), (s45Deg2 499 124 512 251, 515), (s45Deg2 177 355 420 243,
      494), (s45Deg2 451 170 581 200, 96), (s45Deg2 444 12 488 515, 383), (s45Deg2 130 527 429 392,
      586), (s45Deg2 79 130 569 226, 388), (s45Deg2 198 588 15 57, 54), (s45Deg2 103 414 448 17,
      559), (s45Deg2 341 8 450 335, 280), (s45Deg2 363 361 78 274, 218), (s45Deg2 181 501 363 308,
      526), (s45Deg2 62 390 475 300, 136), (s45Deg2 360 35 475 50, 58), (s45Deg2 507 359 12 115,
      249), (s45Deg2 355 50 411 274, 73), (s45Deg2 539 417 165 448, 372)]
  have hbaby_chk : chkChain (s45Deg2 326 296 431 291) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 23 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 326 296 431 291) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 617 (s45Deg2 150 257 543 300) && sieve45DivEq (stepAdd
      (getBaby 22) (s45Deg2 326 296 431 291) 107) (s45Deg2 150 257 543 300)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 150 257 543 300) ∧ toJ (s45Deg2 150 257 543 300) =
      (23 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 22) (s45Deg2 326 296 431 291) 107 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 617 _ hstepB_chk.1
    rcases hgetBaby 22 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 22) (s45Deg2 326 296 431 291) 107 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 150 257 543 300, 0), (s45Deg2 347 169 3 615,
      0), (s45Deg2 267 334 166 120, 397), (s45Deg2 398 27 603 483, 518), (s45Deg2 461 277 201 242,
      346), (s45Deg2 150 542 350 211, 369), (s45Deg2 12 597 456 351, 533), (s45Deg2 87 31 372 425,
      69), (s45Deg2 428 127 357 319, 490), (s45Deg2 146 136 44 127, 557), (s45Deg2 265 49 270 68,
      372), (s45Deg2 118 433 548 100, 43), (s45Deg2 483 536 433 490, 216), (s45Deg2 327 253 578 43,
      333), (s45Deg2 47 222 339 116, 3), (s45Deg2 122 447 499 250, 160), (s45Deg2 106 223 159 501,
      524), (s45Deg2 457 480 288 158, 356), (s45Deg2 528 286 24 537, 3), (s45Deg2 123 239 403 0,
      502), (s45Deg2 46 135 551 189, 422), (s45Deg2 360 35 142 567, 584)]
  have hgiant_chk : chkChain (s45Deg2 150 257 543 300) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 23 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((23 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((23 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 150 257 543 300) ((23 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 74071849410 (BinaryTree.node 40419497673 (BinaryTree.node 16484796129
      (BinaryTree.node 8465201620 (BinaryTree.node 2144653244 (BinaryTree.node 1197267494
      (BinaryTree.node 703998582 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1745383293 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 5717276265 (BinaryTree.node 3249058480 (BinaryTree.node 3000405005
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6956202858
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 13394905460 (BinaryTree.node 10469077614
      (BinaryTree.node 9551263583 (BinaryTree.node 8706161758 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 13197155518 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 15008392390 (BinaryTree.node 13628395806 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 15164199195 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      27413316069 (BinaryTree.node 22546899551 (BinaryTree.node 21263769079 (BinaryTree.node
      20922508091 (BinaryTree.node 20770354849 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 22403626875 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 25652271071
      (BinaryTree.node 23697776841 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 25803564990
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 37788948345 (BinaryTree.node 30536088570
      (BinaryTree.node 30299423432 (BinaryTree.node 29234301997 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 31102592803 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 40203962423 (BinaryTree.node 39678693314 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 40264056804 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      59004276394 (BinaryTree.node 50506656893 (BinaryTree.node 45228892759 (BinaryTree.node
      42142697979 (BinaryTree.node 41843165617 (BinaryTree.node 40953241479 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 45191610405 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 47583447091 (BinaryTree.node 47044751947 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 48158800674 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 55953600638 (BinaryTree.node 53301108558 (BinaryTree.node 52921425936
      (BinaryTree.node 52355968744 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 55424391840 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 57237571741
      (BinaryTree.node 56589559931 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 58475755806
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 67782039296 (BinaryTree.node
      64388818494 (BinaryTree.node 60709361709 (BinaryTree.node 60514129136 (BinaryTree.node
      59261619581 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 60766648002
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 64587806603 (BinaryTree.node 64515396036
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 64857531232 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 71075500223 (BinaryTree.node 70279897296 (BinaryTree.node
      68516208490 (BinaryTree.node 67797583576 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 70416063270 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 73658233807
      (BinaryTree.node 71466611837 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 73693642487
      (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node 106995635831 (BinaryTree.node
      87925903845 (BinaryTree.node 80467040824 (BinaryTree.node 77362775390 (BinaryTree.node
      76643918640 (BinaryTree.node 75064716497 (BinaryTree.node 74880143172 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 77070380144 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 77947620746 (BinaryTree.node 77403748462 (BinaryTree.node
      77378447608 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 79039113620
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 85695985596 (BinaryTree.node 84646004846
      (BinaryTree.node 84450650505 (BinaryTree.node 83705788318 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 84700631707 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 86155777252 (BinaryTree.node 85898428911 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 86684049328 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      103316825337 (BinaryTree.node 97577049327 (BinaryTree.node 89735891410 (BinaryTree.node
      89206784788 (BinaryTree.node 88570481443 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 92804174994 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 99968189237
      (BinaryTree.node 98115704053 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 100607943673
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 104895912468 (BinaryTree.node
      104407906492 (BinaryTree.node 104108088965 (BinaryTree.node 103789420251 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 104740711113 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 105240455686 (BinaryTree.node 104956115811
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 105481548342 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 126142999897 (BinaryTree.node 119356363984
      (BinaryTree.node 114057771415 (BinaryTree.node 109227553167 (BinaryTree.node 107938190855
      (BinaryTree.node 107371283765 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 111650504191 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      114624197646 (BinaryTree.node 114431170185 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      115925562455 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 122756292787
      (BinaryTree.node 121326064090 (BinaryTree.node 121148510732 (BinaryTree.node 119508098509
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 122613287335
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 123896000723 (BinaryTree.node
      123314318897 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 125927880846 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 137155130085 (BinaryTree.node 132942165169
      (BinaryTree.node 131814403471 (BinaryTree.node 131531585996 (BinaryTree.node 127259948259
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 131962986982
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 135608812153 (BinaryTree.node
      134839438851 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 136694961624 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 143015572182 (BinaryTree.node 140977213800
      (BinaryTree.node 139425383865 (BinaryTree.node 138307189219 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 142159746199 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 143495698895 (BinaryTree.node 143414987753 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 143962494896 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (74071849410, 228,
      261) (BinaryTree.node (40419497673, 488, 611) (BinaryTree.node (16484796129, 135,
      282) (BinaryTree.node (8465201620, 473, 322) (BinaryTree.node (2144653244, 90,
      195) (BinaryTree.node (1197267494, 178, 388) (BinaryTree.node (703998582, 479,
      17) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1745383293, 176,
      425) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5717276265, 392,
      565) (BinaryTree.node (3249058480, 38, 339) (BinaryTree.node (3000405005, 499,
      442) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6956202858, 365,
      548) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (13394905460, 13,
      0) (BinaryTree.node (10469077614, 118, 241) (BinaryTree.node (9551263583, 448,
      438) (BinaryTree.node (8706161758, 283,
      214) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (13197155518, 417,
      410) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (15008392390, 170,
      237) (BinaryTree.node (13628395806, 282,
      563) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (15164199195, 356,
      234) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (27413316069, 495,
      591) (BinaryTree.node (22546899551, 406, 91) (BinaryTree.node (21263769079, 451,
      132) (BinaryTree.node (20922508091, 266, 480) (BinaryTree.node (20770354849, 306,
      238) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (22403626875, 206,
      361) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (25652271071, 89,
      102) (BinaryTree.node (23697776841, 276,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (25803564990, 188,
      111) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (37788948345, 462,
      76) (BinaryTree.node (30536088570, 140, 453) (BinaryTree.node (30299423432, 175,
      601) (BinaryTree.node (29234301997, 501,
      200) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (31102592803, 310,
      460) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (40203962423, 31,
      219) (BinaryTree.node (39678693314, 98,
      229) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (40264056804, 85,
      99) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (59004276394, 413,
      58) (BinaryTree.node (50506656893, 212, 200) (BinaryTree.node (45228892759, 386,
      150) (BinaryTree.node (42142697979, 150, 401) (BinaryTree.node (41843165617, 419,
      450) (BinaryTree.node (40953241479, 268,
      460) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (45191610405, 341,
      573) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (47583447091, 223,
      586) (BinaryTree.node (47044751947, 237,
      423) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (48158800674, 312,
      366) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (55953600638, 99,
      53) (BinaryTree.node (53301108558, 12, 0) (BinaryTree.node (52921425936, 514,
      369) (BinaryTree.node (52355968744, 405,
      30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (55424391840, 438,
      239) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (57237571741, 8,
      0) (BinaryTree.node (56589559931, 308,
      305) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (58475755806, 229,
      256) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (67782039296, 2,
      0) (BinaryTree.node (64388818494, 16, 0) (BinaryTree.node (60709361709, 380,
      456) (BinaryTree.node (60514129136, 79, 73) (BinaryTree.node (59261619581, 144,
      90) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (60766648002, 395,
      481) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (64587806603, 166,
      104) (BinaryTree.node (64515396036, 21,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (64857531232, 6,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (71075500223, 480,
      183) (BinaryTree.node (70279897296, 95, 558) (BinaryTree.node (68516208490, 1,
      0) (BinaryTree.node (67797583576, 317,
      237) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (70416063270, 56,
      557) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (73658233807, 34,
      328) (BinaryTree.node (71466611837, 137,
      513) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (73693642487, 388,
      468) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (106995635831, 396,
      41) (BinaryTree.node (87925903845, 455, 84) (BinaryTree.node (80467040824, 224,
      453) (BinaryTree.node (77362775390, 208, 409) (BinaryTree.node (76643918640, 524,
      203) (BinaryTree.node (75064716497, 207, 0) (BinaryTree.node (74880143172, 430,
      262) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (77070380144, 278,
      74) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (77947620746, 382,
      561) (BinaryTree.node (77403748462, 342, 139) (BinaryTree.node (77378447608, 523,
      110) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (79039113620, 421,
      416) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (85695985596, 453,
      481) (BinaryTree.node (84646004846, 446, 198) (BinaryTree.node (84450650505, 145,
      571) (BinaryTree.node (83705788318, 482,
      553) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (84700631707, 372,
      234) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (86155777252, 112,
      69) (BinaryTree.node (85898428911, 381,
      114) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (86684049328, 296,
      516) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (103316825337, 106,
      261) (BinaryTree.node (97577049327, 302, 490) (BinaryTree.node (89735891410, 87,
      150) (BinaryTree.node (89206784788, 426, 126) (BinaryTree.node (88570481443, 217,
      207) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (92804174994, 120,
      445) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (99968189237, 184,
      0) (BinaryTree.node (98115704053, 288,
      488) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (100607943673, 236,
      515) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (104895912468, 440,
      380) (BinaryTree.node (104407906492, 334, 556) (BinaryTree.node (104108088965, 192,
      248) (BinaryTree.node (103789420251, 201,
      104) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (104740711113, 37,
      547) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (105240455686, 475,
      311) (BinaryTree.node (104956115811, 494,
      219) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (105481548342, 427,
      191) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (126142999897, 437,
      0) (BinaryTree.node (119356363984, 337, 209) (BinaryTree.node (114057771415, 215,
      401) (BinaryTree.node (109227553167, 159, 591) (BinaryTree.node (107938190855, 111,
      354) (BinaryTree.node (107371283765, 63,
      362) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (111650504191,
      404, 86) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (114624197646, 385,
      54) (BinaryTree.node (114431170185, 49,
      465) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (115925562455, 24,
      201) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (122756292787, 319,
      526) (BinaryTree.node (121326064090, 225, 247) (BinaryTree.node (121148510732, 41,
      159) (BinaryTree.node (119508098509, 436,
      504) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (122613287335,
      119, 111) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (123896000723, 74,
      346) (BinaryTree.node (123314318897, 36,
      252) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (125927880846, 123,
      130) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (137155130085, 265,
      518) (BinaryTree.node (132942165169, 369, 295) (BinaryTree.node (131814403471, 481,
      168) (BinaryTree.node (131531585996, 243, 600) (BinaryTree.node (127259948259, 114,
      44) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (131962986982, 108,
      108) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (135608812153, 77,
      105) (BinaryTree.node (134839438851, 203,
      599) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (136694961624, 52,
      534) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (143015572182, 435,
      171) (BinaryTree.node (140977213800, 293, 98) (BinaryTree.node (139425383865, 101,
      364) (BinaryTree.node (138307189219, 305,
      520) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (142159746199, 26,
      443) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (143495698895, 371,
      94) (BinaryTree.node (143414987753, 349,
      42) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (143962494896, 347,
      436) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 23)) (getBaby (c0 % 23)) w0
          Nat.beq pk pk' && Nat.blt c0 525 && Nat.testBit
            0x18045a2ef1f78e3a60ad5d784c2f28715b16717a2814286a5222a77651250ef11600815a38739a91ca5391c58c5191e7329009d5f42c86baac05971a42f7bd37b147 c0 &&
            sieve45DivCanonical 617 dc && Nat.beq (sieve45DivPack 617 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        525 ∧ Nat.testBit
        0x18045a2ef1f78e3a60ad5d784c2f28715b16717a2814286a5222a77651250ef11600815a38739a91ca5391c58c5191e7329009d5f42c86baac05971a42f7bd37b147 c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 617 dc = pk := by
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
          have hc0_lt : c0 < 525 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 23 < 23 := by omega
          have hb_lt : c0 % 23 < 23 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 23) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 23) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 617 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((23 * (c0 / 23) : ℕ) : ℤ) + ((c0 % 23 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 23
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 617 362 247 true bst 0 ([(true,
      0xf7002f0025000000b5011300000114004a0019000500050005), (true,
      0x12f002800870000009300000000000000000046007c001100c100000000006f), (true,
      0xd700860000000000310066000001170000000b0000003700000000), (true,
      0xbe000000090000005c00a0000000bd00b8003f000000fd00000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true, 0xf7002f0025000000b5011300000114004a0019000500050005),
      (true, 0x12f002800870000009300000000000000000046007c001100c100000000006f), (true,
      0xd700860000000000310066000001170000000b0000003700000000), (true,
      0xbe000000090000005c00a0000000bd00b8003f000000fd00000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 617 362 247 true bst 64 ([(true,
      0x35000000000000000001110000000000000000007900400000009a00a10000), (true,
      0xd800d100f3006a0000002a000000000000000000000000000000000118), (true,
      0x1090000000000000000000001330052005d00b600af0000000000000000005a), (true,
      0x21000000d600b100000067001e00c80000012000c8000000db0000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x35000000000000000001110000000000000000007900400000009a00a10000), (true,
      0xd800d100f3006a0000002a000000000000000000000000000000000118), (true,
      0x1090000000000000000000001330052005d00b600af0000000000000000005a), (true,
      0x21000000d600b100000067001e00c80000012000c8000000db0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 617 362 247 true bst 128 ([(true,
      0x111008c000000f7000000f80000004d0016000000e4002d0000000000000068), (true,
      0x5a0072000000000000000000000040000000000034012500370082001c0000), (true,
      0xb5000000a800fc0000000000c5000000f6010a00f000cf00fd00be00120107), (true,
      0x18000000bc0034001300420000006c00b5000000000083003700730098)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x111008c000000f7000000f80000004d0016000000e4002d0000000000000068), (true,
      0x5a0072000000000000000000000040000000000034012500370082001c0000), (true,
      0xb5000000a800fc0000000000c5000000f6010a00f000cf00fd00be00120107), (true,
      0x18000000bc0034001300420000006c00b5000000000083003700730098)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 617 362 247 true bst 192 ([(true,
      0xd700000000000001210000004b00f100000000000300000000000000000000), (true,
      0xe10000005500180000000000000078009c000000000000000000f80070), (true,
      0xf800720000000000000010000000de007f0000001c000000cb00c300000000), (true,
      0x65000000000000000000c900d2011100fe00e4)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0xd700000000000001210000004b00f100000000000300000000000000000000), (true,
      0xe10000005500180000000000000078009c000000000000000000f80070), (true,
      0xf800720000000000000010000000de007f0000001c000000cb00c300000000), (true,
      0x65000000000000000000c900d2011100fe00e4)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 617 362 247 true bst 256 ([(true,
      0x1500000000007500000006000c0000000000000000000000fa0000000f0000), (true,
      0xe00000000000f300000000000000ab00010000006f000000c60000003a), (true,
      0x122001d00210000000000000000000000800000013300c300000102), (false, 0), (false, 222), (false,
      100), (false, 0), (false, 0)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x1500000000007500000006000c0000000000000000000000fa0000000f0000), (true,
      0xe00000000000f300000000000000ab00010000006f000000c60000003a), (true,
      0x122001d00210000000000000000000000800000013300c300000102), (false, 0), (false, 222), (false,
      100), (false, 0), (false, 0)]) = 53 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (362 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 617 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0xf7002f0025000000b5011300000114004a0019000500050005), (true,
                    0x12f002800870000009300000000000000000046007c001100c100000000006f), (true,
                    0xd700860000000000310066000001170000000b0000003700000000), (true,
                    0xbe000000090000005c00a0000000bd00b8003f000000fd00000000)]) hyt_0 x y W hy hs
                    (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x35000000000000000001110000000000000000007900400000009a00a10000), (true,
                    0xd800d100f3006a0000002a000000000000000000000000000000000118), (true,
                    0x1090000000000000000000001330052005d00b600af0000000000000000005a), (true,
                    0x21000000d600b100000067001e00c80000012000c8000000db0000)]) hyt_1 x y W hy hs
                    (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x111008c000000f7000000f80000004d0016000000e4002d0000000000000068), (true,
                    0x5a0072000000000000000000000040000000000034012500370082001c0000), (true,
                    0xb5000000a800fc0000000000c5000000f6010a00f000cf00fd00be00120107), (true,
                    0x18000000bc0034001300420000006c00b5000000000083003700730098)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0xd700000000000001210000004b00f100000000000300000000000000000000), (true,
                    0xe10000005500180000000000000078009c000000000000000000f80070), (true,
                    0xf800720000000000000010000000de007f0000001c000000cb00c300000000), (true,
                    0x65000000000000000000c900d2011100fe00e4)]) hyt_3 x y W hy hs (by omega)
                    (by rw [hytlen_3]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x1500000000007500000006000c0000000000000000000000fa0000000f0000), (true,
                    0xe00000000000f300000000000000ab00010000006f000000c60000003a), (true,
                    0x122001d00210000000000000000000000800000013300c300000102), (false, 0), (false,
                    222), (false, 100), (false, 0), (false, 0)]) hyt_4 x y W hy hs
                      (by omega) (by rw [hytlen_4]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 617 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 617 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
