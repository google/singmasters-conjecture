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
# Mordell–Weil Sieve Stage 1 Batch24 (Pillar 6)

Proves `sieve45_stage1_batch_24` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch24`). -/
theorem sieve45_stage1_batch_24 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 309 ≤ x.val) (hhi : x.val < 617) :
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
      BinaryTree.node 74513260041 (BinaryTree.node 39939870783 (BinaryTree.node 17736918693
      (BinaryTree.node 8216412902 (BinaryTree.node 5717276265 (BinaryTree.node 1701968365
      (BinaryTree.node 1171273390 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3249058480
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6852993385 (BinaryTree.node 5930170406
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 6956202858 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 12218069489 (BinaryTree.node 10894846460 (BinaryTree.node
      9551263583 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 10958964672 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 12537887089 (BinaryTree.node 12292048357 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 13698419952 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 25605588927 (BinaryTree.node 21263769079 (BinaryTree.node 20770354849
      (BinaryTree.node 17900180607 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 21114048232
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 23833895324 (BinaryTree.node 21506924854
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 24011905492 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 29847624415 (BinaryTree.node 28569028054 (BinaryTree.node
      27016958963 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 29234301997 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 31469136152 (BinaryTree.node 30299423432 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 32549930244 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 64857531232 (BinaryTree.node 45191610405 (BinaryTree.node 43389207036
      (BinaryTree.node 41356413798 (BinaryTree.node 40752137424 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 42217092401 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 44251425058
      (BinaryTree.node 43723097372 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 44337340228
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 53586657857 (BinaryTree.node 45992141667
      (BinaryTree.node 45327046739 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 50506656893
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 58475755806 (BinaryTree.node 57101900622
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 60351776503 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 70646982557 (BinaryTree.node 68300445515
      (BinaryTree.node 67756327824 (BinaryTree.node 66301562896 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 67782039296 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 70279897296
      (BinaryTree.node 69852953506 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 70416063270
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 72676884911 (BinaryTree.node 72181071645
      (BinaryTree.node 71697872563 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 72483494899
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 73461985389 (BinaryTree.node 72978995789
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node 115925562455
      (BinaryTree.node 99833336381 (BinaryTree.node 84700631707 (BinaryTree.node 76859856991
      (BinaryTree.node 75307465498 (BinaryTree.node 74743735822 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 76643918640 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 78858208872
      (BinaryTree.node 77378447608 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 82587926240
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 89206784788 (BinaryTree.node 88058007346
      (BinaryTree.node 84807999241 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 88570481443
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 94653637467 (BinaryTree.node 91573329033
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 95745959667 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 104267934338 (BinaryTree.node 102110177248
      (BinaryTree.node 100908607550 (BinaryTree.node 100822451292 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 101770910698 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      102943078925 (BinaryTree.node 102538230395 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      103803875980 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 106934124526
      (BinaryTree.node 104407906492 (BinaryTree.node 104377367813 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 105220420503 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      113691107750 (BinaryTree.node 106995635831 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      114772525297 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 130803500410
      (BinaryTree.node 121326064090 (BinaryTree.node 119554304481 (BinaryTree.node 118143246271
      (BinaryTree.node 116187860586 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 118986297004
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 120312045550 (BinaryTree.node
      119846913521 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 121148510732 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 124354470413 (BinaryTree.node 123896000723
      (BinaryTree.node 123653397334 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 124046262808
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 127259948259 (BinaryTree.node
      124390093759 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 129084437308 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 139405192293 (BinaryTree.node 134265492068
      (BinaryTree.node 132868436705 (BinaryTree.node 132622425249 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 134200937398 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      136943352740 (BinaryTree.node 135608812153 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      138204065254 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 143458369917
      (BinaryTree.node 141911219840 (BinaryTree.node 140977213800 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 142418005790 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      144455971872 (BinaryTree.node 143989035874 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (74513260041, 507,
      481) (BinaryTree.node (39939870783, 196, 270) (BinaryTree.node (17736918693, 110,
      122) (BinaryTree.node (8216412902, 393, 197) (BinaryTree.node (5717276265, 392,
      565) (BinaryTree.node (1701968365, 332, 576) (BinaryTree.node (1171273390, 83,
      256) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3249058480, 38,
      339) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6852993385, 220,
      165) (BinaryTree.node (5930170406, 314,
      324) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6956202858, 365,
      548) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (12218069489, 156,
      472) (BinaryTree.node (10894846460, 244, 354) (BinaryTree.node (9551263583, 448,
      438) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (10958964672, 81,
      41) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12537887089, 235,
      61) (BinaryTree.node (12292048357, 373,
      529) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (13698419952, 485,
      288) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (25605588927, 33,
      378) (BinaryTree.node (21263769079, 451, 132) (BinaryTree.node (20770354849, 306,
      238) (BinaryTree.node (17900180607, 411,
      118) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (21114048232, 467,
      22) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (23833895324, 300,
      346) (BinaryTree.node (21506924854, 468,
      386) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (24011905492, 484,
      332) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (29847624415, 230,
      0) (BinaryTree.node (28569028054, 66, 582) (BinaryTree.node (27016958963, 20,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (29234301997, 501,
      200) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (31469136152, 32,
      6) (BinaryTree.node (30299423432, 175,
      601) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (32549930244, 418,
      160) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (64857531232, 6,
      0) (BinaryTree.node (45191610405, 341, 573) (BinaryTree.node (43389207036, 450,
      325) (BinaryTree.node (41356413798, 461, 119) (BinaryTree.node (40752137424, 191,
      453) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (42217092401, 279,
      554) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (44251425058, 486,
      537) (BinaryTree.node (43723097372, 363,
      131) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (44337340228, 354,
      392) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (53586657857, 149,
      286) (BinaryTree.node (45992141667, 164, 589) (BinaryTree.node (45327046739, 416,
      603) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (50506656893, 212,
      200) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (58475755806, 229,
      256) (BinaryTree.node (57101900622, 465,
      513) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (60351776503, 474,
      127) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (70646982557, 18,
      0) (BinaryTree.node (68300445515, 498, 524) (BinaryTree.node (67756327824, 183,
      578) (BinaryTree.node (66301562896, 510,
      424) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (67782039296, 2,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (70279897296, 95,
      558) (BinaryTree.node (69852953506, 151,
      226) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (70416063270, 56,
      557) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (72676884911, 508,
      132) (BinaryTree.node (72181071645, 248, 98) (BinaryTree.node (71697872563, 28,
      45) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (72483494899, 17,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (73461985389, 497,
      340) (BinaryTree.node (72978995789, 277,
      22) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (115925562455,
      24, 201) (BinaryTree.node (99833336381, 109, 21) (BinaryTree.node (84700631707, 372,
      234) (BinaryTree.node (76859856991, 27, 544) (BinaryTree.node (75307465498, 374,
      585) (BinaryTree.node (74743735822, 469,
      525) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (76643918640, 524,
      203) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (78858208872, 15,
      0) (BinaryTree.node (77378447608, 523,
      110) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (82587926240, 443,
      238) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (89206784788, 426,
      126) (BinaryTree.node (88058007346, 60, 169) (BinaryTree.node (84807999241, 51,
      212) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (88570481443, 217,
      207) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (94653637467, 313,
      71) (BinaryTree.node (91573329033, 376,
      162) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (95745959667, 182,
      23) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (104267934338, 198,
      205) (BinaryTree.node (102110177248, 325, 459) (BinaryTree.node (100908607550, 39,
      270) (BinaryTree.node (100822451292, 171,
      408) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (101770910698, 75,
      556) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (102943078925, 246,
      456) (BinaryTree.node (102538230395, 116,
      155) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (103803875980, 64,
      11) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (106934124526, 29,
      535) (BinaryTree.node (104407906492, 334, 556) (BinaryTree.node (104377367813, 339,
      60) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (105220420503, 329,
      585) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (113691107750, 493,
      263) (BinaryTree.node (106995635831, 396,
      41) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (114772525297, 255,
      588) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (130803500410, 400,
      552) (BinaryTree.node (121326064090, 225, 247) (BinaryTree.node (119554304481, 492,
      297) (BinaryTree.node (118143246271, 505, 253) (BinaryTree.node (116187860586, 84,
      367) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (118986297004, 398,
      334) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (120312045550, 321,
      130) (BinaryTree.node (119846913521, 241,
      504) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (121148510732, 41,
      159) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (124354470413, 141,
      389) (BinaryTree.node (123896000723, 74, 346) (BinaryTree.node (123653397334, 57,
      512) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (124046262808, 58,
      12) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (127259948259, 114,
      44) (BinaryTree.node (124390093759, 219,
      251) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (129084437308, 272,
      529) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (139405192293, 146,
      414) (BinaryTree.node (134265492068, 281, 290) (BinaryTree.node (132868436705, 152,
      228) (BinaryTree.node (132622425249, 290,
      594) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (134200937398, 444,
      346) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (136943352740, 132,
      53) (BinaryTree.node (135608812153, 77,
      105) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (138204065254, 160,
      415) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (143458369917, 193,
      126) (BinaryTree.node (141911219840, 487, 280) (BinaryTree.node (140977213800, 293,
      98) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (142418005790, 309,
      315) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (144455971872, 46,
      0) (BinaryTree.node (143989035874, 442,
      68) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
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
  have hyt_0 : sieve45CheckM1Tree 617 362 247 true bst 309 ([(true,
      0x8600000059013100000000005c00b100440000000000b000220047001c), (true,
      0xad00070000000000000105000000f10110000000a40000000d003a000000e7), (true,
      0x42000000000041009300fe00bd00000000012100c30071010b000000cd), (true,
      0x2400000000012b0092003e007b0102000000000000002b0045004400160000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x8600000059013100000000005c00b100440000000000b000220047001c), (true,
      0xad00070000000000000105000000f10110000000a40000000d003a000000e7), (true,
      0x42000000000041009300fe00bd00000000012100c30071010b000000cd), (true,
      0x2400000000012b0092003e007b0102000000000000002b0045004400160000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 617 362 247 true bst 373 ([(true,
      0x9900b000000000000000000042005d000000000000000000000000), (true,
      0x4000fd00e500530095000000c10000003d000001090000003a0000010c), (true,
      0x118008001100000012900000015000000e400c9000a01340000000000000050), (true,
      0x10900000000003e0000000000000000000000000090009a00d400d9008e0000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x9900b000000000000000000042005d000000000000000000000000), (true,
      0x4000fd00e500530095000000c10000003d000001090000003a0000010c), (true,
      0x118008001100000012900000015000000e400c9000a01340000000000000050), (true,
      0x10900000000003e0000000000000000000000000090009a00d400d9008e0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 617 362 247 true bst 437 ([(true,
      0x36000000000000001b0000000000d300000000000000af0000000000570000), (true,
      0x9c00e000000013010500f6005d00000119006b000000780051), (true,
      0xfa0000010d0000000000a70000008b000000000000000000000046), (true,
      0x131012200170000000000b80000005800ba0000004a012f)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x36000000000000001b0000000000d300000000000000af0000000000570000), (true,
      0x9c00e000000013010500f6005d00000119006b000000780051), (true,
      0xfa0000010d0000000000a70000008b000000000000000000000046), (true,
      0x131012200170000000000b80000005800ba0000004a012f)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 617 362 247 true bst 501 ([(true,
      0x980000007200c70000001800000000009e00fe000001310000000000000000), (true,
      0xef006c008d00000000000000f500000000000000000035000000a9), (true,
      0xb200440000007600820000008e000400000131000000030000000000350000), (true,
      0x7500000000001d0000009d0000000000000000000000ae0000005a009c)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x980000007200c70000001800000000009e00fe000001310000000000000000), (true,
      0xef006c008d00000000000000f500000000000000000035000000a9), (true,
      0xb200440000007600820000008e000400000131000000030000000000350000), (true,
      0x7500000000001d0000009d0000000000000000000000ae0000005a009c)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 617 362 247 true bst 565 ([(true,
      0xb6007c010800250000002700000000000a0000000000000000007800000014), (true,
      0x117012500000000000000f200060114000000f9002d00e6007b000000000063), (true,
      0xb4000001310066009400a700e20082000000cd0000010000550000), (false, 0), (false, 0), (false,
      5), (false, 5)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0xb6007c010800250000002700000000000a0000000000000000007800000014), (true,
      0x117012500000000000000f200060114000000f9002d00e6007b000000000063), (true,
      0xb4000001310066009400a700e20082000000cd0000010000550000), (false, 0), (false, 0), (false,
      5), (false, 5)]) = 52 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (362 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 617 d) = true := by
    by_cases hxc_0 : x.val < 373
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 309 ([(true,
                    0x8600000059013100000000005c00b100440000000000b000220047001c), (true,
                    0xad00070000000000000105000000f10110000000a40000000d003a000000e7), (true,
                    0x42000000000041009300fe00bd00000000012100c30071010b000000cd), (true,
                    0x2400000000012b0092003e007b0102000000000000002b0045004400160000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 437
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 373 ([(true,
                    0x9900b000000000000000000042005d000000000000000000000000), (true,
                    0x4000fd00e500530095000000c10000003d000001090000003a0000010c), (true,
                    0x118008001100000012900000015000000e400c9000a01340000000000000050), (true,
                    0x10900000000003e0000000000000000000000000090009a00d400d9008e0000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 501
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 437 ([(true,
                    0x36000000000000001b0000000000d300000000000000af0000000000570000), (true,
                    0x9c00e000000013010500f6005d00000119006b000000780051), (true,
                    0xfa0000010d0000000000a70000008b000000000000000000000046), (true,
                    0x131012200170000000000b80000005800ba0000004a012f)]) hyt_2 x y W hy hs
                      (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 565
    · exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 501 ([(true,
                    0x980000007200c70000001800000000009e00fe000001310000000000000000), (true,
                    0xef006c008d00000000000000f500000000000000000035000000a9), (true,
                    0xb200440000007600820000008e000400000131000000030000000000350000), (true,
                    0x7500000000001d0000009d0000000000000000000000ae0000005a009c)]) hyt_3 x y W hy
                    hs (by omega) (by rw [hytlen_3]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 617 362 247 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 565 ([(true,
                    0xb6007c010800250000002700000000000a0000000000000000007800000014), (true,
                    0x117012500000000000000f200060114000000f9002d00e6007b000000000063), (true,
                    0xb4000001310066009400a700e20082000000cd0000010000550000), (false, 0), (false,
                    0), (false, 5), (false, 5)]) hyt_4 x y W hy hs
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
