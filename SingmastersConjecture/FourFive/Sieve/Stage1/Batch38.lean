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
# Mordell–Weil Sieve Stage 1 Batch38 (Pillar 6)

Proves `sieve45_stage1_batch_38` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch38`). -/
theorem sieve45_stage1_batch_38 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1171) [Fact (Nat.Prime 1171)] [Fact ((5 : ZMod 1171) ≠ 0)]
    (h2 : (2 : ZMod 1171) ≠ 0)
    (x y W : ZMod 1171)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1171)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1171)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1171 h2 0 + m 1 • sieve45BasisModP 1171 h2 1 +
      m 2 • sieve45BasisModP 1171 h2 2 + m 3 • sieve45BasisModP 1171 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1171)⁻¹ * y + 5)
    (hlo : 391 ≤ x.val) (hhi : x.val < 782) :
    Nat.testBit 0x3ffffeffffffffffffffffffffffffff ((((41 : ℤ) * m 0 + (23 : ℤ) * m 1 +
      (17 : ℤ) * m 2 + (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = true :=
  by
  rcases hArith 1171 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1171 h2 0
  set P1 := sieve45BasisModP 1171 h2 1
  set P2 := sieve45BasisModP 1171 h2 2
  set P3 := sieve45BasisModP 1171 h2 3
  have hkr_0 : sieve45LinComb 1171 (5422) (0) (27110) (0) = s45Zero := by decide +kernel
  have hk0 : (5422 : ℤ) • P0 + (0 : ℤ) • P1 + (27110 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1171 h2 valid toJ hM (5422) (0) (27110) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1171 (0) (5422) (21688) (70486) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (5422 : ℤ) • P1 + (21688 : ℤ) • P2 + (70486 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1171 h2 valid toJ hM (0) (5422) (21688) (70486)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1171 (0) (0) (37954) (92174) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (37954 : ℤ) • P2 + (92174 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1171 h2 valid toJ hM (0) (0) (37954) (92174)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1171 (0) (0) (0) (97596) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (97596 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1171 h2 valid toJ hM (0) (0) (0) (97596)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1171 (0) (0) (27110) (65064) = s45Deg2 839 1037 483 740 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1171 h2 valid toJ hM (0) (0) (27110) (65064)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 839 1037 483 740) := hdg_0.1
  set g0 : J45 (ZMod 1171) := toJ (s45Deg2 839 1037 483 740)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (27110 : ℤ) • P2 + (65064 : ℤ) • P3 := hdg_0.2
  have hord0 : (126 : ℤ) • g0 = 0 := by
    have hlin : (126 : ℤ) • g0 = (0 : ℤ) • ((5422 : ℤ) • P0 + (0 : ℤ) • P1 + (27110 : ℤ) • P2 +
        (0 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (5422 : ℤ) • P1 + (21688 : ℤ) • P2 +
        (70486 : ℤ) • P3) + (90 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (37954 : ℤ) • P2 +
        (92174 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (97596 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
      (119 : ℤ) * m 3) % (126 : ℤ)).toNat
  have ha0_lt : a0 < 126 := by
    have hnn : 0 ≤ ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
        (119 : ℤ) * m 3) % (126 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) % (126 : ℤ) <
        (126 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
        (119 : ℤ) * m 3) % (126 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
        (119 : ℤ) * m 3) % (126 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
        (119 : ℤ) * m 3) (126 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (126 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (5422 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (5422 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) • g0) +
        ((m 0) • ((5422 : ℤ) • P0 + (0 : ℤ) • P1 + (27110 : ℤ) • P2 + (0 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (5422 : ℤ) • P1 + (21688 : ℤ) • P2 + (70486 : ℤ) • P3) +
        ((-30 : ℤ) * m 0 + (-17 : ℤ) * m 1 + (-12 : ℤ) * m 2 + (-85 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (37954 : ℤ) • P2 + (92174 : ℤ) • P3) + (m 0 + m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (97596 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1171 (sieve45Nsmul 1171 63 (s45Deg2 839 1037 483 740)) &&
      !(sieve45DivEq (sieve45Nsmul 1171 63 (s45Deg2 839 1037 483 740)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (63 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1171 (sieve45Nsmul 1171 63 (s45Deg2 839 1037 483 740)) hnz_q2_chk.1
    rcases hComb.2.2.1 1171 h2 valid toJ hM 63
        (by decide) (s45Deg2 839 1037 483 740) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1171 63 (s45Deg2 839 1037 483 740)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1171 63 (s45Deg2 839 1037 483 740)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 1171 (sieve45Nsmul 1171 42 (s45Deg2 839 1037 483 740)) &&
      !(sieve45DivEq (sieve45Nsmul 1171 42 (s45Deg2 839 1037 483 740)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (42 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1171 (sieve45Nsmul 1171 42 (s45Deg2 839 1037 483 740)) hnz_q3_chk.1
    rcases hComb.2.2.1 1171 h2 valid toJ hM 42
        (by decide) (s45Deg2 839 1037 483 740) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1171 42 (s45Deg2 839 1037 483 740)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1171 42 (s45Deg2 839 1037 483 740)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 1171 (sieve45Nsmul 1171 18 (s45Deg2 839 1037 483 740)) &&
      !(sieve45DivEq (sieve45Nsmul 1171 18 (s45Deg2 839 1037 483 740)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (18 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 1171 (sieve45Nsmul 1171 18 (s45Deg2 839 1037 483 740)) hnz_q7_chk.1
    rcases hComb.2.2.1 1171 h2 valid toJ hM 18
        (by decide) (s45Deg2 839 1037 483 740) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1171 18 (s45Deg2 839 1037 483 740)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1171 18 (s45Deg2 839 1037 483 740)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 126 → q = 2 ∨ q = 3 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 126 := Nat.le_of_dvd (by omega) hqd
    have hprod : 126 = 2 * 3 * 3 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 : ℕ, d0 < 126 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 126 / Nat.gcd d0 126
    have hg_dvd : Nat.gcd d0 126 ∣ 126 := Nat.gcd_dvd_right d0 126
    have hg_lt : Nat.gcd d0 126 < 126 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 126)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 126 = 126 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 126 := dvd_trans hqd ⟨Nat.gcd d0 126, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 126 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 126 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 126 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 126) * k := by rw [hqt]; ring
        _ = 126 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (126 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 126) o0 := by
          have hpos : 0 < Nat.gcd d0 126 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 126) := by
          have hpos : 0 < Nat.gcd d0 126 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 126 * (t * (d0 / Nat.gcd d0 126)) = Nat.gcd d0 126 * (o0 * k) := by
            calc Nat.gcd d0 126 * (t * (d0 / Nat.gcd d0 126)) = t * (Nat.gcd d0 126 *
                (d0 / Nat.gcd d0 126)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 126)]
              _ = 126 * k := hk
              _ = (o0 * Nat.gcd d0 126) * k := by rw [ho_mul]
              _ = Nat.gcd d0 126 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 126
    have hr0_lt : r0 < 126 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 126
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((126 * ((t * d0) / 126) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((126 * ((t * d0) / 126) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (126 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 126 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 126
      have h1 : q * (t * d0) = 126 * (q * ((t * d0) / 126)) + q * r0 := by
        calc q * (t * d0) = q * (126 * ((t * d0) / 126) + r0) := by conv_lhs => rw [← hdiv]
          _ = 126 * (q * ((t * d0) / 126)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 126), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 63 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 63 = 126 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (63 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((126 : ℤ) • g0) +
            (63 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (63 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 63)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (63 : ℤ) = (126 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (126 : ℤ) + (63 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (63 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (63 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (63 : ℤ)) + (63 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (126 : ℤ) + (63 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 42 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 42 = 126 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (42 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((126 : ℤ) • g0) +
            (42 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (42 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 42)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (42 : ℤ) = (126 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (126 : ℤ) + (42 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (42 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (42 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (42 : ℤ)) + (42 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (126 : ℤ) + (42 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 18 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 18 = 126 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (18 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((126 : ℤ) • g0) +
            (18 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (18 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 18)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (18 : ℤ) = (126 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (126 : ℤ) + (18 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (18 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (18 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (18 : ℤ)) + (18 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (126 : ℤ) + (18 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 126 → v0 < 126 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (126 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (126 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (126 : ℤ) < (126 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 126 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (126 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (126 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (126 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (126 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 1171 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 1171 a2 b2 w
        match Nat.beq r.1 1171 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 1171 a2 b2 w).1 1171 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 1171 a2 b2 w).1 ≠ 1171 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1171 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1171)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1171 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 839 1037 483 740, 0),
      (s45Deg2 342 1131 575 285, 0), (s45Deg2 1133 1144 133 521, 518), (s45Deg2 835 857 307 872,
      1010), (s45Deg2 36 725 469 1044, 908), (s45Deg2 1009 1106 660 938, 571),
      (s45Deg2 895 402 1132 21, 400), (s45Deg2 1106 877 610 335, 603), (s45Deg2 430 863 95 1103,
      1156), (s45Deg2 244 254 282 177, 175), (s45Deg2 625 1128 7 272, 864)]
  have hbaby_chk : chkChain (s45Deg2 839 1037 483 740) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 12 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 839 1037 483 740) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1171 (s45Deg2 1057 855 461 533) && sieve45DivEq (stepAdd
      (getBaby 11) (s45Deg2 839 1037 483 740) 512) (s45Deg2 1057 855 461 533)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 1057 855 461 533) ∧ toJ (s45Deg2 1057 855 461 533) =
      (12 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 11) (s45Deg2 839 1037 483 740) 512 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1171 _ hstepB_chk.1
    rcases hgetBaby 11 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 11) (s45Deg2 839 1037 483 740) 512 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 1057 855 461 533, 0),
      (s45Deg2 947 227 309 598, 0), (s45Deg2 622 739 678 555, 773), (s45Deg2 497 667 306 134,
      1052), (s45Deg2 775 776 684 636, 177), (s45Deg2 1132 806 1014 33, 528),
      (s45Deg2 1112 552 1073 548, 817), (s45Deg2 123 1026 604 1093, 1141),
      (s45Deg2 708 138 389 565, 622), (s45Deg2 1009 1106 511 233, 814)]
  have hgiant_chk : chkChain (s45Deg2 1057 855 461 533) giantTail s45Zero = true := by
    decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 11 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((12 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((12 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 1057 855 461 533) ((12 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 907768560512 (BinaryTree.node 436769004834 (BinaryTree.node 204891679232
      (BinaryTree.node 110667015909 (BinaryTree.node 35274275122 (BinaryTree.node 3032515468
      (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 20132973658
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 54381620537 (BinaryTree.node 35331603876
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 86607792071 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 132379406860 (BinaryTree.node 126026476916
      (BinaryTree.node 110878367872 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 126578375219
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 202519778553 (BinaryTree.node
      194058092209 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      284601367229 (BinaryTree.node 240755510201 (BinaryTree.node 226655063582 (BinaryTree.node
      215588662816 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 229563032555 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 256766031852 (BinaryTree.node 244626440986
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 386321951024
      (BinaryTree.node 336307541852 (BinaryTree.node 288654986623 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 374836879691 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      405684350297 (BinaryTree.node 399789195314 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 630352663652 (BinaryTree.node 512475290902
      (BinaryTree.node 465250332480 (BinaryTree.node 457347071798 (BinaryTree.node 443639842221
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 458422274695 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 481298367937 (BinaryTree.node 474345819192
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 574922399689
      (BinaryTree.node 561711709722 (BinaryTree.node 538756132010 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 563660654999 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      601974111965 (BinaryTree.node 597404356151 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 856484592203 (BinaryTree.node 693012704157
      (BinaryTree.node 670264551190 (BinaryTree.node 638470464480 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 691331292222 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      782490855269 (BinaryTree.node 743278699823 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 892108320736 (BinaryTree.node 859731992965
      (BinaryTree.node 856484987068 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 881409679967
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 906460977146 (BinaryTree.node
      898910414029 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node
      1423490720567 (BinaryTree.node 1150721468442 (BinaryTree.node 1000501960817 (BinaryTree.node
      974142109876 (BinaryTree.node 925400065827 (BinaryTree.node 921263047651 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 960647831653 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 983000397113 (BinaryTree.node 975450854338 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 989803757022 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      1073950571497 (BinaryTree.node 1025426968367 (BinaryTree.node 1022180171753 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1039117967403 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1138632162461 (BinaryTree.node 1099420302635 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1306989574841 (BinaryTree.node
      1243440053824 (BinaryTree.node 1190580942948 (BinaryTree.node 1188900071951 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1211646952882 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1279937602221 (BinaryTree.node 1251557746436 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1369435096334 (BinaryTree.node
      1320199956462 (BinaryTree.node 1318251834817 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1343156269912 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1416661217992 (BinaryTree.node 1400613986603 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))) (BinaryTree.node 1666323246068 (BinaryTree.node 1507076058355
      (BinaryTree.node 1476228653889 (BinaryTree.node 1438272244053 (BinaryTree.node 1424565623558
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1445143983968 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1495590100456 (BinaryTree.node 1482123429024
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1637286225406
      (BinaryTree.node 1593256416505 (BinaryTree.node 1545604979752 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1625146623126 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1655257817094 (BinaryTree.node 1652348981745 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1771034361608 (BinaryTree.node
      1749533282836 (BinaryTree.node 1679392957747 (BinaryTree.node 1677020364566 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1687852385343 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 1755886271998 (BinaryTree.node 1755332950055 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1846637013928 (BinaryTree.node
      1827530615155 (BinaryTree.node 1771245351873 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 1846579158438 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      1878879233540 (BinaryTree.node 1861778198708 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (907768560512, 108,
      0) (BinaryTree.node (436769004834, 11, 0) (BinaryTree.node (204891679232, 121,
      745) (BinaryTree.node (110667015909, 117, 221) (BinaryTree.node (35274275122, 7,
      0) (BinaryTree.node (3032515468, 45, 176) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20132973658, 95,
      1038) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (54381620537, 72,
      0) (BinaryTree.node (35331603876, 109,
      1167) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (86607792071, 106,
      1138) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (132379406860, 34,
      79) (BinaryTree.node (126026476916, 30, 986) (BinaryTree.node (110878367872, 93,
      28) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (126578375219, 15,
      426) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (202519778553, 23,
      17) (BinaryTree.node (194058092209, 113,
      996) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (284601367229,
      10, 0) (BinaryTree.node (240755510201, 22, 17) (BinaryTree.node (226655063582, 73,
      89) (BinaryTree.node (215588662816, 48,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (229563032555, 99,
      306) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (256766031852, 43,
      37) (BinaryTree.node (244626440986, 101,
      250) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (386321951024,
      29, 739) (BinaryTree.node (336307541852, 112, 764) (BinaryTree.node (288654986623, 56,
      1077) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (374836879691, 120,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (405684350297, 58,
      795) (BinaryTree.node (399789195314, 62,
      840) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (630352663652,
      88, 1106) (BinaryTree.node (512475290902, 44, 1041) (BinaryTree.node (465250332480, 94,
      746) (BinaryTree.node (457347071798, 98, 1104) (BinaryTree.node (443639842221, 77,
      112) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (458422274695, 2,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (481298367937, 122,
      1031) (BinaryTree.node (474345819192, 69,
      292) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (574922399689,
      55, 214) (BinaryTree.node (561711709722, 65, 128) (BinaryTree.node (538756132010, 8,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (563660654999, 59,
      1083) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (601974111965, 76,
      46) (BinaryTree.node (597404356151, 86,
      352) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (856484592203,
      51, 682) (BinaryTree.node (693012704157, 125, 66) (BinaryTree.node (670264551190, 37,
      764) (BinaryTree.node (638470464480, 91,
      63) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (691331292222, 19,
      673) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (782490855269, 21,
      28) (BinaryTree.node (743278699823, 41,
      657) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (892108320736,
      36, 0) (BinaryTree.node (859731992965, 66, 589) (BinaryTree.node (856484987068, 12,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (881409679967, 84,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (906460977146, 79,
      917) (BinaryTree.node (898910414029, 46,
      954) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (1423490720567,
      124, 970) (BinaryTree.node (1150721468442, 110, 186) (BinaryTree.node (1000501960817, 42,
      7) (BinaryTree.node (974142109876, 18, 513) (BinaryTree.node (925400065827, 100,
      254) (BinaryTree.node (921263047651, 102,
      999) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (960647831653, 24,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (983000397113, 80,
      530) (BinaryTree.node (975450854338, 47,
      918) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (989803757022, 90,
      881) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1073950571497, 87,
      997) (BinaryTree.node (1025426968367, 75, 73) (BinaryTree.node (1022180171753, 60,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1039117967403, 52,
      953) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1138632162461, 85,
      569) (BinaryTree.node (1099420302635, 105,
      11) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1306989574841,
      71, 341) (BinaryTree.node (1243440053824, 35, 1141) (BinaryTree.node (1190580942948, 107,
      786) (BinaryTree.node (1188900071951, 1,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1211646952882, 89,
      316) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1279937602221, 50,
      332) (BinaryTree.node (1251557746436, 38,
      701) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1369435096334,
      82, 412) (BinaryTree.node (1320199956462, 61, 928) (BinaryTree.node (1318251834817, 67,
      752) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1343156269912, 118,
      295) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1416661217992, 32,
      658) (BinaryTree.node (1400613986603, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (1666323246068,
      78, 303) (BinaryTree.node (1507076058355, 6, 0) (BinaryTree.node (1476228653889, 68,
      420) (BinaryTree.node (1438272244053, 49, 286) (BinaryTree.node (1424565623558, 28,
      503) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1445143983968, 115,
      1085) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1495590100456, 97,
      1127) (BinaryTree.node (1482123429024, 64,
      545) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1637286225406,
      25, 973) (BinaryTree.node (1593256416505, 70, 869) (BinaryTree.node (1545604979752, 14,
      968) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1625146623126, 83,
      731) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1655257817094, 53,
      912) (BinaryTree.node (1652348981745, 27,
      833) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1771034361608,
      33, 95) (BinaryTree.node (1749533282836, 92, 719) (BinaryTree.node (1679392957747, 103,
      202) (BinaryTree.node (1677020364566, 5,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1687852385343, 13,
      266) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1755886271998, 96,
      0) (BinaryTree.node (1755332950055, 111,
      165) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1846637013928,
      119, 161) (BinaryTree.node (1827530615155, 54, 335) (BinaryTree.node (1771245351873, 9,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1846579158438, 17,
      449) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1878879233540, 81,
      224) (BinaryTree.node (1861778198708, 31,
      174) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 12)) (getBaby (c0 % 12)) w0
          Nat.beq pk pk' && Nat.blt c0 126 && Nat.testBit 0x3ffffeffffffffffffffffffffffffff c0 &&
            sieve45DivCanonical 1171 dc && Nat.beq (sieve45DivPack 1171 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 126 ∧ Nat.testBit 0x3ffffeffffffffffffffffffffffffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1171 dc = pk := by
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
          have hc0_lt : c0 < 126 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 12 < 11 := by omega
          have hb_lt : c0 % 12 < 12 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 12) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 12) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1171 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((12 * (c0 / 12) : ℕ) : ℤ) + ((c0 % 12 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 12
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 1171 5422 937 true bst 391 ([(true,
      0x1de0000022100000063002c000000c5000001c902270000000000000124), (true,
      0x20d000000000134004b00000000000000120066014b0000000001f1), (true,
      0x8e000d0000000001e10000009b017e022d022e004a00000000019700b8), (true,
      0x4f0000014b0090021e000400000135000000000000000001c2010e01bf0000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x1de0000022100000063002c000000c5000001c902270000000000000124), (true,
      0x20d000000000134004b00000000000000120066014b0000000001f1), (true,
      0x8e000d0000000001e10000009b017e022d022e004a00000000019700b8), (true,
      0x4f0000014b0090021e000400000135000000000000000001c2010e01bf0000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1171 5422 937 true bst 455 ([(true,
      0x15d000001cc000000c1000001fb0000000000d6000000e401ee024600ea), (true,
      0x18c000000000000000001d90196004a0232000001620000000000a10000), (true,
      0xba02480137000001050000013d018e0000010e012f00650000003f), (true,
      0x220051001301310000016d00640000010b0137017c0000023a022401520000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x15d000001cc000000c1000001fb0000000000d6000000e401ee024600ea), (true,
      0x18c000000000000000001d90196004a0232000001620000000000a10000), (true,
      0xba02480137000001050000013d018e0000010e012f00650000003f), (true,
      0x220051001301310000016d00640000010b0137017c0000023a022401520000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1171 5422 937 true bst 519 ([(true,
      0x10f000000040000000d016d021c0000000000c30227014a000000000054), (true,
      0x8800670226004c00000000005300000145000000ed000d000000e40000005e), (true,
      0x15d019801d500af00eb012f020d005400fc0000000000000000000001300018), (true,
      0xfc01e5000001280212014200000000021801e700000000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x10f000000040000000d016d021c0000000000c30227014a000000000054), (true,
      0x8800670226004c00000000005300000145000000ed000d000000e40000005e), (true,
      0x15d019801d500af00eb012f020d005400fc0000000000000000000001300018), (true,
      0xfc01e5000001280212014200000000021801e700000000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1171 5422 937 true bst 583 ([(true,
      0x8b000000330000000e0175007d000000000000000002110000000001360000), (true,
      0x17501c6000001a40000000001e90000008900d900d3000001cc00000167), (true,
      0xf401a00000000001d401b1010f000001fd0049000001be00a0015b0000), (true,
      0x19300000000018e018300000000024502260000000001d601d1015701830000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x8b000000330000000e0175007d000000000000000002110000000001360000), (true,
      0x17501c6000001a40000000001e90000008900d900d3000001cc00000167), (true,
      0xf401a00000000001d401b1010f000001fd0049000001be00a0015b0000), (true,
      0x19300000000018e018300000000024502260000000001d601d1015701830000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1171 5422 937 true bst 647 ([(true,
      0x1d7000000000079018e0056000000000000015801c6012b0000000000000000), (true,
      0x16d005c00000000023801d70000000000d800000000000000cf00000172002d), (true,
      0x2801710151000001650000000000000000002c0000000001a401f20070), (true,
      0x1ca00260000021801ee0089000000000000000000ee02070000)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x1d7000000000079018e0056000000000000015801c6012b0000000000000000), (true,
      0x16d005c00000000023801d70000000000d800000000000000cf00000172002d), (true,
      0x2801710151000001650000000000000000002c0000000001a401f20070), (true,
      0x1ca00260000021801ee0089000000000000000000ee02070000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1171 5422 937 true bst 711 ([(true,
      0x15400e900bd00140000021a000000c000000000003e009c000001d100000000), (true,
      0x2170000000000df010a0000018300000000001400a201f2000000090200), (true,
      0x153000000ce0000023301fb000000510000007c00370000009a00280000), (true,
      0x216013f0000003f000001d00000000001a3012e0000017a000000c000000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x15400e900bd00140000021a000000c000000000003e009c000001d100000000), (true,
      0x2170000000000df010a0000018300000000001400a201f2000000090200), (true,
      0x153000000ce0000023301fb000000510000007c00370000009a00280000), (true,
      0x216013f0000003f000001d00000000001a3012e0000017a000000c000000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1171 5422 937 true bst 775 ([(false, 0), (false, 0), (false,
      351), (false, 0), (false, 358), (false, 0), (false, 0)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(false, 0), (false, 0), (false, 351), (false, 0), (false, 358),
      (false, 0), (false, 0)]) = 7 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (5422 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1171 d) = true := by
    by_cases hxc_0 : x.val < 455
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 391 ([(true,
                    0x1de0000022100000063002c000000c5000001c902270000000000000124), (true,
                    0x20d000000000134004b00000000000000120066014b0000000001f1), (true,
                    0x8e000d0000000001e10000009b017e022d022e004a00000000019700b8), (true,
                    0x4f0000014b0090021e000400000135000000000000000001c2010e01bf0000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 519
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 455 ([(true,
                    0x15d000001cc000000c1000001fb0000000000d6000000e401ee024600ea), (true,
                    0x18c000000000000000001d90196004a0232000001620000000000a10000), (true,
                    0xba02480137000001050000013d018e0000010e012f00650000003f), (true,
                    0x220051001301310000016d00640000010b0137017c0000023a022401520000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 583
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 519 ([(true,
                    0x10f000000040000000d016d021c0000000000c30227014a000000000054), (true,
                    0x8800670226004c00000000005300000145000000ed000d000000e40000005e), (true,
                    0x15d019801d500af00eb012f020d005400fc0000000000000000000001300018), (true,
                    0xfc01e5000001280212014200000000021801e700000000)]) hyt_2 x y W hy hs (by omega)
                    (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 647
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 583 ([(true,
                    0x8b000000330000000e0175007d000000000000000002110000000001360000), (true,
                    0x17501c6000001a40000000001e90000008900d900d3000001cc00000167), (true,
                    0xf401a00000000001d401b1010f000001fd0049000001be00a0015b0000), (true,
                    0x19300000000018e018300000000024502260000000001d601d1015701830000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 711
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 647 ([(true,
                    0x1d7000000000079018e0056000000000000015801c6012b0000000000000000), (true,
                    0x16d005c00000000023801d70000000000d800000000000000cf00000172002d), (true,
                    0x2801710151000001650000000000000000002c0000000001a401f20070), (true,
                    0x1ca00260000021801ee0089000000000000000000ee02070000)]) hyt_4 x y W hy hs
                      (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 775
    · exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 711 ([(true,
                    0x15400e900bd00140000021a000000c000000000003e009c000001d100000000), (true,
                    0x2170000000000df010a0000018300000000001400a201f2000000090200), (true,
                    0x153000000ce0000023301fb000000510000007c00370000009a00280000), (true,
                    0x216013f0000003f000001d00000000001a3012e0000017a000000c000000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1171 5422 937 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 775 ([(false, 0), (false, 0), (false, 351), (false, 0), (false,
                    358), (false, 0), (false, 0)]) hyt_6 x y W hy hs
                      (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1171 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1171 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
