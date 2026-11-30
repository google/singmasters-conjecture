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
# Mordell–Weil Sieve Stage 1 Batch27 (Pillar 6)

Proves `sieve45_stage1_batch_27` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch27`). -/
theorem sieve45_stage1_batch_27 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 787) [Fact (Nat.Prime 787)] [Fact ((5 : ZMod 787) ≠ 0)]
    (h2 : (2 : ZMod 787) ≠ 0)
    (x y W : ZMod 787)
    (hy : y ^ 2 = (curvePoly45 (ZMod 787)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 787)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 787 h2 0 + m 1 • sieve45BasisModP 787 h2 1 +
      m 2 • sieve45BasisModP 787 h2 2 + m 3 • sieve45BasisModP 787 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 787)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 394) :
    Nat.testBit 0x3ffffffffff ((((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 +
      (7 : ℤ) * m 3) % (42 : ℤ)).toNat) = true :=
  by
  rcases hArith 787 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 787 h2 0
  set P1 := sieve45BasisModP 787 h2 1
  set P2 := sieve45BasisModP 787 h2 2
  set P3 := sieve45BasisModP 787 h2 3
  have hkr_0 : sieve45LinComb 787 (7282) (0) (14564) (14564) = s45Zero := by decide +kernel
  have hk0 : (7282 : ℤ) • P0 + (0 : ℤ) • P1 + (14564 : ℤ) • P2 + (14564 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 787 h2 valid toJ hM (7282) (0) (14564) (14564)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 787 (0) (7282) (29128) (21846) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (7282 : ℤ) • P1 + (29128 : ℤ) • P2 + (21846 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 787 h2 valid toJ hM (0) (7282) (29128) (21846)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 787 (0) (0) (50974) (0) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (50974 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 787 h2 valid toJ hM (0) (0) (50974) (0)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 787 (0) (0) (0) (43692) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (43692 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 787 h2 valid toJ hM (0) (0) (0) (43692)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 787 (0) (0) (7282) (7282) = s45Deg2 525 534 470 508 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 787 h2 valid toJ hM (0) (0) (7282) (7282)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 525 534 470 508) := hdg_0.1
  set g0 : J45 (ZMod 787) := toJ (s45Deg2 525 534 470 508)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (7282 : ℤ) • P2 + (7282 : ℤ) • P3 := hdg_0.2
  have hord0 : (42 : ℤ) • g0 = 0 := by
    have hlin : (42 : ℤ) • g0 = (0 : ℤ) • ((7282 : ℤ) • P0 + (0 : ℤ) • P1 + (14564 : ℤ) • P2 +
        (14564 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (7282 : ℤ) • P1 + (29128 : ℤ) • P2 +
        (21846 : ℤ) • P3) + (6 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (50974 : ℤ) • P2 +
        (0 : ℤ) • P3) + (7 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (43692 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ)).toNat
  have ha0_lt : a0 < 42 := by
    have hnn : 0 ≤ ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ) <
        (42 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 +
        (7 : ℤ) * m 3) % (42 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 +
        (7 : ℤ) * m 3) (42 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (42 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (7282 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (7282 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) • g0) +
        ((m 0) • ((7282 : ℤ) • P0 + (0 : ℤ) • P1 + (14564 : ℤ) • P2 + (14564 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (7282 : ℤ) • P1 + (29128 : ℤ) • P2 + (21846 : ℤ) • P3) +
        ((-6 : ℤ) * m 0 + -m 1 + (-5 : ℤ) * m 2 + -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (50974 : ℤ) • P2 + (0 : ℤ) • P3) + ((-7 : ℤ) * m 0 + -m 1 + (-6 : ℤ) * m 2 +
        -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (43692 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 787 (sieve45Nsmul 787 21 (s45Deg2 525 534 470 508)) &&
      !(sieve45DivEq (sieve45Nsmul 787 21 (s45Deg2 525 534 470 508)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (21 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 787 (sieve45Nsmul 787 21 (s45Deg2 525 534 470 508)) hnz_q2_chk.1
    rcases hComb.2.2.1 787 h2 valid toJ hM 21
        (by decide) (s45Deg2 525 534 470 508) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 787 21 (s45Deg2 525 534 470 508)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 787 21 (s45Deg2 525 534 470 508)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 787 (sieve45Nsmul 787 14 (s45Deg2 525 534 470 508)) &&
      !(sieve45DivEq (sieve45Nsmul 787 14 (s45Deg2 525 534 470 508)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (14 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 787 (sieve45Nsmul 787 14 (s45Deg2 525 534 470 508)) hnz_q3_chk.1
    rcases hComb.2.2.1 787 h2 valid toJ hM 14
        (by decide) (s45Deg2 525 534 470 508) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 787 14 (s45Deg2 525 534 470 508)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 787 14 (s45Deg2 525 534 470 508)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 787 (sieve45Nsmul 787 6 (s45Deg2 525 534 470 508)) &&
      !(sieve45DivEq (sieve45Nsmul 787 6 (s45Deg2 525 534 470 508)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (6 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 787 (sieve45Nsmul 787 6 (s45Deg2 525 534 470 508)) hnz_q7_chk.1
    rcases hComb.2.2.1 787 h2 valid toJ hM 6
        (by decide) (s45Deg2 525 534 470 508) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 787 6 (s45Deg2 525 534 470 508)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 787 6 (s45Deg2 525 534 470 508)) s45Zero = true := by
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
    | true => sieve45Add 787 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 787 a2 b2 w
        match Nat.beq r.1 787 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 787 a2 b2 w).1 787 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 787 a2 b2 w).1 ≠ 787 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 787 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 787)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 787 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 525 534 470 508, 0),
      (s45Deg2 328 365 466 580, 0), (s45Deg2 701 28 361 443, 204), (s45Deg2 690 65 630 323, 306),
      (s45Deg2 117 405 703 704, 407), (s45Deg2 523 547 669 346, 554)]
  have hbaby_chk : chkChain (s45Deg2 525 534 470 508) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 7 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 525 534 470 508) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 787 (s45Deg2 171 119 678 555) && sieve45DivEq (stepAdd
      (getBaby 6) (s45Deg2 525 534 470 508) 255) (s45Deg2 171 119 678 555)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 171 119 678 555) ∧ toJ (s45Deg2 171 119 678 555) =
      (7 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 6) (s45Deg2 525 534 470 508) 255 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 787 _ hstepB_chk.1
    rcases hgetBaby 6 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 6) (s45Deg2 525 534 470 508) 255 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 171 119 678 555, 0),
      (s45Deg2 754 447 671 121, 0), (s45Deg2 55 659 0 0, 465), (s45Deg2 754 447 116 666, 118),
      (s45Deg2 171 119 109 232, 168)]
  have hgiant_chk : chkChain (s45Deg2 171 119 678 555) giantTail s45Zero = true := by decide +kernel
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
          hchkChain (s45Deg2 171 119 678 555) ((7 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 187061837601 (BinaryTree.node 76971452921 (BinaryTree.node 57005673410
      (BinaryTree.node 2644826769 (BinaryTree.node 1138058 (BinaryTree.node 0 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 42759228358 (BinaryTree.node 40510767667
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 67448056786
      (BinaryTree.node 65310688059 (BinaryTree.node 59397220275 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 74869881989 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 149006952786 (BinaryTree.node 113155093911 (BinaryTree.node 107784599689
      (BinaryTree.node 101100508823 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 136194089563 (BinaryTree.node 135943009305 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 169070825681 (BinaryTree.node 167945023933
      (BinaryTree.node 157835092854 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 173779813805 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      283006706647 (BinaryTree.node 235100482524 (BinaryTree.node 215036676647 (BinaryTree.node
      210327539757 (BinaryTree.node 197044827143 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 226271651140 (BinaryTree.node 216161661845 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 270951734041 (BinaryTree.node
      248164000939 (BinaryTree.node 247913392307 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 276322337017 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 324710125115 (BinaryTree.node 316658606364 (BinaryTree.node 309237872851
      (BinaryTree.node 307136405749 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 318796122475 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      343596510341 (BinaryTree.node 341348352092 (BinaryTree.node 327101345668 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 381462055811 (BinaryTree.nil)
      (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (187061837601, 23,
      654) (BinaryTree.node (76971452921, 29, 59) (BinaryTree.node (57005673410, 26,
      108) (BinaryTree.node (2644826769, 30, 94) (BinaryTree.node (1138058, 21,
      0) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (42759228358, 31,
      338) (BinaryTree.node (40510767667, 37,
      288) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (67448056786, 9,
      471) (BinaryTree.node (65310688059, 27, 479) (BinaryTree.node (59397220275, 14,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (74869881989, 8,
      541) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (149006952786, 20,
      522) (BinaryTree.node (113155093911, 35, 0) (BinaryTree.node (107784599689, 10,
      640) (BinaryTree.node (101100508823, 40,
      443) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (136194089563, 41,
      683) (BinaryTree.node (135943009305, 18,
      424) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (169070825681, 6,
      0) (BinaryTree.node (167945023933, 39, 252) (BinaryTree.node (157835092854, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (173779813805, 17,
      699) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (283006706647, 2,
      0) (BinaryTree.node (235100482524, 22, 124) (BinaryTree.node (215036676647, 36,
      350) (BinaryTree.node (210327539757, 25, 638) (BinaryTree.node (197044827143, 19,
      397) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (226271651140, 38,
      250) (BinaryTree.node (216161661845, 3,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (270951734041, 7,
      0) (BinaryTree.node (248164000939, 24, 474) (BinaryTree.node (247913392307, 1,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (276322337017, 32,
      536) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (324710125115, 28,
      0) (BinaryTree.node (316658606364, 33, 706) (BinaryTree.node (309237872851, 34,
      773) (BinaryTree.node (307136405749, 13,
      263) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (318796122475, 15,
      253) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (343596510341, 5,
      0) (BinaryTree.node (341348352092, 11, 416) (BinaryTree.node (327101345668, 16,
      42) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (381462055811, 12,
      448) (BinaryTree.nil) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 7)) (getBaby (c0 % 7)) w0
          Nat.beq pk pk' && Nat.blt c0 42 && Nat.testBit 0x3ffffffffff c0 &&
            sieve45DivCanonical 787 dc && Nat.beq (sieve45DivPack 787 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 42 ∧ Nat.testBit 0x3ffffffffff c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 787 dc = pk := by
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
          have hne := hComb.2.1 787 _ hchk.1.1.1.2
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
  have hyt_0 : sieve45CheckM1Tree 787 7282 315 true bst 0 ([(true,
      0x11c0161004600370000000b01130000000000000019000500050005), (true,
      0x17100000000000000000000000000000000013c00d400b60000), (true,
      0xd00000016b0144008f00e7000000d0004e000000f3017b012a0000), (true,
      0xd80000017f0123000c00000000000000000000000000000000000001360000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x11c0161004600370000000b01130000000000000019000500050005), (true,
      0x17100000000000000000000000000000000013c00d400b60000), (true,
      0xd00000016b0144008f00e7000000d0004e000000f3017b012a0000), (true,
      0xd80000017f0123000c00000000000000000000000000000000000001360000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 787 7282 315 true bst 64 ([(true,
      0x1280000002c005d008d005f01320000009e003d001d002d0000000000000069), (true,
      0x370000000000420000009b00000033000000b200860000012e0000), (true,
      0x770000001a00d100cd0146004e012600e900b00000000000a7000000da), (true,
      0xb6006b0000000000000049017d000000000049000000000000016f0000)]) = true := by decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x1280000002c005d008d005f01320000009e003d001d002d0000000000000069), (true,
      0x370000000000420000009b00000033000000b200860000012e0000), (true,
      0x770000001a00d100cd0146004e012600e900b00000000000a7000000da), (true,
      0xb6006b0000000000000049017d000000000049000000000000016f0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 787 7282 315 true bst 128 ([(true,
      0x18700000075000000b200000006017200000061017b014900000000008d0000), (true,
      0xc000000000017700cf016f00000000000000b10000015c000000ca), (true,
      0x1340000002c00d600000010000000eb00c6000000c800b1000000b000040000), (true,
      0x9d000000c0000000f6014400000006000000000000000000b50083016b)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x18700000075000000b200000006017200000061017b014900000000008d0000), (true,
      0xc000000000017700cf016f00000000000000b10000015c000000ca), (true,
      0x1340000002c00d600000010000000eb00c6000000c800b1000000b000040000), (true,
      0x9d000000c0000000f6014400000006000000000000000000b50083016b)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 787 7282 315 true bst 192 ([(true,
      0x154000000000147000000000020000000000000015f0000005a00cb0004), (true,
      0x1000000003a000000000136010e00000112000000cf0189000000ef00190000), (true,
      0x9c00000159000000bf004c0000015b00000175009300000000004a00000000), (true,
      0x6d0000016300000000016b00000000000000c600000099007000a3)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x154000000000147000000000020000000000000015f0000005a00cb0004), (true,
      0x1000000003a000000000136010e00000112000000cf0189000000ef00190000), (true,
      0x9c00000159000000bf004c0000015b00000175009300000000004a00000000), (true,
      0x6d0000016300000000016b00000000000000c600000099007000a3)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 787 7282 315 true bst 256 ([(true,
      0x18400e6008400000042000000000004000000000000017600000000), (true,
      0x157000001120118016700220000000000000000003201760000002f000000c5), (true,
      0x12400eb005c00e0009d0000007c00a600a401210000000000000023001c0000), (true,
      0x1660000013b0000000000bd00000000000000000000000000000137002a0174)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x18400e6008400000042000000000004000000000000017600000000), (true,
      0x157000001120118016700220000000000000000003201760000002f000000c5), (true,
      0x12400eb005c00e0009d0000007c00a600a401210000000000000023001c0000), (true,
      0x1660000013b0000000000bd00000000000000000000000000000137002a0174)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 787 7282 315 true bst 320 ([(true,
      0x1700000000000f70059005e010500000000003b014e00fc01420104), (true,
      0x9e000000000000000000da006c00c0000000a901600129005200bf00000000), (true,
      0xaa000000350000017e0000000000c300000049000000b200e0011c014200aa), (true,
      0x8c0000001c00c500e60000008d0000000000380000007400f9008500000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0x1700000000000f70059005e010500000000003b014e00fc01420104), (true,
      0x9e000000000000000000da006c00c0000000a901600129005200bf00000000), (true,
      0xaa000000350000017e0000000000c300000049000000b200e0011c014200aa), (true,
      0x8c0000001c00c500e60000008d0000000000380000007400f9008500000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 787 7282 315 true bst 384 ([(false, 97), (false, 73), (false,
      355), (false, 0), (false, 143), (false, 0), (false, 0), (false, 0), (false, 293), (false,
      0)]) = true := by decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(false, 97), (false, 73), (false, 355), (false, 0), (false,
      143), (false, 0), (false, 0), (false, 0), (false, 293), (false, 0)]) = 10 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (7282 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 787 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x11c0161004600370000000b01130000000000000019000500050005), (true,
                    0x17100000000000000000000000000000000013c00d400b60000), (true,
                    0xd00000016b0144008f00e7000000d0004e000000f3017b012a0000), (true,
                    0xd80000017f0123000c00000000000000000000000000000000000001360000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x1280000002c005d008d005f01320000009e003d001d002d0000000000000069), (true,
                    0x370000000000420000009b00000033000000b200860000012e0000), (true,
                    0x770000001a00d100cd0146004e012600e900b00000000000a7000000da), (true,
                    0xb6006b0000000000000049017d000000000049000000000000016f0000)]) hyt_1 x y W hy
                    hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x18700000075000000b200000006017200000061017b014900000000008d0000), (true,
                    0xc000000000017700cf016f00000000000000b10000015c000000ca), (true,
                    0x1340000002c00d600000010000000eb00c6000000c800b1000000b000040000), (true,
                    0x9d000000c0000000f6014400000006000000000000000000b50083016b)]) hyt_2 x y W hy
                    hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x154000000000147000000000020000000000000015f0000005a00cb0004), (true,
                    0x1000000003a000000000136010e00000112000000cf0189000000ef00190000), (true,
                    0x9c00000159000000bf004c0000015b00000175009300000000004a00000000), (true,
                    0x6d0000016300000000016b00000000000000c600000099007000a3)]) hyt_3 x y W hy hs
                    (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x18400e6008400000042000000000004000000000000017600000000), (true,
                    0x157000001120118016700220000000000000000003201760000002f000000c5), (true,
                    0x12400eb005c00e0009d0000007c00a600a401210000000000000023001c0000), (true,
                    0x1660000013b0000000000bd00000000000000000000000000000137002a0174)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0x1700000000000f70059005e010500000000003b014e00fc01420104), (true,
                    0x9e000000000000000000da006c00c0000000a901600129005200bf00000000), (true,
                    0xaa000000350000017e0000000000c300000049000000b200e0011c014200aa), (true,
                    0x8c0000001c00c500e60000008d0000000000380000007400f9008500000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 787 7282 315 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(false, 97), (false, 73), (false, 355), (false, 0),
                    (false, 143), (false, 0), (false, 0), (false, 0), (false, 293), (false,
                    0)]) hyt_6 x y W hy hs (by omega) (by rw [hytlen_6]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 787 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 787 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
