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
# Mordell–Weil Sieve Stage 1 Batch48 (Pillar 6)

Proves `sieve45_stage1_batch_48` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch48`). -/
theorem sieve45_stage1_batch_48 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1723) [Fact (Nat.Prime 1723)] [Fact ((5 : ZMod 1723) ≠ 0)]
    (h2 : (2 : ZMod 1723) ≠ 0)
    (x y W : ZMod 1723)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1723)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1723)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1723 h2 0 + m 1 • sieve45BasisModP 1723 h2 1 +
      m 2 • sieve45BasisModP 1723 h2 2 + m 3 • sieve45BasisModP 1723 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1723)⁻¹ * y + 5)
    (hlo : 575 ≤ x.val) (hhi : x.val < 1150) :
    Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff ((((95 : ℤ) *
      m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ)).toNat) = true :=
  by
  rcases hArith 1723 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1723 h2 0
  set P1 := sieve45BasisModP 1723 h2 1
  set P2 := sieve45BasisModP 1723 h2 2
  set P3 := sieve45BasisModP 1723 h2 3
  have hkr_0 : sieve45LinComb 1723 (11902) (0) (11902) (773630) = s45Zero := by decide +kernel
  have hk0 : (11902 : ℤ) • P0 + (0 : ℤ) • P1 + (11902 : ℤ) • P2 + (773630 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1723 h2 valid toJ hM (11902) (0) (11902) (773630)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1723 (0) (11902) (11902) (833140) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (11902 : ℤ) • P1 + (11902 : ℤ) • P2 + (833140 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1723 h2 valid toJ hM (0) (11902) (11902) (833140)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1723 (0) (0) (23804) (416570) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (23804 : ℤ) • P2 + (416570 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1723 h2 valid toJ hM (0) (0) (23804) (416570)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1723 (0) (0) (0) (1499652) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1499652 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1723 h2 valid toJ hM (0) (0) (0) (1499652)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1723 (0) (0) (11902) (202334) = s45Deg2 945 186 160 951 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1723 h2 valid toJ hM (0) (0) (11902) (202334)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 945 186 160 951) := hdg_0.1
  set g0 : J45 (ZMod 1723) := toJ (s45Deg2 945 186 160 951)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (11902 : ℤ) • P2 + (202334 : ℤ) • P3 := hdg_0.2
  have hord0 : (252 : ℤ) • g0 = 0 := by
    have hlin : (252 : ℤ) • g0 = (0 : ℤ) • ((11902 : ℤ) • P0 + (0 : ℤ) • P1 + (11902 : ℤ) • P2 +
        (773630 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (11902 : ℤ) • P1 + (11902 : ℤ) • P2 +
        (833140 : ℤ) • P3) + (126 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (23804 : ℤ) • P2 +
        (416570 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1499652 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
      (250 : ℤ) * m 3) % (252 : ℤ)).toNat
  have ha0_lt : a0 < 252 := by
    have hnn : 0 ≤ ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
        (250 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ) <
        (252 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
        (250 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
        (250 : ℤ) * m 3) % (252 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
        (250 : ℤ) * m 3) (252 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (11902 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (11902 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) • g0) +
        ((m 0) • ((11902 : ℤ) • P0 + (0 : ℤ) • P1 + (11902 : ℤ) • P2 + (773630 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (11902 : ℤ) • P1 + (11902 : ℤ) • P2 + (833140 : ℤ) • P3) +
        ((-48 : ℤ) * m 0 + (-53 : ℤ) * m 1 + (-17 : ℤ) * m 2 + (-125 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (23804 : ℤ) • P2 + (416570 : ℤ) • P3) + (m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1499652 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1723 (sieve45Nsmul 1723 126 (s45Deg2 945 186 160 951)) &&
      !(sieve45DivEq (sieve45Nsmul 1723 126 (s45Deg2 945 186 160 951)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (126 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1723 (sieve45Nsmul 1723 126 (s45Deg2 945 186 160 951)) hnz_q2_chk.1
    rcases hComb.2.2.1 1723 h2 valid toJ hM 126
        (by decide) (s45Deg2 945 186 160 951) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1723 126 (s45Deg2 945 186 160 951)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1723 126 (s45Deg2 945 186 160 951)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 1723 (sieve45Nsmul 1723 84 (s45Deg2 945 186 160 951)) &&
      !(sieve45DivEq (sieve45Nsmul 1723 84 (s45Deg2 945 186 160 951)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (84 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1723 (sieve45Nsmul 1723 84 (s45Deg2 945 186 160 951)) hnz_q3_chk.1
    rcases hComb.2.2.1 1723 h2 valid toJ hM 84
        (by decide) (s45Deg2 945 186 160 951) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1723 84 (s45Deg2 945 186 160 951)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1723 84 (s45Deg2 945 186 160 951)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 1723 (sieve45Nsmul 1723 36 (s45Deg2 945 186 160 951)) &&
      !(sieve45DivEq (sieve45Nsmul 1723 36 (s45Deg2 945 186 160 951)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (36 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 1723 (sieve45Nsmul 1723 36 (s45Deg2 945 186 160 951)) hnz_q7_chk.1
    rcases hComb.2.2.1 1723 h2 valid toJ hM 36
        (by decide) (s45Deg2 945 186 160 951) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1723 36 (s45Deg2 945 186 160 951)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1723 36 (s45Deg2 945 186 160 951)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 252 → q = 2 ∨ q = 3 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 252 := Nat.le_of_dvd (by omega) hqd
    have hprod : 252 = 2 * 2 * 3 * 3 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 : ℕ, d0 < 252 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 252 / Nat.gcd d0 252
    have hg_dvd : Nat.gcd d0 252 ∣ 252 := Nat.gcd_dvd_right d0 252
    have hg_lt : Nat.gcd d0 252 < 252 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 252)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 252 = 252 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 252 := dvd_trans hqd ⟨Nat.gcd d0 252, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 252 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 252 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 252 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 252) * k := by rw [hqt]; ring
        _ = 252 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (252 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 252) o0 := by
          have hpos : 0 < Nat.gcd d0 252 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 252) := by
          have hpos : 0 < Nat.gcd d0 252 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 252 * (t * (d0 / Nat.gcd d0 252)) = Nat.gcd d0 252 * (o0 * k) := by
            calc Nat.gcd d0 252 * (t * (d0 / Nat.gcd d0 252)) = t * (Nat.gcd d0 252 *
                (d0 / Nat.gcd d0 252)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 252)]
              _ = 252 * k := hk
              _ = (o0 * Nat.gcd d0 252) * k := by rw [ho_mul]
              _ = Nat.gcd d0 252 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 252
    have hr0_lt : r0 < 252 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 252
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((252 * ((t * d0) / 252) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((252 * ((t * d0) / 252) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (252 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 252 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 252
      have h1 : q * (t * d0) = 252 * (q * ((t * d0) / 252)) + q * r0 := by
        calc q * (t * d0) = q * (252 * ((t * d0) / 252) + r0) := by conv_lhs => rw [← hdiv]
          _ = 252 * (q * ((t * d0) / 252)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 252), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 126 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 126 = 252 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (126 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((252 : ℤ) • g0) +
            (126 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (126 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 126)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (126 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (252 : ℤ) + (126 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (126 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (126 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (126 : ℤ)) + (126 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (252 : ℤ) + (126 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 84 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 84 = 252 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (84 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((252 : ℤ) • g0) +
            (84 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (84 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 84)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (84 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (252 : ℤ) + (84 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (84 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (84 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (84 : ℤ)) + (84 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (252 : ℤ) + (84 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 36 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 36 = 252 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (36 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((252 : ℤ) • g0) +
            (36 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (36 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 36)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (36 : ℤ) = (252 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (36 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (36 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (36 : ℤ)) + (36 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (252 : ℤ) + (36 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 252 → v0 < 252 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (252 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (252 : ℤ) < (252 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 252 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (252 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (252 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (252 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 1723 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 1723 a2 b2 w
        match Nat.beq r.1 1723 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 1723 a2 b2 w).1 1723 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 1723 a2 b2 w).1 ≠ 1723 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1723 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1723)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1723 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 945 186 160 951, 0),
      (s45Deg2 218 1208 1021 552, 0), (s45Deg2 959 970 158 261, 1255), (s45Deg2 845 667 709 1671,
      1532), (s45Deg2 565 73 488 1330, 93), (s45Deg2 1303 946 1343 369, 573),
      (s45Deg2 1024 586 840 310, 257), (s45Deg2 423 265 1073 214, 1435),
      (s45Deg2 186 1550 367 1551, 342), (s45Deg2 1390 1431 1494 740, 1578),
      (s45Deg2 355 350 386 1548, 1312), (s45Deg2 1669 1170 185 1062, 788), (s45Deg2 28 991 146 939,
      28), (s45Deg2 1230 226 457 338, 127), (s45Deg2 1384 936 1018 1612, 1599)]
  have hbaby_chk : chkChain (s45Deg2 945 186 160 951) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 16 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 945 186 160 951) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1723 (s45Deg2 234 478 1018 1165) && sieve45DivEq (stepAdd
      (getBaby 15) (s45Deg2 945 186 160 951) 1298) (s45Deg2 234 478 1018 1165)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 234 478 1018 1165) ∧ toJ (s45Deg2 234 478 1018 1165) =
      (16 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 15) (s45Deg2 945 186 160 951) 1298 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1723 _ hstepB_chk.1
    rcases hgetBaby 15 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 15) (s45Deg2 945 186 160 951) 1298 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 234 478 1018 1165, 0),
      (s45Deg2 1435 188 782 1119, 0), (s45Deg2 449 1642 1700 677, 655), (s45Deg2 680 655 1106 1386,
      1555), (s45Deg2 343 126 1470 542, 633), (s45Deg2 129 66 1552 1574, 1147),
      (s45Deg2 726 404 1095 1209, 1190), (s45Deg2 785 350 1026 174, 1319),
      (s45Deg2 892 836 1007 369, 1209), (s45Deg2 612 345 83 135, 1040), (s45Deg2 1445 1041 553 450,
      1587), (s45Deg2 997 168 1449 1434, 148), (s45Deg2 1013 1515 1163 1209, 204),
      (s45Deg2 1541 1141 588 137, 767), (s45Deg2 1669 1170 1538 661, 1055)]
  have hgiant_chk : chkChain (s45Deg2 234 478 1018 1165) giantTail s45Zero = true := by
    decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 16 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((16 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((16 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 234 478 1018 1165) ((16 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 4018238770996 (BinaryTree.node 2123363979246 (BinaryTree.node 795593347207
      (BinaryTree.node 333846305557 (BinaryTree.node 129524268549 (BinaryTree.node 31837178922
      (BinaryTree.node 4450288 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 94166131416 (BinaryTree.node 41478423595 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 286685860206 (BinaryTree.node
      241337597237 (BinaryTree.node 169090327495 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 309060505381 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 690791177329 (BinaryTree.node 642570397724 (BinaryTree.node 577632972404
      (BinaryTree.node 569875864224 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 675027085381 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      748371316524 (BinaryTree.node 722002020326 (BinaryTree.node 702521998045 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 762663625219 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1451313324334 (BinaryTree.node 961461665096
      (BinaryTree.node 899118774533 (BinaryTree.node 883831887614 (BinaryTree.node 869901874035
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 916858624974
      (BinaryTree.node 903299820337 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1335520037668 (BinaryTree.node 1228175597333 (BinaryTree.node 1189520587858
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1405413163382
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1891470907761 (BinaryTree.node
      1802418276453 (BinaryTree.node 1730270651157 (BinaryTree.node 1652389618328 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1890473224876 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2029620367936 (BinaryTree.node 2013911661720
      (BinaryTree.node 1921057009967 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2045359445024 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      2994674679201 (BinaryTree.node 2630839782766 (BinaryTree.node 2442437777939 (BinaryTree.node
      2327378297148 (BinaryTree.node 2266243457750 (BinaryTree.node 2155698784703 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2400829755287 (BinaryTree.node
      2347301923068 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      2599946211611 (BinaryTree.node 2491496424192 (BinaryTree.node 2480285669540 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2627144624068 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2853338328566 (BinaryTree.node 2747059930932
      (BinaryTree.node 2675436445745 (BinaryTree.node 2631039741798 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2826582399625 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2939372930973 (BinaryTree.node 2929254337364
      (BinaryTree.node 2856333743889 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2976045890475 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      3497347322659 (BinaryTree.node 3221407359570 (BinaryTree.node 3092329388546 (BinaryTree.node
      3057869589862 (BinaryTree.node 3053274193706 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3182628236032 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 3326515115407 (BinaryTree.node 3321122634201 (BinaryTree.node 3270681866042
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3385665255798
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3745732135321 (BinaryTree.node
      3630098342802 (BinaryTree.node 3602618004429 (BinaryTree.node 3503130052714 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3724935027645 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3963800795322 (BinaryTree.node 3953516105304
      (BinaryTree.node 3755146165451 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4014940494412 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      6638757590878 (BinaryTree.node 5672099794411 (BinaryTree.node 5072742123405 (BinaryTree.node
      4732793818046 (BinaryTree.node 4059740161475 (BinaryTree.node 4040701870158 (BinaryTree.node
      4026859027006 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4249874164624 (BinaryTree.node 4085682145542 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4800237614344 (BinaryTree.node 4791615492322
      (BinaryTree.node 4758733341983 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5063328474217 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      5432811712328 (BinaryTree.node 5188378257444 (BinaryTree.node 5097649330440 (BinaryTree.node
      5093542846477 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      5321126609229 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5597067429782
      (BinaryTree.node 5497355365109 (BinaryTree.node 5491959485129 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5635849320098 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 6071418915300 (BinaryTree.node 5823802166705
      (BinaryTree.node 5765202197748 (BinaryTree.node 5760606408920 (BinaryTree.node 5726144195140
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5786156485637
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5962140836735 (BinaryTree.node
      5879103386101 (BinaryTree.node 5842430926929 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 5991894696547 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 6338190567246 (BinaryTree.node 6191329411972 (BinaryTree.node 6187434584806
      (BinaryTree.node 6143036604363 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6326981480490 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      6552233139798 (BinaryTree.node 6515026022039 (BinaryTree.node 6491097906602 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6572883843145 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 7948574926383 (BinaryTree.node 7422380905757
      (BinaryTree.node 6927005287729 (BinaryTree.node 6804561523936 (BinaryTree.node 6788855139874
      (BinaryTree.node 6773113814646 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6897418683507 (BinaryTree.node 6842174063769 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 7088203063067 (BinaryTree.node
      6974301058883 (BinaryTree.node 6928002590732 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 7413063791858 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 7885512838934 (BinaryTree.node 7628955037010 (BinaryTree.node 7535167263692
      (BinaryTree.node 7482956239838 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 7857011637808 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      7919355365245 (BinaryTree.node 7915176470185 (BinaryTree.node 7901618904136 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7934646387026 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 8500488356169 (BinaryTree.node 8127682945733
      (BinaryTree.node 8096473292776 (BinaryTree.node 8070106087018 (BinaryTree.node 8055809535443
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8115954869891
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 8248600296968 (BinaryTree.node
      8240842827394 (BinaryTree.node 8143446755765 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 8484628336591 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 8649383465155 (BinaryTree.node 8577136757009 (BinaryTree.node 8531790349028
      (BinaryTree.node 8509414373257 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8584828341194 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      8779389717256 (BinaryTree.node 8724308834080 (BinaryTree.node 8688951846433 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8786636812296 (BinaryTree.nil)
      (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (4018238770996, 137,
      544) (BinaryTree.node (2123363979246, 70, 1578) (BinaryTree.node (795593347207, 215,
      1448) (BinaryTree.node (333846305557, 91, 1465) (BinaryTree.node (129524268549, 218,
      1356) (BinaryTree.node (31837178922, 107, 21) (BinaryTree.node (4450288, 126,
      286) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (94166131416, 98,
      78) (BinaryTree.node (41478423595, 58,
      49) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (286685860206, 72,
      16) (BinaryTree.node (241337597237, 219, 523) (BinaryTree.node (169090327495, 155,
      222) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (309060505381,
      114, 304) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (690791177329, 160,
      0) (BinaryTree.node (642570397724, 120, 919) (BinaryTree.node (577632972404, 26,
      1468) (BinaryTree.node (569875864224, 237,
      1635) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (675027085381,
      169, 977) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (748371316524, 105,
      575) (BinaryTree.node (722002020326, 125, 1559) (BinaryTree.node (702521998045, 224,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (762663625219, 156,
      513) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1451313324334, 225,
      891) (BinaryTree.node (961461665096, 47, 520) (BinaryTree.node (899118774533, 241,
      1035) (BinaryTree.node (883831887614, 243, 516) (BinaryTree.node (869901874035, 21,
      1197) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (916858624974,
      39, 40) (BinaryTree.node (903299820337, 49,
      1058) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1335520037668,
      3, 0) (BinaryTree.node (1228175597333, 90, 288) (BinaryTree.node (1189520587858, 148,
      1224) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1405413163382,
      142, 1692) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1891470907761, 6,
      0) (BinaryTree.node (1802418276453, 198, 584) (BinaryTree.node (1730270651157, 14,
      0) (BinaryTree.node (1652389618328, 201,
      382) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1890473224876,
      144, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2029620367936, 66,
      1450) (BinaryTree.node (2013911661720, 247, 188) (BinaryTree.node (1921057009967, 134,
      1467) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2045359445024,
      59, 53) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2994674679201, 181,
      413) (BinaryTree.node (2630839782766, 44, 1321) (BinaryTree.node (2442437777939, 22,
      1683) (BinaryTree.node (2327378297148, 52, 1584) (BinaryTree.node (2266243457750, 84,
      1088) (BinaryTree.node (2155698784703, 122,
      1720) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2400829755287,
      210, 111) (BinaryTree.node (2347301923068, 69,
      631) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2599946211611,
      179, 114) (BinaryTree.node (2491496424192, 77, 499) (BinaryTree.node (2480285669540, 150,
      1099) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2627144624068,
      117, 958) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2853338328566, 93,
      207) (BinaryTree.node (2747059930932, 195, 812) (BinaryTree.node (2675436445745, 67,
      234) (BinaryTree.node (2631039741798, 140,
      1685) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2826582399625,
      2, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2939372930973, 68,
      1437) (BinaryTree.node (2929254337364, 89, 550) (BinaryTree.node (2856333743889, 236,
      1683) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2976045890475,
      222, 1013) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3497347322659, 78,
      484) (BinaryTree.node (3221407359570, 62, 425) (BinaryTree.node (3092329388546, 220,
      139) (BinaryTree.node (3057869589862, 143, 1536) (BinaryTree.node (3053274193706, 20,
      92) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3182628236032, 88,
      1111) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3326515115407, 178,
      1286) (BinaryTree.node (3321122634201, 111, 1304) (BinaryTree.node (3270681866042, 123,
      723) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3385665255798,
      240, 0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3745732135321, 43,
      137) (BinaryTree.node (3630098342802, 133, 123) (BinaryTree.node (3602618004429, 217,
      1227) (BinaryTree.node (3503130052714, 95,
      1103) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3724935027645,
      153, 183) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3963800795322, 146,
      1106) (BinaryTree.node (3953516105304, 251, 1620) (BinaryTree.node (3755146165451, 221,
      183) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4014940494412,
      239, 1284) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (6638757590878, 197,
      62) (BinaryTree.node (5672099794411, 116, 419) (BinaryTree.node (5072742123405, 209,
      1343) (BinaryTree.node (4732793818046, 189, 239) (BinaryTree.node (4059740161475, 45,
      1669) (BinaryTree.node (4040701870158, 229, 1594) (BinaryTree.node (4026859027006, 24,
      305) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4249874164624,
      17, 378) (BinaryTree.node (4085682145542, 63,
      969) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4800237614344,
      115, 1678) (BinaryTree.node (4791615492322, 228, 900) (BinaryTree.node (4758733341983, 207,
      521) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5063328474217,
      31, 507) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5432811712328, 12,
      0) (BinaryTree.node (5188378257444, 119, 1673) (BinaryTree.node (5097649330440, 19,
      1233) (BinaryTree.node (5093542846477, 99,
      570) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5321126609229,
      174, 588) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5597067429782, 190,
      341) (BinaryTree.node (5497355365109, 141, 586) (BinaryTree.node (5491959485129, 74,
      935) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5635849320098,
      164, 293) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (6071418915300, 57,
      159) (BinaryTree.node (5823802166705, 71, 1034) (BinaryTree.node (5765202197748, 232,
      783) (BinaryTree.node (5760606408920, 109, 144) (BinaryTree.node (5726144195140, 32,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5786156485637, 223,
      890) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5962140836735, 16,
      0) (BinaryTree.node (5879103386101, 184, 467) (BinaryTree.node (5842430926929, 30,
      756) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5991894696547,
      250, 350) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6338190567246, 102,
      805) (BinaryTree.node (6191329411972, 135, 1222) (BinaryTree.node (6187434584806, 112,
      0) (BinaryTree.node (6143036604363, 185,
      382) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6326981480490,
      175, 81) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6552233139798, 168,
      79) (BinaryTree.node (6515026022039, 76, 829) (BinaryTree.node (6491097906602, 200,
      1507) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6572883843145,
      206, 1584) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (7948574926383, 231,
      659) (BinaryTree.node (7422380905757, 158, 1070) (BinaryTree.node (6927005287729, 246,
      589) (BinaryTree.node (6804561523936, 5, 0) (BinaryTree.node (6788855139874, 186,
      592) (BinaryTree.node (6773113814646, 193,
      1507) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6897418683507,
      118, 798) (BinaryTree.node (6842174063769, 87,
      434) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (7088203063067,
      238, 607) (BinaryTree.node (6974301058883, 18, 559) (BinaryTree.node (6928002590732, 108,
      858) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7413063791858,
      110, 1062) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7885512838934, 171,
      708) (BinaryTree.node (7628955037010, 104, 1574) (BinaryTree.node (7535167263692, 82,
      355) (BinaryTree.node (7482956239838, 249,
      373) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7857011637808,
      205, 1056) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (7919355365245, 11,
      0) (BinaryTree.node (7915176470185, 203, 979) (BinaryTree.node (7901618904136, 213,
      922) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7934646387026, 9,
      0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (8500488356169, 41,
      1563) (BinaryTree.node (8127682945733, 92, 787) (BinaryTree.node (8096473292776, 127,
      405) (BinaryTree.node (8070106087018, 147, 340) (BinaryTree.node (8055809535443, 96,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8115954869891, 28,
      1348) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8248600296968, 15,
      0) (BinaryTree.node (8240842827394, 226, 769) (BinaryTree.node (8143446755765, 83,
      1197) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8484628336591,
      161, 773) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8649383465155, 97,
      97) (BinaryTree.node (8577136757009, 33, 1524) (BinaryTree.node (8531790349028, 180,
      154) (BinaryTree.node (8509414373257, 138,
      744) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8584828341194,
      113, 411) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8779389717256, 103,
      32) (BinaryTree.node (8724308834080, 154, 522) (BinaryTree.node (8688951846433, 34,
      1345) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8786636812296,
      145, 196) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 16)) (getBaby (c0 % 16)) w0
          Nat.beq pk pk' && Nat.blt c0 252 && Nat.testBit
            0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff c0 &&
            sieve45DivCanonical 1723 dc && Nat.beq (sieve45DivPack 1723 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        252 ∧ Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff c0 =
        true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1723 dc = pk := by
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
          have hc0_lt : c0 < 252 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 16 < 16 := by omega
          have hb_lt : c0 % 16 < 16 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 16) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 16) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1723 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((16 * (c0 / 16) : ℕ) : ℤ) + ((c0 % 16 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 16
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 1723 11902 1034 true bst 575 ([(true,
      0x2a901ed0123032900000356002f020103310000009600000000000000000000), (true,
      0x2c5000000f100ed02ad0000000000000000000003400000002501a101340000), (true,
      0x25c022f0000000001f903310000013a000000be000001b90000000002720000), (true,
      0x25e004300000000021701ad00000000000000d20334000002d9000000000000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2a901ed0123032900000356002f020103310000009600000000000000000000), (true,
      0x2c5000000f100ed02ad0000000000000000000003400000002501a101340000), (true,
      0x25c022f0000000001f903310000013a000000be000001b90000000002720000), (true,
      0x25e004300000000021701ad00000000000000d20334000002d9000000000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1723 11902 1034 true bst 639 ([(true,
      0x29701a600000000000000d502a500000000000000000000000002db021f0000), (true,
      0x24901f6000001500000020f0000000000f102ec000000480056002e), (true,
      0x344003b011a01cf00000000014d0000010502e70000000f007b00000000), (true,
      0xfe0000034c000000000000023e02ca0000000002c000000000000001fe0000)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x29701a600000000000000d502a500000000000000000000000002db021f0000), (true,
      0x24901f6000001500000020f0000000000f102ec000000480056002e), (true,
      0x344003b011a01cf00000000014d0000010502e70000000f007b00000000), (true,
      0xfe0000034c000000000000023e02ca0000000002c000000000000001fe0000)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1723 11902 1034 true bst 703 ([(true,
      0x256000002ec028f005400a400000000013f013e000000000000000001d60254), (true,
      0x2950030000000dc01fb016100000000000001b6000002720222000001090000), (true,
      0xd3000001a7008200000000011c000000b4000000000333000000e900000019), (true,
      0x1e6031f0043023c0000000002790000000000000000000000000000)]) = true := by decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x256000002ec028f005400a400000000013f013e000000000000000001d60254), (true,
      0x2950030000000dc01fb016100000000000001b6000002720222000001090000), (true,
      0xd3000001a7008200000000011c000000b4000000000333000000e900000019), (true,
      0x1e6031f0043023c0000000002790000000000000000000000000000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1723 11902 1034 true bst 767 ([(true,
      0x1bd007901f20000004f000000000222003602210000000002bf0000), (true,
      0xda00cd00730000000001bd0218013300e8026e000000fc00000000), (true,
      0x33f02e500350000025302c202b200000000029402e10298022d000000000000), (true,
      0xde029e0000000000ce0145020c0000015700c7000001ab0000003001970000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1bd007901f20000004f000000000222003602210000000002bf0000), (true,
      0xda00cd00730000000001bd0218013300e8026e000000fc00000000), (true,
      0x33f02e500350000025302c202b200000000029402e10298022d000000000000), (true,
      0xde029e0000000000ce0145020c0000015700c7000001ab0000003001970000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1723 11902 1034 true bst 831 ([(true,
      0x1de0000015d00000000000002b702dd00000000000000000000031a0233), (true,
      0x152018f002e00000000000002510000018003550047028901390000), (true,
      0x70000002c60000000000c9008f02580240005f003700a500000000), (true,
      0x10a0317000000000000000000eb0000000002530000000000000084)]) = true := by decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x1de0000015d00000000000002b702dd00000000000000000000031a0233), (true,
      0x152018f002e00000000000002510000018003550047028901390000), (true,
      0x70000002c60000000000c9008f02580240005f003700a500000000), (true,
      0x10a0317000000000000000000eb0000000002530000000000000084)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1723 11902 1034 true bst 895 ([(true,
      0xd1028e009b023f017e01af01ef00f9000002c501430000000002e700000000), (true,
      0xd300000000000001bf00000000007e000000580000014e000000000069), (true,
      0x338000000000000001d000001b400000000004900000000007a0000), (true,
      0x23a00bf0000000000260000000002ef0000000000a401a2028202a000000000)]) = true := by
        decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0xd1028e009b023f017e01af01ef00f9000002c501430000000002e700000000), (true,
      0xd300000000000001bf00000000007e000000580000014e000000000069), (true,
      0x338000000000000001d000001b400000000004900000000007a0000), (true,
      0x23a00bf0000000000260000000002ef0000000000a401a2028202a000000000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1723 11902 1034 true bst 959 ([(true,
      0x2450000000000b00000019f000001ee01df000002bc01090000000000000075), (true,
      0x17e01be0000015401e5000002060000000000b602f701680118000000000176), (true,
      0x2e80000015300000000022c00000000000000f3000001f700000000), (true,
      0x32b000001a500000000029600f200000000000002b401110000000000000354)]) = true := by
        decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true,
      0x2450000000000b00000019f000001ee01df000002bc01090000000000000075), (true,
      0x17e01be0000015401e5000002060000000000b602f701680118000000000176), (true,
      0x2e80000015300000000022c00000000000000f3000001f700000000), (true,
      0x32b000001a500000000029600f200000000000002b401110000000000000354)]) = 64 := by decide
  have hyt_7 : sieve45CheckM1Tree 1723 11902 1034 true bst 1023 ([(true,
      0x30100000078025b009c00e10225000000ef00000000000002bc0000), (true,
      0x740000016c003900ce030802a30022003f02fa019800000048), (true,
      0x32c000000a50000003b019c03540000018100eb010602320000000000000000), (true,
      0x113024000000000000000f9002f017a0000005f006e0000012b02820000)]) = true := by decide +kernel
  have hytlen_7 : sieve45YTreeLen ([(true,
      0x30100000078025b009c00e10225000000ef00000000000002bc0000), (true,
      0x740000016c003900ce030802a30022003f02fa019800000048), (true,
      0x32c000000a50000003b019c03540000018100eb010602320000000000000000), (true,
      0x113024000000000000000f9002f017a0000005f006e0000012b02820000)]) = 64 := by decide
  have hyt_8 : sieve45CheckM1Tree 1723 11902 1034 true bst 1087 (([(true,
      0xc400c702a901d80246000000ea00000000030200f101e8000002130000), (true,
      0x1570000000001b000000336013c00000358011f000000000000035a02f1), (true,
      0x24500000000012c000000fa0000022a00140297012b000000000000), (false, 0), (false, 0), (false,
      0), (false, 0), (false, 0), (false, 0)] ++ [(false, 0), (false, 0), (false, 0), (false, 489),
      (false, 715), (false, 0), (false, 821), (false, 0), (false, 26)])) = true := by decide +kernel
  have hytlen_8 : sieve45YTreeLen (([(true,
      0xc400c702a901d80246000000ea00000000030200f101e8000002130000), (true,
      0x1570000000001b000000336013c00000358011f000000000000035a02f1), (true,
      0x24500000000012c000000fa0000022a00140297012b000000000000), (false, 0), (false, 0), (false,
      0), (false, 0), (false, 0), (false, 0)] ++ [(false, 0), (false, 0), (false, 0), (false, 489),
      (false, 715), (false, 0), (false, 821), (false, 0), (false, 26)])) = 63 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (11902 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1723 d) = true := by
    by_cases hxc_0 : x.val < 639
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 575 ([(true,
                    0x2a901ed0123032900000356002f020103310000009600000000000000000000), (true,
                    0x2c5000000f100ed02ad0000000000000000000003400000002501a101340000), (true,
                    0x25c022f0000000001f903310000013a000000be000001b90000000002720000), (true,
                    0x25e004300000000021701ad00000000000000d20334000002d9000000000000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 703
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 639 ([(true,
                    0x29701a600000000000000d502a500000000000000000000000002db021f0000), (true,
                    0x24901f6000001500000020f0000000000f102ec000000480056002e), (true,
                    0x344003b011a01cf00000000014d0000010502e70000000f007b00000000), (true,
                    0xfe0000034c000000000000023e02ca0000000002c000000000000001fe0000)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 767
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 703 ([(true,
                    0x256000002ec028f005400a400000000013f013e000000000000000001d60254), (true,
                    0x2950030000000dc01fb016100000000000001b6000002720222000001090000), (true,
                    0xd3000001a7008200000000011c000000b4000000000333000000e900000019), (true,
                    0x1e6031f0043023c0000000002790000000000000000000000000000)]) hyt_2 x y W hy hs
                    (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 831
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 767 ([(true,
                    0x1bd007901f20000004f000000000222003602210000000002bf0000), (true,
                    0xda00cd00730000000001bd0218013300e8026e000000fc00000000), (true,
                    0x33f02e500350000025302c202b200000000029402e10298022d000000000000), (true,
                    0xde029e0000000000ce0145020c0000015700c7000001ab0000003001970000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 895
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 831 ([(true,
                    0x1de0000015d00000000000002b702dd00000000000000000000031a0233), (true,
                    0x152018f002e00000000000002510000018003550047028901390000), (true,
                    0x70000002c60000000000c9008f02580240005f003700a500000000), (true,
                    0x10a0317000000000000000000eb0000000002530000000000000084)]) hyt_4 x y W hy hs
                    (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 959
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 895 ([(true,
                    0xd1028e009b023f017e01af01ef00f9000002c501430000000002e700000000), (true,
                    0xd300000000000001bf00000000007e000000580000014e000000000069), (true,
                    0x338000000000000001d000001b400000000004900000000007a0000), (true,
                    0x23a00bf0000000000260000000002ef0000000000a401a2028202a000000000)]) hyt_5 x y W
                    hy hs (by omega) (by rw [hytlen_5]; omega) hW
    by_cases hxc_6 : x.val < 1023
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 959 ([(true,
                    0x2450000000000b00000019f000001ee01df000002bc01090000000000000075), (true,
                    0x17e01be0000015401e5000002060000000000b602f701680118000000000176), (true,
                    0x2e80000015300000000022c00000000000000f3000001f700000000), (true,
                    0x32b000001a500000000029600f200000000000002b401110000000000000354)]) hyt_6 x y W
                    hy hs (by omega) (by rw [hytlen_6]; omega) hW
    by_cases hxc_7 : x.val < 1087
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1023 ([(true,
                    0x30100000078025b009c00e10225000000ef00000000000002bc0000), (true,
                    0x740000016c003900ce030802a30022003f02fa019800000048), (true,
                    0x32c000000a50000003b019c03540000018100eb010602320000000000000000), (true,
                    0x113024000000000000000f9002f017a0000005f006e0000012b02820000)]) hyt_7 x y W hy
                    hs (by omega) (by rw [hytlen_7]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 1087 (([(true,
                    0xc400c702a901d80246000000ea00000000030200f101e8000002130000), (true,
                    0x1570000000001b000000336013c00000358011f000000000000035a02f1), (true,
                    0x24500000000012c000000fa0000022a00140297012b000000000000), (false, 0), (false,
                    0), (false, 0), (false, 0), (false, 0), (false, 0)] ++ [(false, 0), (false, 0),
                    (false, 0), (false, 489), (false, 715), (false, 0), (false, 821), (false, 0),
                    (false, 26)])) hyt_8 x y W hy hs (by omega) (by rw [hytlen_8]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1723 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1723 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
