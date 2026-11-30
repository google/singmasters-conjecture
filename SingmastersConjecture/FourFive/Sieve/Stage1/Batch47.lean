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
# Mordell–Weil Sieve Stage 1 Batch47 (Pillar 6)

Proves `sieve45_stage1_batch_47` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch47`). -/
theorem sieve45_stage1_batch_47 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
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
    (hlo : 0 ≤ x.val) (hhi : x.val < 575) :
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
      BinaryTree.node 3963800795322 (BinaryTree.node 1725631266347 (BinaryTree.node 762663625219
      (BinaryTree.node 306082710067 (BinaryTree.node 129524268549 (BinaryTree.node 30625394165
      (BinaryTree.node 4450288 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 94166131416 (BinaryTree.node 31837178922 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 269000653506 (BinaryTree.node
      233645227744 (BinaryTree.node 169090327495 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 286685860206 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 675027085381 (BinaryTree.node 569875864224 (BinaryTree.node 333846305557
      (BinaryTree.node 317988424499 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 577632972404 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      722002020326 (BinaryTree.node 702521998045 (BinaryTree.node 690791177329 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 748371316524 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1228175597333 (BinaryTree.node 932963269422
      (BinaryTree.node 869901874035 (BinaryTree.node 861499474377 (BinaryTree.node 795593347207
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 916858624974
      (BinaryTree.node 899118774533 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1012406124865 (BinaryTree.node 961461665096 (BinaryTree.node 946011284687
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1189520587858
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1405413163382 (BinaryTree.node
      1335520037668 (BinaryTree.node 1284215512312 (BinaryTree.node 1247647160048 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1396092596619 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1652389618328 (BinaryTree.node 1588184932562
      (BinaryTree.node 1442324661107 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1712750492291 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      2826582399625 (BinaryTree.node 2303450501105 (BinaryTree.node 1976302546151 (BinaryTree.node
      1844177035517 (BinaryTree.node 1802418276453 (BinaryTree.node 1730270651157 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1921057009967 (BinaryTree.node
      1890473224876 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      2123363979246 (BinaryTree.node 2029620367936 (BinaryTree.node 2013911661720 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2245593203249 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2599946211611 (BinaryTree.node 2480285669540
      (BinaryTree.node 2442437777939 (BinaryTree.node 2327378297148 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2491496424192 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2675436445745 (BinaryTree.node 2631039741798
      (BinaryTree.node 2630839782766 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2747059930932 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      3326515115407 (BinaryTree.node 3053274193706 (BinaryTree.node 2939372930973 (BinaryTree.node
      2929254337364 (BinaryTree.node 2856333743889 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3032321903031 (BinaryTree.node 2994674679201
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3270681866042
      (BinaryTree.node 3221407359570 (BinaryTree.node 3057869589862 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3321122634201 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 3681634103244 (BinaryTree.node 3602618004429
      (BinaryTree.node 3581697210733 (BinaryTree.node 3542441042330 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3630098342802 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3789629566439 (BinaryTree.node 3745732135321
      (BinaryTree.node 3720824069736 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3953516105304 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      6572883843145 (BinaryTree.node 5236781440607 (BinaryTree.node 4791615492322 (BinaryTree.node
      4249874164624 (BinaryTree.node 4040701870158 (BinaryTree.node 4026859027006 (BinaryTree.node
      4018238770996 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4085682145542 (BinaryTree.node 4059740161475 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4758733341983 (BinaryTree.node 4732793818046
      (BinaryTree.node 4568602847522 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4777771968820 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      5028848300535 (BinaryTree.node 4864957470510 (BinaryTree.node 4854674806016 (BinaryTree.node
      4800237614344 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4896741039340 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5136839747006
      (BinaryTree.node 5097649330440 (BinaryTree.node 5072742123405 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5215855030319 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 5962140836735 (BinaryTree.node 5635849320098
      (BinaryTree.node 5497355365109 (BinaryTree.node 5491959485129 (BinaryTree.node 5276036279338
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5597067429782
      (BinaryTree.node 5547792008370 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 5842430926929 (BinaryTree.node 5823802166705 (BinaryTree.node 5786156485637
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5889219649356
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 6188990234739 (BinaryTree.node
      6071418915300 (BinaryTree.node 6041711073735 (BinaryTree.node 5991894696547 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6187638372918 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 6515473758316 (BinaryTree.node 6338190567246
      (BinaryTree.node 6326981480490 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6552233139798 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node
      7919355365245 (BinaryTree.node 7339387123590 (BinaryTree.node 7088203063067 (BinaryTree.node
      6842174063769 (BinaryTree.node 6788855139874 (BinaryTree.node 6662775652839 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7016058584047 (BinaryTree.node
      6928002590732 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      7166085303410 (BinaryTree.node 7105725781317 (BinaryTree.node 7092843925111 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7230290021810 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 7570826181560 (BinaryTree.node 7482956239838
      (BinaryTree.node 7413063791858 (BinaryTree.node 7376148936811 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7534262863638 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 7857011637808 (BinaryTree.node 7806069318297
      (BinaryTree.node 7590298405867 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 7901618904136 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      8500488356169 (BinaryTree.node 8096473292776 (BinaryTree.node 7956975532865 (BinaryTree.node
      7948574926383 (BinaryTree.node 7934646387026 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 8055809535443 (BinaryTree.node 8022880973295
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 8248600296968
      (BinaryTree.node 8240842827394 (BinaryTree.node 8115954869891 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8484628336591 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 8649383465155 (BinaryTree.node 8549474579634
      (BinaryTree.node 8531790349028 (BinaryTree.node 8512391848317 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8584828341194 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 8786636812296 (BinaryTree.node 8776999130843
      (BinaryTree.node 8724308834080 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8787853447861 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (3963800795322, 146,
      1106) (BinaryTree.node (1725631266347, 188, 1140) (BinaryTree.node (762663625219, 156,
      513) (BinaryTree.node (306082710067, 177, 1182) (BinaryTree.node (129524268549, 218,
      1356) (BinaryTree.node (30625394165, 101, 1546) (BinaryTree.node (4450288, 126,
      286) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (94166131416, 98,
      78) (BinaryTree.node (31837178922, 107,
      21) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (269000653506,
      248, 248) (BinaryTree.node (233645227744, 139, 302) (BinaryTree.node (169090327495, 155,
      222) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (286685860206, 72,
      16) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (675027085381, 169,
      977) (BinaryTree.node (569875864224, 237, 1635) (BinaryTree.node (333846305557, 91,
      1465) (BinaryTree.node (317988424499, 211,
      1264) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (577632972404,
      26, 1468) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (722002020326, 125,
      1559) (BinaryTree.node (702521998045, 224, 0) (BinaryTree.node (690791177329, 160,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (748371316524, 105,
      575) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1228175597333, 90,
      288) (BinaryTree.node (932963269422, 81, 1652) (BinaryTree.node (869901874035, 21,
      1197) (BinaryTree.node (861499474377, 100, 339) (BinaryTree.node (795593347207, 215,
      1448) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (916858624974,
      39, 40) (BinaryTree.node (899118774533, 241,
      1035) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1012406124865,
      86, 1219) (BinaryTree.node (961461665096, 47, 520) (BinaryTree.node (946011284687, 227,
      543) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1189520587858,
      148, 1224) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1405413163382, 142,
      1692) (BinaryTree.node (1335520037668, 3, 0) (BinaryTree.node (1284215512312, 187,
      1550) (BinaryTree.node (1247647160048, 131,
      1327) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1396092596619,
      94, 775) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1652389618328, 201,
      382) (BinaryTree.node (1588184932562, 7, 0) (BinaryTree.node (1442324661107, 36,
      222) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1712750492291,
      50, 263) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2826582399625, 2,
      0) (BinaryTree.node (2303450501105, 176, 0) (BinaryTree.node (1976302546151, 165,
      837) (BinaryTree.node (1844177035517, 234, 482) (BinaryTree.node (1802418276453, 198,
      584) (BinaryTree.node (1730270651157, 14,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1921057009967, 134,
      1467) (BinaryTree.node (1890473224876, 144,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (2123363979246, 70,
      1578) (BinaryTree.node (2029620367936, 66, 1450) (BinaryTree.node (2013911661720, 247,
      188) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2245593203249,
      46, 1406) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2599946211611, 179,
      114) (BinaryTree.node (2480285669540, 150, 1099) (BinaryTree.node (2442437777939, 22,
      1683) (BinaryTree.node (2327378297148, 52,
      1584) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2491496424192,
      77, 499) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2675436445745, 67,
      234) (BinaryTree.node (2631039741798, 140, 1685) (BinaryTree.node (2630839782766, 44,
      1321) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2747059930932,
      195, 812) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3326515115407, 178,
      1286) (BinaryTree.node (3053274193706, 20, 92) (BinaryTree.node (2939372930973, 68,
      1437) (BinaryTree.node (2929254337364, 89, 550) (BinaryTree.node (2856333743889, 236,
      1683) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3032321903031,
      29, 97) (BinaryTree.node (2994674679201, 181,
      413) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (3270681866042,
      123, 723) (BinaryTree.node (3221407359570, 62, 425) (BinaryTree.node (3057869589862, 143,
      1536) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3321122634201,
      111, 1304) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3681634103244, 53,
      816) (BinaryTree.node (3602618004429, 217, 1227) (BinaryTree.node (3581697210733, 196,
      347) (BinaryTree.node (3542441042330, 61,
      584) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3630098342802,
      133, 123) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3789629566439, 10,
      0) (BinaryTree.node (3745732135321, 43, 137) (BinaryTree.node (3720824069736, 233,
      288) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (3953516105304,
      251, 1620) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (6572883843145, 206,
      1584) (BinaryTree.node (5236781440607, 56, 858) (BinaryTree.node (4791615492322, 228,
      900) (BinaryTree.node (4249874164624, 17, 378) (BinaryTree.node (4040701870158, 229,
      1594) (BinaryTree.node (4026859027006, 24, 305) (BinaryTree.node (4018238770996, 137,
      544) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4085682145542,
      63, 969) (BinaryTree.node (4059740161475, 45,
      1669) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (4758733341983,
      207, 521) (BinaryTree.node (4732793818046, 189, 239) (BinaryTree.node (4568602847522, 235,
      1190) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4777771968820,
      23, 79) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (5028848300535, 242,
      66) (BinaryTree.node (4864957470510, 1, 0) (BinaryTree.node (4854674806016, 106,
      1123) (BinaryTree.node (4800237614344, 115,
      1678) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4896741039340,
      173, 1498) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5136839747006, 199,
      676) (BinaryTree.node (5097649330440, 19, 1233) (BinaryTree.node (5072742123405, 209,
      1343) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5215855030319,
      35, 688) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (5962140836735, 16,
      0) (BinaryTree.node (5635849320098, 164, 293) (BinaryTree.node (5497355365109, 141,
      586) (BinaryTree.node (5491959485129, 74, 935) (BinaryTree.node (5276036279338, 191,
      798) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5597067429782,
      190, 341) (BinaryTree.node (5547792008370, 129,
      932) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (5842430926929,
      30, 756) (BinaryTree.node (5823802166705, 71, 1034) (BinaryTree.node (5786156485637, 223,
      890) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5889219649356,
      163, 1103) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6188990234739, 38,
      1423) (BinaryTree.node (6071418915300, 57, 159) (BinaryTree.node (6041711073735, 172,
      1455) (BinaryTree.node (5991894696547, 250,
      350) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6187638372918,
      208, 0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6515473758316, 167,
      121) (BinaryTree.node (6338190567246, 102, 805) (BinaryTree.node (6326981480490, 175,
      81) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (6552233139798,
      168, 79) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (7919355365245, 11,
      0) (BinaryTree.node (7339387123590, 192, 0) (BinaryTree.node (7088203063067, 238,
      607) (BinaryTree.node (6842174063769, 87, 434) (BinaryTree.node (6788855139874, 186,
      592) (BinaryTree.node (6662775652839, 130,
      231) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7016058584047,
      54, 653) (BinaryTree.node (6928002590732, 108,
      858) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (7166085303410,
      51, 179) (BinaryTree.node (7105725781317, 202, 724) (BinaryTree.node (7092843925111, 64,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7230290021810, 245,
      1298) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (7570826181560, 121,
      33) (BinaryTree.node (7482956239838, 249, 373) (BinaryTree.node (7413063791858, 110,
      1062) (BinaryTree.node (7376148936811, 216,
      453) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7534262863638,
      65, 1315) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (7857011637808, 205,
      1056) (BinaryTree.node (7806069318297, 166, 1190) (BinaryTree.node (7590298405867, 162,
      1529) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7901618904136,
      213, 922) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (8500488356169, 41,
      1563) (BinaryTree.node (8096473292776, 127, 405) (BinaryTree.node (7956975532865, 152,
      215) (BinaryTree.node (7948574926383, 231, 659) (BinaryTree.node (7934646387026, 9,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8055809535443, 96,
      0) (BinaryTree.node (8022880973295, 37,
      1407) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (8248600296968,
      15, 0) (BinaryTree.node (8240842827394, 226, 769) (BinaryTree.node (8115954869891, 28,
      1348) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8484628336591,
      161, 773) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8649383465155, 97,
      97) (BinaryTree.node (8549474579634, 4, 0) (BinaryTree.node (8531790349028, 180,
      154) (BinaryTree.node (8512391848317, 75,
      1234) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8584828341194,
      113, 411) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8786636812296, 145,
      196) (BinaryTree.node (8776999130843, 194, 414) (BinaryTree.node (8724308834080, 154,
      522) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8787853447861,
      151, 807) (BinaryTree.nil) (BinaryTree.nil)))))))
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
  have hyt_0 : sieve45CheckM1Tree 1723 11902 1034 true bst 0 ([(true,
      0x2f1000000e400a701af0242000001130267000002c30019000500050005), (true,
      0x1ec020a00000000000000000000011202ee002d00000000000000e7003e0000), (true,
      0x332001800000269018f027600000000021200000000000000ee00000000), (true,
      0x23e00be011e00000000000000140000034f02b70110000000000000)]) = true := by decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x2f1000000e400a701af0242000001130267000002c30019000500050005), (true,
      0x1ec020a00000000000000000000011202ee002d00000000000000e7003e0000), (true,
      0x332001800000269018f027600000000021200000000000000ee00000000), (true,
      0x23e00be011e00000000000000140000034f02b70110000000000000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 1723 11902 1034 true bst 64 ([(true,
      0x31c00000000000002720179000000c0000000000072032f000000ef0000), (true,
      0x30c02b60000032700000006000002820335020900000333000002aa00000000), (true,
      0xfb000000000254000001470000000000000000021c01d0029a00000340), (true,
      0x21002f2000001b20000000000000000000000000000018002ef000002bd0050)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x31c00000000000002720179000000c0000000000072032f000000ef0000), (true,
      0x30c02b60000032700000006000002820335020900000333000002aa00000000), (true,
      0xfb000000000254000001470000000000000000021c01d0029a00000340), (true,
      0x21002f2000001b20000000000000000000000000000018002ef000002bd0050)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 1723 11902 1034 true bst 128 ([(true,
      0x2eb000000b40000033c0000012c002600d10171000000000000006900000000), (true,
      0x2b901da0000003e02c3010b000000000137024a000002980193033702370000), (true,
      0x328000002bc0000000000000210000001b7028a00ec0188028e01c300000000), (true,
      0x1e300e10000030d02df034a016e007d000000fe000000000000000000000000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x2eb000000b40000033c0000012c002600d10171000000000000006900000000), (true,
      0x2b901da0000003e02c3010b000000000137024a000002980193033702370000), (true,
      0x328000002bc0000000000000210000001b7028a00ec0188028e01c300000000), (true,
      0x1e300e10000030d02df034a016e007d000000fe000000000000000000000000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 1723 11902 1034 true bst 192 ([(true,
      0x2b700000000000002f800cb0000000000000000000000990000), (true,
      0x17702c8012e031a000002e2018b0000000000000000028901c00126), (true,
      0x5b0000000002200000000001de000000000161027c00000000000000000000), (true,
      0x242031f02eb0114006500000000014a00000049000000000000)]) = true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true, 0x2b700000000000002f800cb0000000000000000000000990000),
      (true, 0x17702c8012e031a000002e2018b0000000000000000028901c00126), (true,
      0x5b0000000002200000000001de000000000161027c00000000000000000000), (true,
      0x242031f02eb0114006500000000014a00000049000000000000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 1723 11902 1034 true bst 256 ([(true,
      0x11006d000001c000cd00000000000000000000001b000000690000), (true,
      0x2b400d101b4017502d70000020f028f00000000000000000240000000000000), (true,
      0x1dc000003140130000000000338022a01a100bd02c602f300000000000002c5), (true,
      0xf50089033203210115001b035102af0141026f017300000351005a00a90149)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x11006d000001c000cd00000000000000000000001b000000690000), (true,
      0x2b400d101b4017502d70000020f028f00000000000000000240000000000000), (true,
      0x1dc000003140130000000000338022a01a100bd02c602f300000000000002c5), (true,
      0xf50089033203210115001b035102af0141026f017300000351005a00a90149)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 1723 11902 1034 true bst 320 ([(true,
      0xa20000023c00000000000001690000000000ff000001020356034900000000), (true,
      0x6e00a5000000000014030000b300dc000001e502e2027d009700000000), (true,
      0x23501bf00000000004f019100000000024e01a5022b029400e102bf01200000), (true,
      0x147006e00000000000000c90000020f000000000250005a02660000)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(true,
      0xa20000023c00000000000001690000000000ff000001020356034900000000), (true,
      0x6e00a5000000000014030000b300dc000001e502e2027d009700000000), (true,
      0x23501bf00000000004f019100000000024e01a5022b029400e102bf01200000), (true,
      0x147006e00000000000000c90000020f000000000250005a02660000)]) = 64 := by decide
  have hyt_6 : sieve45CheckM1Tree 1723 11902 1034 true bst 384 ([(true,
      0x1900db015b000000000000000000000263000002f000000000), (true,
      0x2103300072000000000182000000000000000001f8007c033700000274), (true,
      0x13a0177000002e300000000000000d702600128000000000000), (true,
      0x4b00000000017d000000500000002f0314016000000000026a0000000002dc)]) = true := by
        decide +kernel
  have hytlen_6 : sieve45YTreeLen ([(true, 0x1900db015b000000000000000000000263000002f000000000),
      (true, 0x2103300072000000000182000000000000000001f8007c033700000274), (true,
      0x13a0177000002e300000000000000d702600128000000000000), (true,
      0x4b00000000017d000000500000002f0314016000000000026a0000000002dc)]) = 64 := by decide
  have hyt_7 : sieve45CheckM1Tree 1723 11902 1034 true bst 448 ([(true,
      0x5100ba000002650000034c00f40000029800d6000000000000000003210202), (true,
      0x2bb02b90000000000000000004f00000000000000000000000002f00000), (true,
      0x7e0304000000a70000000000000092000002ad0045000000000000), (true,
      0x21701a1022f00000000006100000235020601f8000001c500000041034c0000)]) = true := by
        decide +kernel
  have hytlen_7 : sieve45YTreeLen ([(true,
      0x5100ba000002650000034c00f40000029800d6000000000000000003210202), (true,
      0x2bb02b90000000000000000004f00000000000000000000000002f00000), (true,
      0x7e0304000000a70000000000000092000002ad0045000000000000), (true,
      0x21701a1022f00000000006100000235020601f8000001c500000041034c0000)]) = 64 := by decide
  have hyt_8 : sieve45CheckM1Tree 1723 11902 1034 true bst 512 (([(true,
      0x28601f501850021032e0000000000000146035c00000000000000000000), (true,
      0x193008901ab0337000001a10098000000000165020901a601ea014d0000), (true,
      0x1a3015e000000000000000000ab005a016b000002720000022d000000000000), (false, 250), (false, 0),
      (false, 0), (false, 547), (false, 298), (false, 737)] ++ [(false, 20), (false, 0), (false,
      0), (false, 359), (false, 0), (false, 0), (false, 805), (false, 0), (false, 304)])) = true :=
      by decide +kernel
  have hytlen_8 : sieve45YTreeLen (([(true,
      0x28601f501850021032e0000000000000146035c00000000000000000000), (true,
      0x193008901ab0337000001a10098000000000165020901a601ea014d0000), (true,
      0x1a3015e000000000000000000ab005a016b000002720000022d000000000000), (false, 250), (false, 0),
      (false, 0), (false, 547), (false, 298), (false, 737)] ++ [(false, 20), (false, 0), (false,
      0), (false, 359), (false, 0), (false, 0), (false, 805), (false, 0), (false, 304)])) = 63 := by
        decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (11902 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 1723 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x2f1000000e400a701af0242000001130267000002c30019000500050005), (true,
                    0x1ec020a00000000000000000000011202ee002d00000000000000e7003e0000), (true,
                    0x332001800000269018f027600000000021200000000000000ee00000000), (true,
                    0x23e00be011e00000000000000140000034f02b70110000000000000)]) hyt_0 x y W hy hs
                    (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x31c00000000000002720179000000c0000000000072032f000000ef0000), (true,
                    0x30c02b60000032700000006000002820335020900000333000002aa00000000), (true,
                    0xfb000000000254000001470000000000000000021c01d0029a00000340), (true,
                    0x21002f2000001b20000000000000000000000000000018002ef000002bd0050)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x2eb000000b40000033c0000012c002600d10171000000000000006900000000), (true,
                    0x2b901da0000003e02c3010b000000000137024a000002980193033702370000), (true,
                    0x328000002bc0000000000000210000001b7028a00ec0188028e01c300000000), (true,
                    0x1e300e10000030d02df034a016e007d000000fe000000000000000000000000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x2b700000000000002f800cb0000000000000000000000990000), (true,
                    0x17702c8012e031a000002e2018b0000000000000000028901c00126), (true,
                    0x5b0000000002200000000001de000000000161027c00000000000000000000), (true,
                    0x242031f02eb0114006500000000014a00000049000000000000)]) hyt_3 x y W hy hs
                      (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x11006d000001c000cd00000000000000000000001b000000690000), (true,
                    0x2b400d101b4017502d70000020f028f00000000000000000240000000000000), (true,
                    0x1dc000003140130000000000338022a01a100bd02c602f300000000000002c5), (true,
                    0xf50089033203210115001b035102af0141026f017300000351005a00a90149)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    by_cases hxc_5 : x.val < 384
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(true,
                    0xa20000023c00000000000001690000000000ff000001020356034900000000), (true,
                    0x6e00a5000000000014030000b300dc000001e502e2027d009700000000), (true,
                    0x23501bf00000000004f019100000000024e01a5022b029400e102bf01200000), (true,
                    0x147006e00000000000000c90000020f000000000250005a02660000)]) hyt_5 x y W hy hs
                    (by omega) (by rw [hytlen_5]; omega) hW
    by_cases hxc_6 : x.val < 448
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 384 ([(true,
                    0x1900db015b000000000000000000000263000002f000000000), (true,
                    0x2103300072000000000182000000000000000001f8007c033700000274), (true,
                    0x13a0177000002e300000000000000d702600128000000000000), (true,
                    0x4b00000000017d000000500000002f0314016000000000026a0000000002dc)]) hyt_6 x y W
                    hy hs (by omega) (by rw [hytlen_6]; omega) hW
    by_cases hxc_7 : x.val < 512
    · exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 448 ([(true,
                    0x5100ba000002650000034c00f40000029800d6000000000000000003210202), (true,
                    0x2bb02b90000000000000000004f00000000000000000000000002f00000), (true,
                    0x7e0304000000a70000000000000092000002ad0045000000000000), (true,
                    0x21701a1022f00000000006100000235020601f8000001c500000041034c0000)]) hyt_7 x y W
                    hy hs (by omega) (by rw [hytlen_7]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 1723 11902 1034 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 512 (([(true,
                    0x28601f501850021032e0000000000000146035c00000000000000000000), (true,
                    0x193008901ab0337000001a10098000000000165020901a601ea014d0000), (true,
                    0x1a3015e000000000000000000ab005a016b000002720000022d000000000000), (false,
                    250), (false, 0), (false, 0), (false, 547), (false, 298), (false,
                    737)] ++ [(false, 20), (false, 0), (false, 0), (false, 359), (false, 0),
                    (false, 0), (false, 805), (false, 0), (false, 304)])) hyt_8 x y W hy hs
                      (by omega) (by rw [hytlen_8]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1723 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 1723 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
