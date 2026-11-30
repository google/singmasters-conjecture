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
# Mordell–Weil Sieve Stage 1 P2_599_2 (Pillar 6)

Proves `sieve45_stage1_p2_599_2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_599_2`). -/
theorem sieve45_stage1_p2_599_2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 599) [Fact (Nat.Prime 599)] [Fact ((5 : ZMod 599) ≠ 0)]
    (h2 : (2 : ZMod 599) ≠ 0)
    (x y W : ZMod 599)
    (hy : y ^ 2 = (curvePoly45 (ZMod 599)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 599)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 599 h2 0 + m 1 • sieve45BasisModP 599 h2 1 +
      m 2 • sieve45BasisModP 599 h2 2 + m 3 • sieve45BasisModP 599 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 599)⁻¹ * y + 5)
    (hlo : 400 ≤ x.val) (hhi : x.val < 599) :
    Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 ((((147 : ℤ) *
      m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = true :=
  by
  rcases hArith 599 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 599 h2 0
  set P1 := sieve45BasisModP 599 h2 1
  set P2 := sieve45BasisModP 599 h2 2
  set P3 := sieve45BasisModP 599 h2 3
  have hkr_0 : sieve45LinComb 599 (1562) (0) (0) (11715) = s45Zero := by decide +kernel
  have hk0 : (1562 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (11715 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 599 h2 valid toJ hM (1562) (0) (0) (11715)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 599 (0) (781) (4686) (6248) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (781 : ℤ) • P1 + (4686 : ℤ) • P2 + (6248 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 599 h2 valid toJ hM (0) (781) (4686) (6248)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 599 (0) (0) (5467) (10153) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (5467 : ℤ) • P2 + (10153 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 599 h2 valid toJ hM (0) (0) (5467) (10153)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 599 (0) (0) (0) (14058) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (14058 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 599 h2 valid toJ hM (0) (0) (0) (14058)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 599 (781) (0) (3124) (11715) = s45Deg2 485 104 490 188 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 599 h2 valid toJ hM (781) (0) (3124) (11715)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 485 104 490 188) := hdg_0.1
  set g0 : J45 (ZMod 599) := toJ (s45Deg2 485 104 490 188)
  have hg0_eq : g0 = (781 : ℤ) • P0 + (0 : ℤ) • P1 + (3124 : ℤ) • P2 + (11715 : ℤ) • P3 := hdg_0.2
  have hord0 : (252 : ℤ) • g0 = 0 := by
    have hlin : (252 : ℤ) • g0 = (126 : ℤ) • ((1562 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (11715 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (781 : ℤ) • P1 + (4686 : ℤ) • P2 +
        (6248 : ℤ) • P3) + (144 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (5467 : ℤ) • P2 +
        (10153 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (14058 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
      (14 : ℤ) * m 3) % (252 : ℤ)).toNat
  have ha0_lt : a0 < 252 := by
    have hnn : 0 ≤ ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
        (14 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ) <
        (252 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
        (14 : ℤ) * m 3) % (252 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
        (14 : ℤ) * m 3) % (252 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
        (14 : ℤ) * m 3) (252 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (252 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (781 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (781 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) • g0) +
        (((-73 : ℤ) * m 0 + (-22 : ℤ) * m 1 + (-113 : ℤ) * m 2 + (-7 : ℤ) *
        m 3) • ((1562 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (11715 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (781 : ℤ) • P1 + (4686 : ℤ) • P2 + (6248 : ℤ) • P3) +
        ((-84 : ℤ) * m 0 + (-26 : ℤ) * m 1 + (-129 : ℤ) * m 2 + (-8 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (5467 : ℤ) • P2 + (10153 : ℤ) • P3) + (-m 0 + -m 2) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (14058 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 599 (sieve45Nsmul 599 126 (s45Deg2 485 104 490 188)) &&
      !(sieve45DivEq (sieve45Nsmul 599 126 (s45Deg2 485 104 490 188)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (126 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 599 (sieve45Nsmul 599 126 (s45Deg2 485 104 490 188)) hnz_q2_chk.1
    rcases hComb.2.2.1 599 h2 valid toJ hM 126
        (by decide) (s45Deg2 485 104 490 188) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 599 126 (s45Deg2 485 104 490 188)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 599 126 (s45Deg2 485 104 490 188)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 599 (sieve45Nsmul 599 84 (s45Deg2 485 104 490 188)) &&
      !(sieve45DivEq (sieve45Nsmul 599 84 (s45Deg2 485 104 490 188)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (84 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 599 (sieve45Nsmul 599 84 (s45Deg2 485 104 490 188)) hnz_q3_chk.1
    rcases hComb.2.2.1 599 h2 valid toJ hM 84
        (by decide) (s45Deg2 485 104 490 188) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 599 84 (s45Deg2 485 104 490 188)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 599 84 (s45Deg2 485 104 490 188)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 599 (sieve45Nsmul 599 36 (s45Deg2 485 104 490 188)) &&
      !(sieve45DivEq (sieve45Nsmul 599 36 (s45Deg2 485 104 490 188)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (36 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 599 (sieve45Nsmul 599 36 (s45Deg2 485 104 490 188)) hnz_q7_chk.1
    rcases hComb.2.2.1 599 h2 valid toJ hM 36
        (by decide) (s45Deg2 485 104 490 188) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 599 36 (s45Deg2 485 104 490 188)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 599 36 (s45Deg2 485 104 490 188)) s45Zero = true := by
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
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 599 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 599 a2 b2 w
            match Nat.beq r.1 599 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 599 a2 b2 w).1 599 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 599 a2 b2 w).1 ≠ 599 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 599 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 599)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 599 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 485 104 490 188, 0), (s45Deg2 129 54 530 309,
      0), (s45Deg2 369 561 396 591, 141), (s45Deg2 204 328 509 281, 33), (s45Deg2 86 197 11 379,
      31), (s45Deg2 239 410 186 523, 1), (s45Deg2 380 379 469 474, 241), (s45Deg2 270 528 291 365,
      406), (s45Deg2 587 568 134 268, 91), (s45Deg2 481 16 482 590, 537), (s45Deg2 418 124 251 598,
      34), (s45Deg2 187 386 373 369, 124), (s45Deg2 413 49 285 382, 9), (s45Deg2 36 259 598 206,
      292), (s45Deg2 405 504 262 379, 354)]
  have hbaby_chk : chkChain (s45Deg2 485 104 490 188) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 16 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 485 104 490 188) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 599 (s45Deg2 5 233 584 537) && sieve45DivEq (stepAdd
      (getBaby 15) (s45Deg2 485 104 490 188) 111) (s45Deg2 5 233 584 537)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 5 233 584 537) ∧ toJ (s45Deg2 5 233 584 537) = (16 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 15) (s45Deg2 485 104 490 188) 111 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 599 _ hstepB_chk.1
    rcases hgetBaby 15 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 15) (s45Deg2 485 104 490 188) 111 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 5 233 584 537, 0), (s45Deg2 117 2 518 17,
      0), (s45Deg2 243 461 492 575, 541), (s45Deg2 101 41 391 305, 376), (s45Deg2 562 242 337 172,
      175), (s45Deg2 526 47 321 188, 554), (s45Deg2 425 160 153 395, 91), (s45Deg2 295 561 420 172,
      589), (s45Deg2 551 374 318 533, 41), (s45Deg2 69 65 190 396, 380), (s45Deg2 165 269 40 333,
      69), (s45Deg2 319 65 191 309, 143), (s45Deg2 384 120 17 257, 286), (s45Deg2 374 508 55 40,
      409), (s45Deg2 187 386 226 230, 514)]
  have hgiant_chk : chkChain (s45Deg2 5 233 584 537) giantTail s45Zero = true := by decide +kernel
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
          hchkChain (s45Deg2 5 233 584 537) ((16 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 59021798758 (BinaryTree.node 37087969687 (BinaryTree.node 8483332777
      (BinaryTree.node 5197150067 (BinaryTree.node 2135456274 (BinaryTree.node 1246309551
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3136391344 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 6210786970 (BinaryTree.node 6178288882 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 14027532844 (BinaryTree.node 13331031927
      (BinaryTree.node 9985254737 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 34273045368 (BinaryTree.node 33836406101 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))) (BinaryTree.node 42390884064 (BinaryTree.node 40520860814 (BinaryTree.node
      39648887872 (BinaryTree.node 37308905627 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 42302747227 (BinaryTree.node 40534870517 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 45509571071 (BinaryTree.node 44514856938 (BinaryTree.node
      44488967571 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 55241433026
      (BinaryTree.node 54810042938 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
      (BinaryTree.node 88419016773 (BinaryTree.node 74078850593 (BinaryTree.node 68696073945
      (BinaryTree.node 65801805719 (BinaryTree.node 60257792027 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 66066971420 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 73712508506
      (BinaryTree.node 69025797466 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 84465139787 (BinaryTree.node 81459785523 (BinaryTree.node 79443991596
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 87891038480
      (BinaryTree.node 86563592776 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 112471442494 (BinaryTree.node 91645011465 (BinaryTree.node 89364516259
      (BinaryTree.node 89305511068 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 101691464799 (BinaryTree.node 94680781728 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 120470865693 (BinaryTree.node 115623044221
      (BinaryTree.node 114926679656 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 126818803774 (BinaryTree.node 122743610954 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (59021798758, 46,
      452) (BinaryTree.node (37087969687, 80, 0) (BinaryTree.node (8483332777, 163,
      226) (BinaryTree.node (5197150067, 204, 471) (BinaryTree.node (2135456274, 49,
      454) (BinaryTree.node (1246309551, 214,
      354) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3136391344, 200,
      226) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6210786970, 166,
      139) (BinaryTree.node (6178288882, 167,
      442) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (14027532844, 79,
      171) (BinaryTree.node (13331031927, 236, 69) (BinaryTree.node (9985254737, 94,
      160) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (34273045368, 103,
      75) (BinaryTree.node (33836406101, 234,
      73) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (42390884064,
      165, 110) (BinaryTree.node (40520860814, 96, 0) (BinaryTree.node (39648887872, 226,
      40) (BinaryTree.node (37308905627, 181,
      9) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (42302747227, 130,
      442) (BinaryTree.node (40534870517, 105,
      362) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (45509571071,
      187, 364) (BinaryTree.node (44514856938, 198, 462) (BinaryTree.node (44488967571, 14,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (55241433026, 208,
      0) (BinaryTree.node (54810042938, 150,
      582) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (88419016773,
      147, 214) (BinaryTree.node (74078850593, 82, 34) (BinaryTree.node (68696073945, 210,
      122) (BinaryTree.node (65801805719, 74, 556) (BinaryTree.node (60257792027, 42,
      127) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (66066971420, 127,
      541) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (73712508506, 44,
      254) (BinaryTree.node (69025797466, 59,
      314) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (84465139787,
      238, 157) (BinaryTree.node (81459785523, 5, 0) (BinaryTree.node (79443991596, 33,
      56) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (87891038480, 154,
      37) (BinaryTree.node (86563592776, 87,
      197) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (112471442494,
      6, 0) (BinaryTree.node (91645011465, 71, 49) (BinaryTree.node (89364516259, 231,
      553) (BinaryTree.node (89305511068, 26,
      261) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (101691464799,
      191, 567) (BinaryTree.node (94680781728, 149,
      43) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (120470865693, 89,
      77) (BinaryTree.node (115623044221, 16, 0) (BinaryTree.node (114926679656, 173,
      496) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (126818803774,
      203, 147) (BinaryTree.node (122743610954, 86,
      218) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 16)) (getBaby (c0 % 16)) w0
          Nat.beq pk pk' && Nat.blt c0 252 && Nat.testBit
            0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 c0 &&
            sieve45DivCanonical 599 dc && Nat.beq (sieve45DivPack 599 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        252 ∧ Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 c0 =
        true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 599 dc = pk := by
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
          have hne := hComb.2.1 599 _ hchk.1.1.1.2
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
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 64073871274 (BinaryTree.node 39242637841 (BinaryTree.node 13867396621
      (BinaryTree.node 3839889618 (BinaryTree.node 1976644775 (BinaryTree.node 1246309551
      (BinaryTree.node 529836 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      340218043 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1351572760 (BinaryTree.node
      1328530331 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1792906205 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2784863154 (BinaryTree.node 2135456274 (BinaryTree.node
      2036796929 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2554379230 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3136391344 (BinaryTree.node 3023088216 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 3752577802 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 7756432607 (BinaryTree.node 6178288882 (BinaryTree.node 5440350326
      (BinaryTree.node 5197150067 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 6019336583
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6606621515 (BinaryTree.node 6210786970
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7509316912 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 11559486202 (BinaryTree.node 8617269483 (BinaryTree.node
      8483332777 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 9985254737 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 13331031927 (BinaryTree.node 12248450220 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 13595384900 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 26912455208 (BinaryTree.node 16622777797 (BinaryTree.node 14422959953
      (BinaryTree.node 14027532844 (BinaryTree.node 13873033543 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 14286245194 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 15809055527
      (BinaryTree.node 14904087326 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 16482846168
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 21654176596 (BinaryTree.node 20869654156
      (BinaryTree.node 17471088083 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 20949202885
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 24423879789 (BinaryTree.node 24372805177
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 26293213461 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 34246143180 (BinaryTree.node 31007715396
      (BinaryTree.node 28096490319 (BinaryTree.node 27262502961 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 28099683458 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 33836406101
      (BinaryTree.node 32036716882 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 34118706062
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 37087969687 (BinaryTree.node 34549540488
      (BinaryTree.node 34273045368 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 34691512986
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 37308905627 (BinaryTree.node 37117940984
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 37643325781 (BinaryTree.nil)
      (BinaryTree.nil))))))) (BinaryTree.node 52283453548 (BinaryTree.node 45912227868
      (BinaryTree.node 42302747227 (BinaryTree.node 40534870517 (BinaryTree.node 39648887872
      (BinaryTree.node 39589488733 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 40520860814
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 40973299221 (BinaryTree.node 40581532285
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 41063202368 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 44004527309 (BinaryTree.node 43565506505 (BinaryTree.node
      42390884064 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 43776272612 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 44514856938 (BinaryTree.node 44488967571 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 45509571071 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 47543285097 (BinaryTree.node 47002599572 (BinaryTree.node 46440094282
      (BinaryTree.node 46262778206 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 46751082463
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 47404372820 (BinaryTree.node 47075724623
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 47494247659 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 50402887018 (BinaryTree.node 49509941768 (BinaryTree.node
      49206414216 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 49513692999 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 51648802436 (BinaryTree.node 50903712762 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 51972216901 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 58763436624 (BinaryTree.node 55241433026 (BinaryTree.node 54371767104
      (BinaryTree.node 52539748585 (BinaryTree.node 52482527677 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 53820886593 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 54810042938
      (BinaryTree.node 54405623336 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 54875103471
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 57647821087 (BinaryTree.node 56984450585
      (BinaryTree.node 55446190846 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 57370288391
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 58623650271 (BinaryTree.node 57717102059
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 58749606468 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 62352470256 (BinaryTree.node 60576210706
      (BinaryTree.node 59928039310 (BinaryTree.node 59021798758 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 60257792027 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 62095434492
      (BinaryTree.node 60934041507 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 62185880265
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 63152419135 (BinaryTree.node 62887276958
      (BinaryTree.node 62474110574 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 63070237399
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 63659319137 (BinaryTree.node 63262022976
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))) (BinaryTree.node 89364516259
      (BinaryTree.node 76670439916 (BinaryTree.node 70190530872 (BinaryTree.node 66601391698
      (BinaryTree.node 65801805719 (BinaryTree.node 65294734095 (BinaryTree.node 64880455922
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 65691823348 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 66066971420 (BinaryTree.node 65883954841 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 66479764938 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 68377979650 (BinaryTree.node 66858876568 (BinaryTree.node 66768486637
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 68020361257 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 69025797466 (BinaryTree.node 68696073945 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 69932219566 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 73712508506 (BinaryTree.node 71306657555 (BinaryTree.node 70330609299
      (BinaryTree.node 70204687194 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 71236723739
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 71969415549 (BinaryTree.node 71583831205
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 73508233186 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 74582309832 (BinaryTree.node 74144393624 (BinaryTree.node
      74078850593 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 74548711476 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 76414367125 (BinaryTree.node 75132948391 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 76471962537 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 83041672950 (BinaryTree.node 81411229089 (BinaryTree.node 78551543070
      (BinaryTree.node 77305226742 (BinaryTree.node 76982081805 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 78050596422 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 79443991596
      (BinaryTree.node 79440566807 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 79747555336
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 81951252176 (BinaryTree.node 81550028786
      (BinaryTree.node 81459785523 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 81878704021
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 82513946822 (BinaryTree.node 82202774069
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 82691126134 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 86651268429 (BinaryTree.node 84949462225
      (BinaryTree.node 84439361810 (BinaryTree.node 83444883199 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 84465139787 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 85388786269
      (BinaryTree.node 85177602400 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 86563592776
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 88419016773 (BinaryTree.node 87980535833
      (BinaryTree.node 87891038480 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 88372390281
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 89305511068 (BinaryTree.node 88432993548
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node 115081466817
      (BinaryTree.node 101691464799 (BinaryTree.node 94680781728 (BinaryTree.node 91836528688
      (BinaryTree.node 91310626555 (BinaryTree.node 89711586501 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 91645011465 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 94262525414
      (BinaryTree.node 91866118357 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 94404723308
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 96917266508 (BinaryTree.node 94835728884
      (BinaryTree.node 94707699690 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 95117464095
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 100854479830 (BinaryTree.node 97946347558
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 100857745109 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 111483408501 (BinaryTree.node 104581333523
      (BinaryTree.node 102661135903 (BinaryTree.node 102041796598 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 104530508651 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      108005089515 (BinaryTree.node 107299975296 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      108084848430 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 114050132452
      (BinaryTree.node 112471442494 (BinaryTree.node 112331509343 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 113145308409 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      114668000964 (BinaryTree.node 114531309361 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      114926679656 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 123757199701
      (BinaryTree.node 120470865693 (BinaryTree.node 116705467748 (BinaryTree.node 115358524520
      (BinaryTree.node 115086593925 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 115623044221
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 118968905681 (BinaryTree.node
      117395017172 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 120337136853 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 122743610954 (BinaryTree.node 121445139258
      (BinaryTree.node 121197827175 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 122347212891
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 122934642433 (BinaryTree.node
      122775697046 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 123513865804 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 126917484979 (BinaryTree.node 125931088368
      (BinaryTree.node 125201693088 (BinaryTree.node 125113910016 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 125817629264 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      126399567594 (BinaryTree.node 126169351034 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      126818803774 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 127625764729
      (BinaryTree.node 127161563615 (BinaryTree.node 126977172359 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 127602880630 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      128613728349 (BinaryTree.node 127707874807 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 599 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 599 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 599)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 599)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 599 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 599 _ hchk.1.1.1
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
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 599 s45Zero) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 485 104 490 188, 0),
      (s45Deg2 129 54 530 309, 0), (s45Deg2 369 561 396 591, 141), (s45Deg2 204 328 509 281, 33),
      (s45Deg2 86 197 11 379, 31), (s45Deg2 239 410 186 523, 1), (s45Deg2 380 379 469 474, 241),
      (s45Deg2 270 528 291 365, 406), (s45Deg2 587 568 134 268, 91), (s45Deg2 481 16 482 590, 537),
      (s45Deg2 418 124 251 598, 34), (s45Deg2 187 386 373 369, 124), (s45Deg2 413 49 285 382, 9),
      (s45Deg2 36 259 598 206, 292), (s45Deg2 405 504 262 379, 354), (s45Deg2 5 233 584 537, 111),
      (s45Deg2 21 24 271 331, 496), (s45Deg2 57 61 339 442, 535), (s45Deg2 552 448 516 346, 16),
      (s45Deg2 18 144 568 228, 96), (s45Deg2 367 173 121 184, 266), (s45Deg2 348 155 563 450, 443),
      (s45Deg2 498 413 179 397, 230), (s45Deg2 35 125 529 11, 563), (s45Deg2 19 266 274 244, 528),
      (s45Deg2 270 502 313 415, 138), (s45Deg2 69 386 141 327, 109), (s45Deg2 374 508 544 559,
      483), (s45Deg2 140 296 149 499, 142), (s45Deg2 393 86 227 386, 75), (s45Deg2 411 493 217 486,
      17), (s45Deg2 117 2 518 17, 446), (s45Deg2 493 113 383 369, 56), (s45Deg2 453 203 553 383,
      398), (s45Deg2 171 38 204 159, 227), (s45Deg2 540 547 171 6, 418), (s45Deg2 338 442 525 301,
      147), (s45Deg2 200 323 122 594, 233), (s45Deg2 456 31 215 409, 85), (s45Deg2 139 473 332 73,
      82), (s45Deg2 133 550 561 34, 377), (s45Deg2 341 57 221 280, 70), (s45Deg2 527 213 117 296,
      225), (s45Deg2 384 120 582 342, 191), (s45Deg2 383 578 114 244, 0), (s45Deg2 444 184 370 274,
      0), (s45Deg2 385 505 291 316, 111), (s45Deg2 243 461 492 575, 168), (s45Deg2 308 386 559 9,
      454), (s45Deg2 57 429 49 311, 406), (s45Deg2 579 588 60 97, 432), (s45Deg2 388 186 245 585,
      10), (s45Deg2 422 57 516 334, 582), (s45Deg2 24 352 528 392, 127), (s45Deg2 389 598 125 221,
      82), (s45Deg2 303 532 152 441, 369), (s45Deg2 425 356 352 182, 27), (s45Deg2 443 415 107 6,
      5), (s45Deg2 119 33 99 321, 542), (s45Deg2 319 65 408 290, 322), (s45Deg2 320 142 507 126,
      0), (s45Deg2 547 329 327 306, 0), (s45Deg2 506 316 38 14, 42), (s45Deg2 101 41 391 305, 85),
      (s45Deg2 381 548 152 388, 498), (s45Deg2 237 523 12 342, 157), (s45Deg2 469 418 110 358,
      369), (s45Deg2 41 461 201 122, 558), (s45Deg2 188 142 249 273, 128), (s45Deg2 332 161 312 64,
      169), (s45Deg2 144 100 245 426, 581), (s45Deg2 147 527 20 219, 287), (s45Deg2 175 386 52 36,
      171), (s45Deg2 82 357 98 306, 505), (s45Deg2 374 589 468 53, 226), (s45Deg2 165 269 559 266,
      208), (s45Deg2 447 305 155 469, 264), (s45Deg2 310 80 159 243, 15), (s45Deg2 494 346 159 65,
      175), (s45Deg2 562 242 337 172, 19), (s45Deg2 557 151 596 571, 183), (s45Deg2 61 131 405 344,
      228), (s45Deg2 338 395 325 582, 68), (s45Deg2 357 89 448 384, 285), (s45Deg2 419 157 153 571,
      412), (s45Deg2 361 501 63 571, 269), (s45Deg2 285 567 458 402, 258),
      (s45Deg2 395 129 511 424, 366), (s45Deg2 68 335 318 560, 491), (s45Deg2 424 475 203 289,
      136), (s45Deg2 582 100 592 56, 397), (s45Deg2 69 65 409 203, 180), (s45Deg2 480 193 187 240,
      309), (s45Deg2 210 303 274 46, 73), (s45Deg2 311 413 282 97, 535), (s45Deg2 526 47 321 188,
      251), (s45Deg2 421 31 348 349, 414), (s45Deg2 292 370 35 191, 214), (s45Deg2 77 409 204 77,
      14), (s45Deg2 299 201 247 161, 355), (s45Deg2 501 93 153 63, 530), (s45Deg2 512 533 587 344,
      73), (s45Deg2 71 25 279 159, 15), (s45Deg2 399 233 588 252, 569), (s45Deg2 218 75 360 188,
      484), (s45Deg2 132 31 157 569, 4), (s45Deg2 133 285 359 486, 544), (s45Deg2 551 374 281 66,
      297), (s45Deg2 573 583 172 81, 351), (s45Deg2 385 389 450 160, 396), (s45Deg2 456 404 284 9,
      393), (s45Deg2 425 160 153 395, 188), (s45Deg2 577 365 164 469, 380),
      (s45Deg2 512 349 186 25, 170), (s45Deg2 417 45 416 218, 486), (s45Deg2 317 427 506 236, 184),
      (s45Deg2 65 587 272 535, 175), (s45Deg2 596 221 163 144, 5), (s45Deg2 343 414 210 273, 238),
      (s45Deg2 140 348 572 12, 31), (s45Deg2 149 394 536 532, 450), (s45Deg2 308 182 104 403, 548),
      (s45Deg2 539 352 206 69, 193), (s45Deg2 295 561 179 427, 466), (s45Deg2 463 376 361 292,
      153), (s45Deg2 319 285 0 0, 453), (s45Deg2 463 376 238 307, 161), (s45Deg2 295 561 420 172,
      222), (s45Deg2 539 352 393 530, 260), (s45Deg2 308 182 495 196, 561), (s45Deg2 149 394 63 67,
      303), (s45Deg2 140 348 27 587, 434), (s45Deg2 343 414 389 326, 517),
      (s45Deg2 596 221 436 455, 438), (s45Deg2 65 587 327 64, 34), (s45Deg2 317 427 93 363, 476),
      (s45Deg2 417 45 183 381, 266), (s45Deg2 512 349 413 574, 362), (s45Deg2 577 365 435 130,
      255), (s45Deg2 425 160 446 204, 16), (s45Deg2 456 404 315 590, 515),
      (s45Deg2 385 389 149 439, 455), (s45Deg2 573 583 427 518, 209), (s45Deg2 551 374 318 533,
      432), (s45Deg2 133 285 240 113, 279), (s45Deg2 132 31 442 30, 283), (s45Deg2 218 75 239 411,
      405), (s45Deg2 399 233 11 347, 203), (s45Deg2 71 25 320 440, 197), (s45Deg2 512 533 12 255,
      82), (s45Deg2 501 93 446 536, 223), (s45Deg2 299 201 352 438, 520), (s45Deg2 77 409 395 522,
      208), (s45Deg2 292 370 564 408, 131), (s45Deg2 421 31 251 250, 257), (s45Deg2 526 47 278 411,
      86), (s45Deg2 311 413 317 502, 423), (s45Deg2 210 303 325 553, 503),
      (s45Deg2 480 193 412 359, 33), (s45Deg2 69 65 190 396, 153), (s45Deg2 582 100 7 543, 332),
      (s45Deg2 424 475 396 310, 557), (s45Deg2 68 335 281 39, 282), (s45Deg2 395 129 88 175, 357),
      (s45Deg2 285 567 141 197, 107), (s45Deg2 361 501 536 28, 561), (s45Deg2 419 157 446 28, 355),
      (s45Deg2 357 89 151 215, 473), (s45Deg2 338 395 274 17, 20), (s45Deg2 61 131 194 255, 467),
      (s45Deg2 557 151 3 28, 363), (s45Deg2 562 242 262 427, 197), (s45Deg2 494 346 440 534, 320),
      (s45Deg2 310 80 440 356, 315), (s45Deg2 447 305 444 130, 468), (s45Deg2 165 269 40 333, 493),
      (s45Deg2 374 589 131 546, 513), (s45Deg2 82 357 501 293, 261), (s45Deg2 175 386 547 563,
      496), (s45Deg2 147 527 579 380, 37), (s45Deg2 144 100 354 173, 230),
      (s45Deg2 332 161 287 535, 176), (s45Deg2 188 142 350 326, 206), (s45Deg2 41 461 398 477,
      123), (s45Deg2 469 418 489 241, 581), (s45Deg2 237 523 587 257, 544),
      (s45Deg2 381 548 447 211, 485), (s45Deg2 101 41 208 294, 577), (s45Deg2 506 316 561 585,
      114), (s45Deg2 547 329 272 293, 327), (s45Deg2 320 142 92 473, 438), (s45Deg2 319 65 191 309,
      0), (s45Deg2 119 33 500 278, 0), (s45Deg2 443 415 492 593, 244), (s45Deg2 425 356 247 417,
      342), (s45Deg2 303 532 447 158, 422), (s45Deg2 389 598 474 378, 529), (s45Deg2 24 352 71 207,
      285), (s45Deg2 422 57 83 265, 410), (s45Deg2 388 186 354 14, 92), (s45Deg2 579 588 539 502,
      123), (s45Deg2 57 429 550 288, 247), (s45Deg2 308 386 40 590, 102), (s45Deg2 243 461 107 24,
      47), (s45Deg2 385 505 308 283, 407), (s45Deg2 444 184 229 325, 48), (s45Deg2 383 578 485 355,
      257), (s45Deg2 384 120 17 257, 0), (s45Deg2 527 213 482 303, 0), (s45Deg2 341 57 378 319,
      180), (s45Deg2 133 550 38 565, 372), (s45Deg2 139 473 267 526, 58), (s45Deg2 456 31 384 190,
      195), (s45Deg2 200 323 477 5, 301), (s45Deg2 338 442 74 298, 245), (s45Deg2 540 547 428 593,
      39), (s45Deg2 171 38 395 440, 23), (s45Deg2 453 203 46 216, 278), (s45Deg2 493 113 216 230,
      558), (s45Deg2 117 2 81 582, 596), (s45Deg2 411 493 382 113, 532), (s45Deg2 393 86 372 213,
      515), (s45Deg2 140 296 450 100, 102), (s45Deg2 374 508 55 40, 68), (s45Deg2 69 386 458 272,
      260), (s45Deg2 270 502 286 184, 295), (s45Deg2 19 266 325 355, 435), (s45Deg2 35 125 70 588,
      110), (s45Deg2 498 413 420 202, 586), (s45Deg2 348 155 36 149, 167),
      (s45Deg2 367 173 478 415, 345), (s45Deg2 18 144 31 371, 226), (s45Deg2 552 448 83 253, 83),
      (s45Deg2 57 61 260 157, 473), (s45Deg2 21 24 328 268, 303), (s45Deg2 5 233 15 62, 186),
      (s45Deg2 405 504 337 220, 306), (s45Deg2 36 259 1 393, 129), (s45Deg2 413 49 314 217, 579),
      (s45Deg2 187 386 226 230, 335), (s45Deg2 418 124 348 1, 11), (s45Deg2 481 16 117 9, 123),
      (s45Deg2 587 568 465 331, 12), (s45Deg2 270 528 308 234, 388), (s45Deg2 380 379 130 125, 57),
      (s45Deg2 239 410 413 76, 273), (s45Deg2 86 197 588 220, 233), (s45Deg2 204 328 90 318, 303),
      (s45Deg2 369 561 203 8, 479), (s45Deg2 129 54 69 290, 206), (s45Deg2 485 104 109 411, 114)]
  have hfc_chk : chkChainIn (s45Deg2 485 104 490 188) fullChain s45Zero = true := by decide +kernel
  have hfc_len : fullChain.length = 251 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 252 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      (k : ℤ) • g0 ∧ sieve45BSTMem bstDgs (sieve45DivPack 599 dc) = true := by
    intro k hk; cases k with
    | zero => exact ⟨s45Zero, hM.1, by rw [hM.2.1, Nat.cast_zero, zero_zsmul], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ s45Zero = (0 : J45 (ZMod 599)) + ((0 : ℕ) : ℤ) • g0 := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero]
      rcases hchkChainIn (s45Deg2 485 104 490 188) g0 hvg0 rfl fullChain s45Zero 0 0 hfc_chk hM.1
          h0z j hj with ⟨dc, hvdc, hjdc, hmem_dc⟩
      rw [zero_add, Nat.zero_add] at hjdc; exact ⟨dc, hvdc, hjdc, hmem_dc⟩
  let segs : List (Bool × ℕ × Sieve45YTree) := [(false, 400, [(false, 70), (false, 38), (false, 0),
      (false, 185), (false, 273), (false, 87)]), (true, 406, [(false, 163)]), (false, 407, [(false,
      109), (false, 188), (false, 0), (false, 174), (false, 70)]), (true, 412, [(false, 35),
      (false, 0), (false, 133), (false, 183), (false, 101)]), (false, 417, [(false, 166), (false,
      0)]), (true, 419, [(false, 105), (false, 0), (false, 216), (false, 132), (false, 273),
      (false, 178), (false, 0), (false, 220), (false, 84), (false, 259), (false, 0)]), (false, 430,
      [(false, 3)]), (true, 431, [(false, 153), (false, 0), (false, 162)]), (false, 434, [(false,
      120), (false, 62), (false, 46), (false, 0), (false, 0), (false, 125), (false, 0), (false,
      0)]), (true, 442, [(false, 250), (false, 0), (false, 0), (false, 46), (false, 0)]), (false,
      447, [(false, 48), (false, 0), (false, 0), (false, 62), (false, 0), (false, 0)]), (true, 453,
      [(false, 141), (false, 25), (false, 0), (false, 221), (false, 203)]), (false, 458, [(false,
      256), (false, 132), (false, 0), (false, 0), (false, 9), (false, 0)]), (true, 464, [(false,
      65), (false, 0), (false, 0), (false, 150), (false, 233), (false, 208), (false, 0)]), (false,
      471, [(false, 233), (false, 82), (false, 183), (false, 0), (false, 0), (false, 223), (false,
      18), (false, 247), (false, 161), (false, 88), (false, 0), (false, 0)]), (true, 483, [(false,
      179), (false, 0), (false, 0), (false, 16), (false, 214), (false, 19), (false, 299), (false,
      0)]), (false, 491, [(true, 0xef00930000004b000000000000000000580000009c), (false, 13),
      (false, 0), (false, 0), (false, 27), (false, 134), (false, 0), (false, 168)]), (true, 514,
      [(false, 185), (false, 0)]), (false, 516, [(false, 243), (false, 0), (false, 0)]), (true,
      519, [(false, 150), (false, 0), (false, 0)]), (false, 522, [(false, 22), (false, 0), (false,
      15)]), (true, 525, [(false, 265)]), (false, 526, [(false, 102), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 158), (false, 0), (false, 179), (false, 180), (false, 0),
      (false, 243), (false, 0), (false, 0)]), (true, 539, [(false, 98), (false, 0)]), (false, 541,
      [(false, 211)]), (true, 542, [(false, 9), (false, 0), (false, 0), (false, 65), (false, 16)]),
      (false, 547, [(false, 244), (false, 0), (false, 0)]), (true, 550, [(false, 105), (false, 0),
      (false, 0), (false, 0)]), (false, 554, [(false, 245), (false, 0), (false, 0)]), (true, 557,
      [(false, 2), (false, 98), (false, 178), (false, 0), (false, 133), (false, 206)]), (false,
      563, [(false, 147), (false, 137), (false, 0), (false, 125), (false, 249), (false, 281)]),
      (true, 569, [(false, 260), (false, 0)]), (false, 571, [(false, 9), (false, 0), (false, 0),
      (false, 190), (false, 82), (false, 292), (false, 231), (false, 0), (false, 115), (false, 0),
      (false, 205), (false, 0), (false, 160), (false, 103), (false, 0)]), (true, 586, [(false,
      246), (false, 0), (false, 0), (false, 68), (false, 296), (false, 0), (false, 194), (false,
      69), (false, 2)]), (false, 595, [(false, 212), (false, 120)]), (true, 597, [(false, 5),
      (false, 5)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 599 781 120 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 599) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 400 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 599) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree
        599 781 120 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 599 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 599 781 120 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
    clear * -; intro xs; induction xs with
    | nil => intro pos hc _ hlo' hhi'; simp only [Nat.beq_eq] at hc; omega
    | cons hd tl ih =>
      intro pos hc ha hlo' hhi'
      simp only [Bool.and_eq_true, Nat.beq_eq] at hc ha
      rcases hc with ⟨rfl, hctl⟩
      by_cases hlt : x.val < hd.2.1 + sieve45YTreeLen hd.2.2
      · exact ⟨hd, hlo', hlt, ha.1⟩
      · exact ih (hd.2.1 + sieve45YTreeLen hd.2.2) hctl ha.2 (Nat.le_of_not_lt hlt) hhi'
  rcases hfind_seg segs 400 hcov_segs hall_segs hlo hhi with ⟨⟨w_seg, cx_seg, yt_seg⟩, hcx0, hcx1,
      hyt_ok⟩
  rcases hComb.2.2.2.2.2.2.2.2.2 599 781 120 h2 valid toJ hM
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
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 599 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 599 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
