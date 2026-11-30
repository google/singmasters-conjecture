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
# Mordell–Weil Sieve Stage 1 P2_1747_0 (Pillar 6)

Proves `sieve45_stage1_p2_1747_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_1747_0`). -/
theorem sieve45_stage1_p2_1747_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 1747) [Fact (Nat.Prime 1747)] [Fact ((5 : ZMod 1747) ≠ 0)]
    (h2 : (2 : ZMod 1747) ≠ 0)
    (x y W : ZMod 1747)
    (hy : y ^ 2 = (curvePoly45 (ZMod 1747)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 1747)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 1747 h2 0 + m 1 • sieve45BasisModP 1747 h2 1 +
      m 2 • sieve45BasisModP 1747 h2 2 + m 3 • sieve45BasisModP 1747 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 1747)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 219) :
    Nat.testBit
      0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
      ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat) = true :=
  by
  rcases hArith 1747 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 1747 h2 0
  set P1 := sieve45BasisModP 1747 h2 1
  set P2 := sieve45BasisModP 1747 h2 2
  set P3 := sieve45BasisModP 1747 h2 3
  have hkr_0 : sieve45LinComb 1747 (4271) (0) (0) (1178796) = s45Zero := by decide +kernel
  have hk0 : (4271 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1178796 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1747 h2 valid toJ hM (4271) (0) (0) (1178796)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 1747 (0) (4271) (0) (1277029) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (4271 : ℤ) • P1 + (0 : ℤ) • P2 + (1277029 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1747 h2 valid toJ hM (0) (4271) (0) (1277029)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 1747 (0) (0) (4271) (713257) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (4271 : ℤ) • P2 + (713257 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1747 h2 valid toJ hM (0) (0) (4271) (713257)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 1747 (0) (0) (0) (1537560) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1537560 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 1747 h2 valid toJ hM (0) (0) (0) (1537560)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 1747 (0) (0) (0) (4271) = s45Deg2 437 37 1271 905 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 1747 h2 valid toJ hM (0) (0) (0) (4271)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 437 37 1271 905) := hdg_0.1
  set g0 : J45 (ZMod 1747) := toJ (s45Deg2 437 37 1271 905)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4271 : ℤ) • P3 := hdg_0.2
  have hord0 : (360 : ℤ) • g0 = 0 := by
    have hlin : (360 : ℤ) • g0 = (0 : ℤ) • ((4271 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1178796 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (4271 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1277029 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (4271 : ℤ) • P2 +
        (713257 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1537560 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat
  have ha0_lt : a0 < 360 := by
    have hnn : 0 ≤ ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ) < (360 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 :=
      by
    have hnn : 0 ≤ ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 +
        m 3) (360 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (360 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (4271 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (4271 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((4271 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1178796 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (4271 : ℤ) • P1 + (0 : ℤ) • P2 + (1277029 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (4271 : ℤ) • P2 + (713257 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1537560 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 1747 (sieve45Nsmul 1747 180 (s45Deg2 437 37 1271 905)) &&
      !(sieve45DivEq (sieve45Nsmul 1747 180 (s45Deg2 437 37 1271 905)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (180 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 1747 (sieve45Nsmul 1747 180 (s45Deg2 437 37 1271 905)) hnz_q2_chk.1
    rcases hComb.2.2.1 1747 h2 valid toJ hM 180
        (by decide) (s45Deg2 437 37 1271 905) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1747 180 (s45Deg2 437 37 1271 905)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1747 180 (s45Deg2 437 37 1271 905)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 1747 (sieve45Nsmul 1747 120 (s45Deg2 437 37 1271 905)) &&
      !(sieve45DivEq (sieve45Nsmul 1747 120 (s45Deg2 437 37 1271 905)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (120 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 1747 (sieve45Nsmul 1747 120 (s45Deg2 437 37 1271 905)) hnz_q3_chk.1
    rcases hComb.2.2.1 1747 h2 valid toJ hM 120
        (by decide) (s45Deg2 437 37 1271 905) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1747 120 (s45Deg2 437 37 1271 905)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1747 120 (s45Deg2 437 37 1271 905)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 1747 (sieve45Nsmul 1747 72 (s45Deg2 437 37 1271 905)) &&
      !(sieve45DivEq (sieve45Nsmul 1747 72 (s45Deg2 437 37 1271 905)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (72 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 1747 (sieve45Nsmul 1747 72 (s45Deg2 437 37 1271 905)) hnz_q5_chk.1
    rcases hComb.2.2.1 1747 h2 valid toJ hM 72
        (by decide) (s45Deg2 437 37 1271 905) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 1747 72 (s45Deg2 437 37 1271 905)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 1747 72 (s45Deg2 437 37 1271 905)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 360 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 360 := Nat.le_of_dvd (by omega) hqd
    have hprod : 360 = 2 * 2 * 2 * 3 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((((h0 | h1) | h2) | h3) | h4) | h5)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h5
      omega
  have hker : ∀ d0 : ℕ, d0 < 360 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 360 / Nat.gcd d0 360
    have hg_dvd : Nat.gcd d0 360 ∣ 360 := Nat.gcd_dvd_right d0 360
    have hg_lt : Nat.gcd d0 360 < 360 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 360)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 360 = 360 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 360 := dvd_trans hqd ⟨Nat.gcd d0 360, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 360 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 360 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 360 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 360) * k := by rw [hqt]; ring
        _ = 360 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (360 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 360) o0 := by
          have hpos : 0 < Nat.gcd d0 360 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 360) := by
          have hpos : 0 < Nat.gcd d0 360 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 360 * (t * (d0 / Nat.gcd d0 360)) = Nat.gcd d0 360 * (o0 * k) := by
            calc Nat.gcd d0 360 * (t * (d0 / Nat.gcd d0 360)) = t * (Nat.gcd d0 360 *
                (d0 / Nat.gcd d0 360)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 360)]
              _ = 360 * k := hk
              _ = (o0 * Nat.gcd d0 360) * k := by rw [ho_mul]
              _ = Nat.gcd d0 360 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 360
    have hr0_lt : r0 < 360 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 360
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((360 * ((t * d0) / 360) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((360 * ((t * d0) / 360) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (360 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 360 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 360
      have h1 : q * (t * d0) = 360 * (q * ((t * d0) / 360)) + q * r0 := by
        calc q * (t * d0) = q * (360 * ((t * d0) / 360) + r0) := by conv_lhs => rw [← hdiv]
          _ = 360 * (q * ((t * d0) / 360)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 360), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 180 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 180 = 360 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (180 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((360 : ℤ) • g0) +
            (180 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (180 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 180)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (180 : ℤ) = (360 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (360 : ℤ) + (180 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (180 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (180 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (180 : ℤ)) + (180 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (360 : ℤ) + (180 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 120 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 120 = 360 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (120 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((360 : ℤ) • g0) +
            (120 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (120 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 120)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (120 : ℤ) = (360 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (360 : ℤ) + (120 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (120 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (120 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (120 : ℤ)) + (120 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (360 : ℤ) + (120 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 72 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 72 = 360 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (72 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((360 : ℤ) • g0) +
            (72 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (72 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 72)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (72 : ℤ) = (360 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (360 : ℤ) + (72 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (72 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (72 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (72 : ℤ)) + (72 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (360 : ℤ) + (72 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 360 → v0 < 360 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (360 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (360 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (360 : ℤ) < (360 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 360 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (360 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (360 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (360 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (360 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 1747 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 1747 a2 b2 w
            match Nat.beq r.1 1747 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 1747 a2 b2 w).1 1747 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 1747 a2 b2 w).1 ≠ 1747 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1747 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 1747)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 1747 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 437 37 1271 905, 0),
      (s45Deg2 1044 370 1247 272, 0), (s45Deg2 441 1664 145 935, 216), (s45Deg2 993 904 596 620,
      1203), (s45Deg2 90 1502 1404 1086, 435), (s45Deg2 1420 1262 1323 310, 479),
      (s45Deg2 1126 1537 1480 815, 842), (s45Deg2 227 352 291 602, 768),
      (s45Deg2 1462 1198 1484 744, 726), (s45Deg2 1558 517 314 335, 26),
      (s45Deg2 516 662 1034 1410, 632), (s45Deg2 1437 649 1245 659, 1380),
      (s45Deg2 1188 202 891 883, 1537), (s45Deg2 1308 1467 611 509, 844),
      (s45Deg2 403 1584 861 445, 1308), (s45Deg2 1555 276 1434 1176, 30), (s45Deg2 53 930 508 850,
      554), (s45Deg2 35 1091 1479 1648, 999)]
  have hbaby_chk : chkChain (s45Deg2 437 37 1271 905) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 19 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 437 37 1271 905) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 1747 (s45Deg2 1029 1487 1709 843) && sieve45DivEq (stepAdd
      (getBaby 18) (s45Deg2 437 37 1271 905) 107) (s45Deg2 1029 1487 1709 843)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 1029 1487 1709 843) ∧ toJ (s45Deg2 1029 1487 1709 843) =
      (19 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 18) (s45Deg2 437 37 1271 905) 107 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 1747 _ hstepB_chk.1
    rcases hgetBaby 18 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 18) (s45Deg2 437 37 1271 905) 107 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 1029 1487 1709 843, 0),
      (s45Deg2 792 542 166 1273, 0), (s45Deg2 39 606 1498 1150, 1563), (s45Deg2 797 1417 1021 601,
      341), (s45Deg2 1730 355 1234 1456, 839), (s45Deg2 1524 214 661 1572, 483),
      (s45Deg2 306 8 1454 1544, 921), (s45Deg2 1687 541 910 70, 1588), (s45Deg2 822 1305 1572 96,
      460), (s45Deg2 1012 531 1287 923, 420), (s45Deg2 559 1580 328 875, 640),
      (s45Deg2 1603 516 537 137, 791), (s45Deg2 186 300 1545 969, 946), (s45Deg2 1566 276 1340 698,
      380), (s45Deg2 1267 424 442 537, 456), (s45Deg2 1673 1171 1297 911, 295),
      (s45Deg2 686 1209 997 388, 1455), (s45Deg2 35 1091 268 99, 223)]
  have hgiant_chk : chkChain (s45Deg2 1029 1487 1709 843) giantTail s45Zero = true := by
    decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 19 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((19 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((19 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 1029 1487 1709 843) ((19 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 4490881760136 (BinaryTree.node 2188024540877 (BinaryTree.node 988490013730
      (BinaryTree.node 605668516745 (BinaryTree.node 363238545926 (BinaryTree.node 0
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 528677009011 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 647914640526 (BinaryTree.node 611178408298
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 963962685772 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1773684882570 (BinaryTree.node 1383574657454
      (BinaryTree.node 997987897207 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      1442850672135 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1964313427474
      (BinaryTree.node 1889918859723 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      2051862578272 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 3282824730904
      (BinaryTree.node 2864561453234 (BinaryTree.node 2616282098563 (BinaryTree.node 2212217901999
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2766438661082 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 3210671355046 (BinaryTree.node 2873349713723
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 3246614990658 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 3969344065804 (BinaryTree.node 3839075973938
      (BinaryTree.node 3307576657915 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      3962516429320 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4315825250999
      (BinaryTree.node 4180160609626 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      4482706669207 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 6703819440209
      (BinaryTree.node 5481026295848 (BinaryTree.node 4978865886050 (BinaryTree.node 4698875151737
      (BinaryTree.node 4621225938759 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      4829215269840 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 5139938087892
      (BinaryTree.node 5074840847014 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      5357583639202 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 6073483390746
      (BinaryTree.node 5894511707740 (BinaryTree.node 5594366552838 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 6069446966747 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 6446751723247 (BinaryTree.node 6109426775120 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 6553658317128 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 8331611459694 (BinaryTree.node 7268240384730 (BinaryTree.node 7132077688283
      (BinaryTree.node 7107884498719 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      7220476949571 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 7546413409638
      (BinaryTree.node 7355784990262 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      8322113639155 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 8914597546704
      (BinaryTree.node 8714429148485 (BinaryTree.node 8708921287548 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 8791423702837 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 8956859639460 (BinaryTree.node 8944087285828 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (4490881760136, 359,
      1068) (BinaryTree.node (2188024540877, 21, 1653) (BinaryTree.node (988490013730, 169,
      386) (BinaryTree.node (605668516745, 125, 371) (BinaryTree.node (363238545926, 253,
      667) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (528677009011, 342,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (647914640526, 176,
      422) (BinaryTree.node (611178408298, 119,
      21) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (963962685772, 26,
      186) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1773684882570, 130,
      908) (BinaryTree.node (1383574657454, 55, 585) (BinaryTree.node (997987897207, 93,
      487) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1442850672135, 111,
      1151) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1964313427474, 167,
      778) (BinaryTree.node (1889918859723, 238,
      1208) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2051862578272, 156,
      214) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (3282824730904, 237,
      988) (BinaryTree.node (2864561453234, 285, 0) (BinaryTree.node (2616282098563, 319,
      809) (BinaryTree.node (2212217901999, 23,
      660) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2766438661082, 312,
      262) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3210671355046, 8,
      0) (BinaryTree.node (2873349713723, 207,
      735) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3246614990658, 62,
      262) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (3969344065804, 260,
      1644) (BinaryTree.node (3839075973938, 173, 1426) (BinaryTree.node (3307576657915, 4,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (3962516429320, 259,
      1023) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (4315825250999, 287,
      84) (BinaryTree.node (4180160609626, 52,
      221) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4482706669207, 299,
      317) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (6703819440209, 41,
      220) (BinaryTree.node (5481026295848, 187, 62) (BinaryTree.node (4978865886050, 36,
      1042) (BinaryTree.node (4698875151737, 30, 1722) (BinaryTree.node (4621225938759, 330,
      1500) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (4829215269840, 1,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (5139938087892, 308,
      1194) (BinaryTree.node (5074840847014, 335,
      634) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (5357583639202, 101,
      1028) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6073483390746, 298,
      1098) (BinaryTree.node (5894511707740, 195, 618) (BinaryTree.node (5594366552838, 94,
      467) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6069446966747, 112,
      737) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6446751723247, 153,
      1143) (BinaryTree.node (6109426775120, 352,
      717) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6553658317128, 48,
      913) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (8331611459694, 191,
      843) (BinaryTree.node (7268240384730, 204, 380) (BinaryTree.node (7132077688283, 339,
      1578) (BinaryTree.node (7107884498719, 337,
      1060) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (7220476949571, 159,
      492) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (7546413409638, 230,
      283) (BinaryTree.node (7355784990262, 193,
      1168) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (8322113639155, 267,
      1368) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (8914597546704, 211,
      1310) (BinaryTree.node (8714429148485, 235, 1097) (BinaryTree.node (8708921287548, 241,
      1436) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (8791423702837, 18,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8956859639460, 107,
      1583) (BinaryTree.node (8944087285828, 208,
      1351) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 19)) (getBaby (c0 % 19)) w0
          Nat.beq pk pk' && Nat.blt c0 360 && Nat.testBit
            0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77 c0 &&
            sieve45DivCanonical 1747 dc && Nat.beq (sieve45DivPack 1747 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        360 ∧ Nat.testBit
        0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
        c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 1747 dc = pk := by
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
          have hc0_lt : c0 < 360 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 19 < 19 := by omega
          have hb_lt : c0 % 19 < 19 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 19) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 19) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 1747 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((19 * (c0 / 19) : ℕ) : ℤ) + ((c0 % 19 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 19
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 4653718292056 (BinaryTree.node 2469444579475 (BinaryTree.node 1398798194948
      (BinaryTree.node 611178408298 (BinaryTree.node 444655542083 (BinaryTree.node 209743786578
      (BinaryTree.node 113329933868 (BinaryTree.node 1027 (BinaryTree.node 0 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 148301686426 (BinaryTree.node
      145149164959 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      363238545926 (BinaryTree.node 360522928810 (BinaryTree.node 231101583663 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 405504894434 (BinaryTree.node
      376011507624 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      542351602241 (BinaryTree.node 509784488035 (BinaryTree.node 451407423274 (BinaryTree.node
      448049050610 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      528677009011 (BinaryTree.node 516661624223 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 601723613154 (BinaryTree.node 570263998506
      (BinaryTree.node 547441350322 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 605668516745 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      1014281771057 (BinaryTree.node 946900174146 (BinaryTree.node 719569800285 (BinaryTree.node
      647914640526 (BinaryTree.node 618681187728 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 936393360691 (BinaryTree.node 732107665949 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 988490013730 (BinaryTree.node
      977992848685 (BinaryTree.node 963962685772 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 997987897207 (BinaryTree.node 989864325628 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1206555747232 (BinaryTree.node
      1090965473885 (BinaryTree.node 1083966259084 (BinaryTree.node 1083264828698 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1162285908096 (BinaryTree.node
      1103214056942 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      1359047907303 (BinaryTree.node 1351450768022 (BinaryTree.node 1246584233014 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1383574657454 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 1946503829910 (BinaryTree.node 1694259545314
      (BinaryTree.node 1480334812099 (BinaryTree.node 1442850672135 (BinaryTree.node 1430127164213
      (BinaryTree.node 1423963620601 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1454826311334 (BinaryTree.node 1454075399323 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 1589545301207 (BinaryTree.node
      1553140533935 (BinaryTree.node 1480495468340 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 1688053903794 (BinaryTree.node 1656919580181
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 1793262901674
      (BinaryTree.node 1773684882570 (BinaryTree.node 1761460415754 (BinaryTree.node 1751440764525
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1787489356029
      (BinaryTree.node 1787135294798 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 1832310541357 (BinaryTree.node 1814879558095 (BinaryTree.node 1799017018108
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1889918859723
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 2169503457485 (BinaryTree.node
      2080782860167 (BinaryTree.node 2051862578272 (BinaryTree.node 2030168388787 (BinaryTree.node
      1964313427474 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      2071809590316 (BinaryTree.node 2066298013345 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2106872394606 (BinaryTree.node 2099620920795
      (BinaryTree.node 2085455926906 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2161233622932 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      2375168187843 (BinaryTree.node 2212217901999 (BinaryTree.node 2188024540877 (BinaryTree.node
      2180669819164 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      2267061400855 (BinaryTree.node 2255656285887 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2410676244850 (BinaryTree.node 2407171890330
      (BinaryTree.node 2375311176145 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2435102109897 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      3490710152738 (BinaryTree.node 3034931204386 (BinaryTree.node 2784530793448 (BinaryTree.node
      2616282098563 (BinaryTree.node 2532130734607 (BinaryTree.node 2518227102478 (BinaryTree.node
      2504758827491 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      2606965801349 (BinaryTree.node 2571619676697 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 2715786992673 (BinaryTree.node 2709580532373
      (BinaryTree.node 2659291752294 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 2774259055047 (BinaryTree.node 2766438661082 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 2874491572726 (BinaryTree.node
      2864561453234 (BinaryTree.node 2818412696861 (BinaryTree.node 2803798618742 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 2873349713723 (BinaryTree.node
      2865728750265 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      3012630156457 (BinaryTree.node 3012575354016 (BinaryTree.node 2962716760245 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3024526794219 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 3250654182473 (BinaryTree.node 3224586719219
      (BinaryTree.node 3183884315603 (BinaryTree.node 3091626914971 (BinaryTree.node 3045450716387
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3210671355046
      (BinaryTree.node 3207569323018 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 3245222015400 (BinaryTree.node 3241007978936 (BinaryTree.node 3240784123641
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3246614990658
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 3341445255868 (BinaryTree.node
      3307576657915 (BinaryTree.node 3282824730904 (BinaryTree.node 3274843193786 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3339975008665 (BinaryTree.node
      3322414602044 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      3460334856538 (BinaryTree.node 3425589027190 (BinaryTree.node 3384546637783 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3483548582735 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 4245262072688 (BinaryTree.node 3847596106052
      (BinaryTree.node 3688609298239 (BinaryTree.node 3525411792084 (BinaryTree.node 3517499495912
      (BinaryTree.node 3516805013516 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 3674146556920 (BinaryTree.node 3603096643744 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 3818462507154 (BinaryTree.node
      3768232843899 (BinaryTree.node 3725731314462 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 3841146777980 (BinaryTree.node 3839075973938
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 4000681791603
      (BinaryTree.node 3962516429320 (BinaryTree.node 3942853198144 (BinaryTree.node 3931591042170
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 3971437961646
      (BinaryTree.node 3969344065804 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 4180160609626 (BinaryTree.node 4148999022562 (BinaryTree.node 4148806946608
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4214602465558
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 4482706669207 (BinaryTree.node
      4341234061752 (BinaryTree.node 4270167713566 (BinaryTree.node 4268662069975 (BinaryTree.node
      4257048755734 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4334365372953 (BinaryTree.node 4315825250999 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4403967760067 (BinaryTree.node 4394860316571
      (BinaryTree.node 4349988385840 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4458813231898 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      4609342726468 (BinaryTree.node 4533635861895 (BinaryTree.node 4499979280698 (BinaryTree.node
      4490881760136 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4604635134716 (BinaryTree.node 4553068324742 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 4614405710735 (BinaryTree.node 4613203680459
      (BinaryTree.node 4612258079283 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 4621225938759 (BinaryTree.nil) (BinaryTree.nil)))))))) (BinaryTree.node
      6815343090875 (BinaryTree.node 5803296908100 (BinaryTree.node 5074840847014 (BinaryTree.node
      4837392843133 (BinaryTree.node 4710754881520 (BinaryTree.node 4705691299925 (BinaryTree.node
      4698875151737 (BinaryTree.node 4666384129406 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 4707840897145 (BinaryTree.node 4706894252741
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 4786464287455
      (BinaryTree.node 4767032467696 (BinaryTree.node 4715465789542 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4829215269840 (BinaryTree.node
      4820122816762 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node
      4985737341769 (BinaryTree.node 4925238440591 (BinaryTree.node 4916131494375 (BinaryTree.node
      4861287762746 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      4978865886050 (BinaryTree.node 4970113886514 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 5051435234277 (BinaryTree.node 5049931596994
      (BinaryTree.node 5004273025147 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5063053812544 (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node
      5472504009706 (BinaryTree.node 5348663126914 (BinaryTree.node 5171098524608 (BinaryTree.node
      5139938087892 (BinaryTree.node 5105496100694 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 5319418256395 (BinaryTree.node 5171291001788
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 5377248596000
      (BinaryTree.node 5357583639202 (BinaryTree.node 5350756587420 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5388510266446 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 5631487707549 (BinaryTree.node 5501639366636
      (BinaryTree.node 5481026295848 (BinaryTree.node 5478952471668 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5594366552838 (BinaryTree.node
      5551869631625 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      5794690355908 (BinaryTree.node 5717003533396 (BinaryTree.node 5645951907532 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 5802599674392 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 6285168188936 (BinaryTree.node 6069446966747
      (BinaryTree.node 5978655712678 (BinaryTree.node 5859763292158 (BinaryTree.node 5836549857447
      (BinaryTree.node 5829391401222 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 5935556152397 (BinaryTree.node 5894511707740 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 6012523402471 (BinaryTree.node
      5997683611084 (BinaryTree.node 5980127602151 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 6045255531392 (BinaryTree.node 6037275061440
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 6109426775120
      (BinaryTree.node 6079089460090 (BinaryTree.node 6074879951714 (BinaryTree.node 6073483390746
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6095513921231
      (BinaryTree.node 6079317302127 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 6228475661153 (BinaryTree.node 6136214701663 (BinaryTree.node 6112532529398
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 6274647150891
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 6535571934808 (BinaryTree.node
      6446751723247 (BinaryTree.node 6307524270416 (BinaryTree.node 6307469200533 (BinaryTree.node
      6295572376131 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      6445610679518 (BinaryTree.node 6357380914693 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 6501687030385 (BinaryTree.node 6455536930580
      (BinaryTree.node 6454372492735 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6516298990450 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      6703819440209 (BinaryTree.node 6604315035465 (BinaryTree.node 6553658317128 (BinaryTree.node
      6545840216977 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      6660805168266 (BinaryTree.node 6610518043759 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 6787968060549 (BinaryTree.node 6748483217755
      (BinaryTree.node 6713132605931 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 6801874334428 (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node
      7896139362253 (BinaryTree.node 7373598441746 (BinaryTree.node 7150595786115 (BinaryTree.node
      6944929055507 (BinaryTree.node 6909422967102 (BinaryTree.node 6884998376095 (BinaryTree.node
      6850652331119 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      6944791258981 (BinaryTree.node 6912926025246 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 7107884498719 (BinaryTree.node 7064444394413
      (BinaryTree.node 7053038794115 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 7139427545932 (BinaryTree.node 7132077688283 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 7248291535126 (BinaryTree.node
      7220476949571 (BinaryTree.node 7213225276614 (BinaryTree.node 7158867840342 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7239318992057 (BinaryTree.node
      7234646807238 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      7289933555189 (BinaryTree.node 7268240384730 (BinaryTree.node 7253803814663 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7355784990262 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 7625839036814 (BinaryTree.node 7532609409683
      (BinaryTree.node 7505222154217 (BinaryTree.node 7487786986663 (BinaryTree.node 7430181965279
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7526834153272
      (BinaryTree.node 7521082195776 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 7558641638930 (BinaryTree.node 7546413409638 (BinaryTree.node 7532963414540
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7568661478795
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 7839763237273 (BinaryTree.node
      7730553650287 (BinaryTree.node 7663181731911 (BinaryTree.node 7632048967906 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7839606484578 (BinaryTree.node
      7766957609719 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node
      7877248646385 (BinaryTree.node 7866022795369 (BinaryTree.node 7865272118952 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7889972789505 (BinaryTree.nil)
      (BinaryTree.nil)))))) (BinaryTree.node 8701420390734 (BinaryTree.node 8305818160903
      (BinaryTree.node 8113545107096 (BinaryTree.node 7961050007797 (BinaryTree.node 7936524869300
      (BinaryTree.node 7921301565010 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8073513292790 (BinaryTree.node 7968651873336 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 8229132307463 (BinaryTree.node
      8216885466286 (BinaryTree.node 8157814049050 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 8236832099690 (BinaryTree.node 8236135709954
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 8373201073396
      (BinaryTree.node 8331611459694 (BinaryTree.node 8330232859474 (BinaryTree.node 8322113639155
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8356136020384
      (BinaryTree.node 8342106012551 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
      (BinaryTree.node 8600528480265 (BinaryTree.node 8587991039985 (BinaryTree.node 8383704289897
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8672183455110
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 8872051691960 (BinaryTree.node
      8777746191409 (BinaryTree.node 8718376740168 (BinaryTree.node 8714429148485 (BinaryTree.node
      8708921287548 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      8772660541484 (BinaryTree.node 8749837343064 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 8810315053281 (BinaryTree.node 8803439836915
      (BinaryTree.node 8791423702837 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 8868689540806 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node
      9088996136507 (BinaryTree.node 8944087285828 (BinaryTree.node 8914597546704 (BinaryTree.node
      8875445851449 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node
      8959576598364 (BinaryTree.node 8956859639460 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil))) (BinaryTree.node 9174951176737 (BinaryTree.node 9171798247610
      (BinaryTree.node 9110354257386 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 9206772437314 (BinaryTree.nil) (BinaryTree.nil))))))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 1747 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 1747 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 1747)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 1747)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 1747 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 1747 _ hchk.1.1.1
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
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 1747 s45Zero) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 437 37 1271 905, 0),
      (s45Deg2 1044 370 1247 272, 0), (s45Deg2 441 1664 145 935, 216), (s45Deg2 993 904 596 620,
      1203), (s45Deg2 90 1502 1404 1086, 435), (s45Deg2 1420 1262 1323 310, 479),
      (s45Deg2 1126 1537 1480 815, 842), (s45Deg2 227 352 291 602, 768),
      (s45Deg2 1462 1198 1484 744, 726), (s45Deg2 1558 517 314 335, 26),
      (s45Deg2 516 662 1034 1410, 632), (s45Deg2 1437 649 1245 659, 1380),
      (s45Deg2 1188 202 891 883, 1537), (s45Deg2 1308 1467 611 509, 844),
      (s45Deg2 403 1584 861 445, 1308), (s45Deg2 1555 276 1434 1176, 30), (s45Deg2 53 930 508 850,
      554), (s45Deg2 35 1091 1479 1648, 999), (s45Deg2 1029 1487 1709 843, 107),
      (s45Deg2 1385 179 1140 343, 640), (s45Deg2 493 1525 641 410, 1687),
      (s45Deg2 1642 476 951 957, 933), (s45Deg2 669 1574 1580 414, 1565),
      (s45Deg2 212 1286 1057 1664, 509), (s45Deg2 1605 1722 359 796, 1471),
      (s45Deg2 1714 516 1384 180, 1025), (s45Deg2 1735 1740 1632 1480, 385),
      (s45Deg2 1470 221 1157 555, 432), (s45Deg2 1499 440 1144 1094, 584),
      (s45Deg2 683 1199 492 881, 661), (s45Deg2 1527 375 217 623, 212), (s45Deg2 46 534 430 335,
      1450), (s45Deg2 69 874 388 268, 297), (s45Deg2 1246 290 819 451, 180),
      (s45Deg2 822 1410 938 387, 1464), (s45Deg2 605 872 1388 933, 806),
      (s45Deg2 686 1209 750 1359, 387), (s45Deg2 792 542 166 1273, 688), (s45Deg2 743 522 353 614,
      852), (s45Deg2 298 395 77 1613, 1450), (s45Deg2 1205 1327 546 1257, 1530),
      (s45Deg2 1002 1423 277 716, 1529), (s45Deg2 36 875 1726 217, 1066),
      (s45Deg2 64 1332 545 1093, 542), (s45Deg2 143 1306 1149 1342, 380),
      (s45Deg2 1483 1685 1357 634, 1031), (s45Deg2 1155 1443 1329 380, 1398),
      (s45Deg2 759 22 262 1229, 1455), (s45Deg2 388 809 1044 528, 699), (s45Deg2 928 672 1025 1027,
      1731), (s45Deg2 1297 661 1527 1295, 28), (s45Deg2 889 514 1740 783, 819),
      (s45Deg2 1420 1151 1060 863, 308), (s45Deg2 346 587 1535 1449, 274),
      (s45Deg2 1468 751 858 259, 770), (s45Deg2 1673 1171 450 836, 1024),
      (s45Deg2 39 606 1498 1150, 57), (s45Deg2 478 185 1482 969, 544), (s45Deg2 1341 479 1422 1239,
      454), (s45Deg2 771 431 1643 488, 506), (s45Deg2 1249 747 456 907, 598),
      (s45Deg2 62 424 1586 608, 1683), (s45Deg2 315 1709 705 1431, 969), (s45Deg2 757 357 15 1099,
      1029), (s45Deg2 149 1114 1634 853, 125), (s45Deg2 1391 779 23 565, 66),
      (s45Deg2 1452 750 159 1541, 745), (s45Deg2 1360 1400 894 1008, 850), (s45Deg2 557 98 815 445,
      268), (s45Deg2 1022 1624 281 1168, 41), (s45Deg2 591 1244 1034 177, 973),
      (s45Deg2 446 1643 814 253, 1358), (s45Deg2 1590 393 978 938, 18), (s45Deg2 43 203 1497 525,
      1183), (s45Deg2 1267 424 1305 1210, 416), (s45Deg2 797 1417 1021 601, 1048),
      (s45Deg2 625 1377 1078 1407, 841), (s45Deg2 1428 255 492 1646, 472),
      (s45Deg2 662 1026 512 1291, 42), (s45Deg2 1398 670 1561 406, 125), (s45Deg2 11 329 1116 277,
      1139), (s45Deg2 1209 1715 543 482, 413), (s45Deg2 436 1271 82 1641, 507),
      (s45Deg2 607 1295 325 1140, 1206), (s45Deg2 898 1634 729 626, 1038),
      (s45Deg2 1023 1070 1356 604, 444), (s45Deg2 682 18 591 1663, 1660), (s45Deg2 710 868 1421 27,
      973), (s45Deg2 1624 1565 1303 1726, 1439), (s45Deg2 1420 1099 55 84, 664),
      (s45Deg2 1323 295 374 865, 299), (s45Deg2 1634 678 1194 1227, 414), (s45Deg2 0 1327 303 187,
      580), (s45Deg2 1566 276 407 1049, 482), (s45Deg2 1730 355 1234 1456, 806),
      (s45Deg2 727 920 1088 721, 710), (s45Deg2 639 561 740 183, 1530), (s45Deg2 1132 81 611 1562,
      309), (s45Deg2 853 1164 536 1121, 750), (s45Deg2 422 1074 949 1003, 168),
      (s45Deg2 1567 906 1439 1004, 861), (s45Deg2 579 1436 1347 469, 98), (s45Deg2 1633 5 1318 498,
      523), (s45Deg2 1685 689 215 947, 1444), (s45Deg2 801 327 1158 1708, 1148),
      (s45Deg2 605 1475 1111 1417, 476), (s45Deg2 1632 367 1528 1679, 1102),
      (s45Deg2 584 594 64 865, 1470), (s45Deg2 693 44 575 336, 576), (s45Deg2 1021 818 605 262,
      270), (s45Deg2 424 692 1063 270, 1455), (s45Deg2 346 1216 585 1138, 963),
      (s45Deg2 186 300 202 778, 88), (s45Deg2 1524 214 661 1572, 890), (s45Deg2 1578 673 1697 825,
      20), (s45Deg2 777 1537 121 365, 607), (s45Deg2 518 252 1069 204, 1560),
      (s45Deg2 572 30 341 1056, 413), (s45Deg2 411 800 1095 114, 1362),
      (s45Deg2 1275 1428 572 1645, 654), (s45Deg2 141 985 388 27, 719), (s45Deg2 708 1123 949 1393,
      1639), (s45Deg2 1491 827 526 1132, 1087), (s45Deg2 563 154 251 1140, 1062),
      (s45Deg2 110 219 1037 113, 1675), (s45Deg2 1375 234 1148 1704, 27),
      (s45Deg2 1719 937 1339 675, 1104), (s45Deg2 1457 1450 522 203, 1054),
      (s45Deg2 442 703 1706 1182, 1439), (s45Deg2 886 398 1148 332, 1155),
      (s45Deg2 67 1243 824 537, 825), (s45Deg2 1603 516 1210 1610, 604), (s45Deg2 306 8 1454 1544,
      1302), (s45Deg2 1731 1081 90 423, 1053), (s45Deg2 1460 649 445 567, 1017),
      (s45Deg2 457 1437 1017 659, 1666), (s45Deg2 45 438 1493 272, 1501), (s45Deg2 40 901 1163 997,
      653), (s45Deg2 277 179 352 1514, 1637), (s45Deg2 1405 447 161 689, 755),
      (s45Deg2 385 1446 1168 277, 1413), (s45Deg2 1309 115 708 947, 535), (s45Deg2 152 943 333 425,
      295), (s45Deg2 1261 31 768 865, 248), (s45Deg2 845 481 1329 317, 998),
      (s45Deg2 1429 1261 657 737, 1710), (s45Deg2 585 1529 900 1419, 752),
      (s45Deg2 86 1339 1688 1631, 697), (s45Deg2 1662 1585 91 76, 1141),
      (s45Deg2 1385 1595 458 1041, 916), (s45Deg2 559 1580 1419 872, 7), (s45Deg2 1687 541 910 70,
      1121), (s45Deg2 967 1298 173 1209, 1143), (s45Deg2 1678 751 671 1680, 1546),
      (s45Deg2 1358 220 257 395, 778), (s45Deg2 544 1735 1449 384, 137),
      (s45Deg2 1419 867 1346 1557, 821), (s45Deg2 144 3 1488 1284, 463),
      (s45Deg2 1352 277 372 1354, 1121), (s45Deg2 495 1450 1129 608, 1508),
      (s45Deg2 1395 1131 508 226, 1421), (s45Deg2 285 133 1726 408, 1100),
      (s45Deg2 1008 290 190 1493, 977), (s45Deg2 220 1668 1323 1225, 1419),
      (s45Deg2 1094 1097 829 642, 1684), (s45Deg2 935 1298 519 472, 1446),
      (s45Deg2 758 434 716 368, 1528), (s45Deg2 701 1417 1304 1357, 589),
      (s45Deg2 1724 1308 685 185, 1100), (s45Deg2 1012 531 460 824, 443),
      (s45Deg2 822 1305 1572 96, 1554), (s45Deg2 1553 1531 1546 1208, 1096),
      (s45Deg2 1589 1536 43 720, 67), (s45Deg2 1138 713 1387 1178, 493),
      (s45Deg2 1417 1669 1520 1356, 1005), (s45Deg2 432 342 903 121, 365), (s45Deg2 14 756 1066 95,
      622), (s45Deg2 713 988 1491 112, 1654), (s45Deg2 593 1622 727 798, 903), (s45Deg1 1026 0, 0),
      (s45Deg2 593 1622 1020 949, 0), (s45Deg2 713 988 256 1635, 1409), (s45Deg2 14 756 681 1652,
      896), (s45Deg2 432 342 844 1626, 1563), (s45Deg2 1417 1669 227 391, 160),
      (s45Deg2 1138 713 360 569, 979), (s45Deg2 1589 1536 1704 1027, 352),
      (s45Deg2 1553 1531 201 539, 1146), (s45Deg2 822 1305 175 1651, 573),
      (s45Deg2 1012 531 1287 923, 1255), (s45Deg2 1724 1308 1062 1562, 843),
      (s45Deg2 701 1417 443 390, 115), (s45Deg2 758 434 1031 1379, 1630),
      (s45Deg2 935 1298 1228 1275, 1575), (s45Deg2 1094 1097 918 1105, 1412),
      (s45Deg2 220 1668 424 522, 908), (s45Deg2 1008 290 1557 254, 308), (s45Deg2 285 133 21 1339,
      570), (s45Deg2 1395 1131 1239 1521, 758), (s45Deg2 495 1450 618 1139, 802),
      (s45Deg2 1352 277 1375 393, 1683), (s45Deg2 144 3 259 463, 860), (s45Deg2 1419 867 401 190,
      1392), (s45Deg2 544 1735 298 1363, 477), (s45Deg2 1358 220 1490 1352, 645),
      (s45Deg2 1678 751 1076 67, 739), (s45Deg2 967 1298 1574 538, 124),
      (s45Deg2 1687 541 837 1677, 91), (s45Deg2 559 1580 328 875, 1424),
      (s45Deg2 1385 1595 1289 706, 209), (s45Deg2 1662 1585 1656 1671, 1184),
      (s45Deg2 86 1339 59 116, 922), (s45Deg2 585 1529 847 328, 785), (s45Deg2 1429 1261 1090 1010,
      1520), (s45Deg2 845 481 418 1430, 323), (s45Deg2 1261 31 979 882, 1503),
      (s45Deg2 152 943 1414 1322, 531), (s45Deg2 1309 115 1039 800, 1660),
      (s45Deg2 385 1446 579 1470, 976), (s45Deg2 1405 447 1586 1058, 1107),
      (s45Deg2 277 179 1395 233, 417), (s45Deg2 40 901 584 750, 936), (s45Deg2 45 438 254 1475,
      926), (s45Deg2 457 1437 730 1088, 1306), (s45Deg2 1460 649 1302 1180, 454),
      (s45Deg2 1731 1081 1657 1324, 1336), (s45Deg2 306 8 293 203, 1181),
      (s45Deg2 1603 516 537 137, 339), (s45Deg2 67 1243 923 1210, 768), (s45Deg2 886 398 599 1415,
      1595), (s45Deg2 442 703 41 565, 1702), (s45Deg2 1457 1450 1225 1544, 1450),
      (s45Deg2 1719 937 408 1072, 1294), (s45Deg2 1375 234 599 43, 370), (s45Deg2 110 219 710 1634,
      991), (s45Deg2 563 154 1496 607, 138), (s45Deg2 1491 827 1221 615, 386),
      (s45Deg2 708 1123 798 354, 1702), (s45Deg2 141 985 1359 1720, 1465),
      (s45Deg2 1275 1428 1175 102, 986), (s45Deg2 411 800 652 1633, 1026),
      (s45Deg2 572 30 1406 691, 1167), (s45Deg2 518 252 678 1543, 314),
      (s45Deg2 777 1537 1626 1382, 1627), (s45Deg2 1578 673 50 922, 300),
      (s45Deg2 1524 214 1086 175, 1451), (s45Deg2 186 300 1545 969, 860),
      (s45Deg2 346 1216 1162 609, 1719), (s45Deg2 424 692 684 1477, 748),
      (s45Deg2 1021 818 1142 1485, 899), (s45Deg2 693 44 1172 1411, 1354),
      (s45Deg2 584 594 1683 882, 1702), (s45Deg2 1632 367 219 68, 1578), (s45Deg2 605 1475 636 330,
      804), (s45Deg2 801 327 589 39, 944), (s45Deg2 1685 689 1532 800, 1138),
      (s45Deg2 1633 5 429 1249, 1566), (s45Deg2 579 1436 400 1278, 661), (s45Deg2 1567 906 308 743,
      1349), (s45Deg2 422 1074 798 744, 196), (s45Deg2 853 1164 1211 626, 969),
      (s45Deg2 1132 81 1136 185, 987), (s45Deg2 639 561 1007 1564, 51), (s45Deg2 727 920 659 1026,
      1442), (s45Deg2 1730 355 513 291, 690), (s45Deg2 1566 276 1340 698, 1074),
      (s45Deg2 0 1327 1444 1560, 1368), (s45Deg2 1634 678 553 520, 251),
      (s45Deg2 1323 295 1373 882, 1302), (s45Deg2 1420 1099 1692 1663, 505),
      (s45Deg2 1624 1565 444 21, 1654), (s45Deg2 710 868 326 1720, 872), (s45Deg2 682 18 1156 84,
      323), (s45Deg2 1023 1070 391 1143, 1530), (s45Deg2 898 1634 1018 1121, 1552),
      (s45Deg2 607 1295 1422 607, 280), (s45Deg2 436 1271 1665 106, 1453),
      (s45Deg2 1209 1715 1204 1265, 874), (s45Deg2 11 329 631 1470, 456),
      (s45Deg2 1398 670 186 1341, 633), (s45Deg2 662 1026 1235 456, 1655),
      (s45Deg2 1428 255 1255 101, 243), (s45Deg2 625 1377 669 340, 849),
      (s45Deg2 797 1417 726 1146, 290), (s45Deg2 1267 424 442 537, 686), (s45Deg2 43 203 250 1222,
      618), (s45Deg2 1590 393 769 809, 1738), (s45Deg2 446 1643 933 1494, 808),
      (s45Deg2 591 1244 713 1570, 140), (s45Deg2 1022 1624 1466 579, 1639),
      (s45Deg2 557 98 932 1302, 365), (s45Deg2 1360 1400 853 739, 1628),
      (s45Deg2 1452 750 1588 206, 531), (s45Deg2 1391 779 1724 1182, 1639),
      (s45Deg2 149 1114 113 894, 983), (s45Deg2 757 357 1732 648, 1295),
      (s45Deg2 315 1709 1042 316, 132), (s45Deg2 62 424 161 1139, 188), (s45Deg2 1249 747 1291 840,
      173), (s45Deg2 771 431 104 1259, 982), (s45Deg2 1341 479 325 508, 622),
      (s45Deg2 478 185 265 778, 392), (s45Deg2 39 606 249 597, 616), (s45Deg2 1673 1171 1297 911,
      1291), (s45Deg2 1468 751 889 1488, 171), (s45Deg2 346 587 212 298, 418),
      (s45Deg2 1420 1151 687 884, 389), (s45Deg2 889 514 7 964, 465), (s45Deg2 1297 661 220 452,
      974), (s45Deg2 928 672 722 720, 839), (s45Deg2 388 809 703 1219, 685),
      (s45Deg2 759 22 1485 518, 1091), (s45Deg2 1155 1443 418 1367, 896),
      (s45Deg2 1483 1685 390 1113, 995), (s45Deg2 143 1306 598 405, 1490),
      (s45Deg2 64 1332 1202 654, 1360), (s45Deg2 36 875 21 1530, 716),
      (s45Deg2 1002 1423 1470 1031, 1441), (s45Deg2 1205 1327 1201 490, 1231),
      (s45Deg2 298 395 1670 134, 234), (s45Deg2 743 522 1394 1133, 839), (s45Deg2 792 542 1581 474,
      688), (s45Deg2 686 1209 997 388, 56), (s45Deg2 605 872 359 814, 1029),
      (s45Deg2 822 1410 809 1360, 627), (s45Deg2 1246 290 928 1296, 1167),
      (s45Deg2 69 874 1359 1479, 1501), (s45Deg2 46 534 1317 1412, 1210),
      (s45Deg2 1527 375 1530 1124, 183), (s45Deg2 683 1199 1255 866, 199),
      (s45Deg2 1499 440 603 653, 1057), (s45Deg2 1470 221 590 1192, 1075),
      (s45Deg2 1735 1740 115 267, 370), (s45Deg2 1714 516 363 1567, 212),
      (s45Deg2 1605 1722 1388 951, 568), (s45Deg2 212 1286 690 83, 1447),
      (s45Deg2 669 1574 167 1333, 19), (s45Deg2 1642 476 796 790, 974),
      (s45Deg2 493 1525 1106 1337, 1177), (s45Deg2 1385 179 607 1404, 1212),
      (s45Deg2 1029 1487 38 904, 345), (s45Deg2 35 1091 268 99, 63), (s45Deg2 53 930 1239 897,
      1400), (s45Deg2 1555 276 313 571, 1356), (s45Deg2 403 1584 886 1302, 1392),
      (s45Deg2 1308 1467 1136 1238, 901), (s45Deg2 1188 202 856 864, 301),
      (s45Deg2 1437 649 502 1088, 1623), (s45Deg2 516 662 713 337, 475),
      (s45Deg2 1558 517 1433 1412, 1366), (s45Deg2 1462 1198 263 1003, 1399),
      (s45Deg2 227 352 1456 1145, 691), (s45Deg2 1126 1537 267 932, 1113),
      (s45Deg2 1420 1262 424 1437, 1450), (s45Deg2 90 1502 343 661, 1565),
      (s45Deg2 993 904 1151 1127, 1567), (s45Deg2 441 1664 1602 812, 853),
      (s45Deg2 1044 370 500 1475, 1112), (s45Deg2 437 37 476 842, 1127)]
  have hfc_chk : chkChainIn (s45Deg2 437 37 1271 905) fullChain s45Zero = true := by decide +kernel
  have hfc_len : fullChain.length = 359 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 360 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      (k : ℤ) • g0 ∧ sieve45BSTMem bstDgs (sieve45DivPack 1747 dc) = true := by
    intro k hk; cases k with
    | zero => exact ⟨s45Zero, hM.1, by rw [hM.2.1, Nat.cast_zero, zero_zsmul], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ s45Zero = (0 : J45 (ZMod 1747)) + ((0 : ℕ) : ℤ) • g0 := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero]
      rcases hchkChainIn (s45Deg2 437 37 1271 905) g0 hvg0 rfl fullChain s45Zero 0 0 hfc_chk hM.1
          h0z j hj with ⟨dc, hvdc, hjdc, hmem_dc⟩
      rw [zero_add, Nat.zero_add] at hjdc; exact ⟨dc, hvdc, hjdc, hmem_dc⟩
  let segs : List (Bool × ℕ × Sieve45YTree) := [(true, 0, [(false, 5), (false, 5), (false, 5),
      (false, 25), (false, 0), (false, 0), (false, 0), (false, 275), (false, 0), (false, 0)]),
      (false, 10, [(false, 567), (false, 0)]), (true, 12, [(false, 263), (false, 0), (false, 0),
      (false, 0), (false, 667), (false, 0), (false, 0), (false, 56)]), (false, 20, [(false, 48),
      (false, 0), (false, 101), (false, 0), (false, 758), (false, 0), (false, 0)]), (true, 27,
      [(false, 177), (false, 0), (false, 0), (false, 795), (false, 0), (false, 0)]), (false, 33,
      [(false, 180), (false, 686), (false, 836), (false, 369)]), (true, 37, [(false, 153), (false,
      623), (false, 0), (false, 0)]), (false, 41, [(false, 25), (false, 0), (false, 816), (false,
      0)]), (true, 45, [(false, 702), (false, 0), (false, 122), (false, 0)]), (false, 49, [(false,
      10)]), (true, 50, [(false, 630), (false, 0), (false, 0), (false, 0), (false, 0), (false,
      481), (false, 0)]), (false, 57, [(false, 614), (false, 329), (false, 218), (false, 0)]),
      (true, 61, [(false, 628), (false, 0)]), (false, 63, [(false, 767), (false, 0), (false, 0)]),
      (true, 66, [(false, 268), (false, 0), (false, 0), (false, 0), (false, 636), (false, 21),
      (false, 564), (false, 0), (false, 0), (false, 0), (false, 0), (false, 308), (false, 350),
      (false, 0), (false, 0)]), (false, 81, [(false, 853), (false, 580), (false, 0), (false, 0),
      (false, 0), (false, 0)]), (true, 87, [(false, 520), (false, 226)]), (false, 89, [(false,
      551)]), (true, 90, [(false, 648), (false, 622), (false, 0), (false, 61), (false, 0), (false,
      0)]), (false, 96, [(false, 435), (false, 0), (false, 0), (false, 0), (false, 18), (false, 0),
      (false, 0), (false, 0), (false, 0)]), (true, 105, [(false, 540), (false, 0)]), (false, 107,
      [(false, 170), (false, 24), (false, 0), (false, 0)]), (true, 111, [(false, 205), (false, 0),
      (false, 0), (false, 0), (false, 817), (false, 0), (false, 0), (false, 447)]), (false, 119,
      [(false, 407), (false, 0), (false, 0), (false, 0)]), (true, 123, [(false, 851), (false, 0),
      (false, 0), (false, 0), (false, 0)]), (false, 128, [(false, 370), (false, 0), (false, 0),
      (false, 193), (false, 496), (false, 0), (false, 379), (false, 330), (false, 4), (false, 0),
      (false, 313)]), (true, 139, [(false, 99), (false, 273)]), (false, 141, [(false, 498), (false,
      0), (false, 838), (false, 0), (false, 0), (false, 0)]), (true, 147, [(false, 238), (false,
      43), (false, 136), (false, 92), (false, 101)]), (false, 152, [(false, 803), (false, 0),
      (false, 178), (false, 68), (false, 0)]), (true, 157, [(false, 201), (false, 0)]), (false,
      159, [(false, 282)]), (true, 160, [(false, 15), (false, 0), (false, 0), (false, 0), (false,
      860), (false, 773), (false, 0), (false, 605), (false, 0), (false, 0), (false, 0), (false, 0),
      (false, 343), (false, 302), (false, 0)]), (false, 175, [(true,
      0x25b00000000000000000000031b000003300000000000020000033f)]), (true, 191, [(false, 93),
      (false, 797), (false, 0)]), (false, 194, [(false, 201), (false, 0), (false, 0), (false, 0)]),
      (true, 198, [(false, 282)]), (false, 199, [(false, 57), (false, 512), (false, 0), (false,
      0)]), (true, 203, [(false, 275), (false, 0), (false, 872)]), (false, 206, [(false, 738),
      (false, 0), (false, 0)]), (true, 209, [(false, 638)]), (false, 210, [(false, 652), (false,
      0), (false, 0), (false, 0), (false, 0), (false, 0)]), (true, 216, [(false, 452), (false, 0),
      (false, 0)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 1747 4271 699 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 219) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 0 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 219) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree
        1747 4271 699 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 219 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 1747 4271 699 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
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
  rcases hComb.2.2.2.2.2.2.2.2.2 1747 4271 699 h2 valid toJ hM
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
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 1747 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 1747 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
