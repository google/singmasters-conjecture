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
# Mordell–Weil Sieve Stage 1 Batch25 (Pillar 6)

Proves `sieve45_stage1_batch_25` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch25`). -/
theorem sieve45_stage1_batch_25 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ)
    (hp : Sieve45GoodPrime 661) [Fact (Nat.Prime 661)] [Fact ((5 : ZMod 661) ≠ 0)]
    (h2 : (2 : ZMod 661) ≠ 0)
    (x y W : ZMod 661)
    (hy : y ^ 2 = (curvePoly45 (ZMod 661)).eval x)
    (hs : 2 * y ≠ 0 ∨ (curvePoly45 (ZMod 661)).derivative.eval x ≠ 0)
    (hpt : j45Point x y hy hs =
      m 0 • sieve45BasisModP 661 h2 0 + m 1 • sieve45BasisModP 661 h2 1 +
      m 2 • sieve45BasisModP 661 h2 2 + m 3 • sieve45BasisModP 661 h2 3)
    (hW : W ^ 2 = 4 * (5 : ZMod 661)⁻¹ * y + 5)
    (hlo : 0 ≤ x.val) (hhi : x.val < 331) :
    Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7
      ((((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat) = true :=
  by
  rcases hArith 661 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 661 h2 0
  set P1 := sieve45BasisModP 661 h2 1
  set P2 := sieve45BasisModP 661 h2 2
  set P3 := sieve45BasisModP 661 h2 3
  have hkr_0 : sieve45LinComb 661 (2786) (0) (0) (866446) = s45Zero := by decide +kernel
  have hk0 : (2786 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (866446 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 661 h2 valid toJ hM (2786) (0) (0) (866446)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 661 (0) (2786) (0) (390040) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (2786 : ℤ) • P1 + (0 : ℤ) • P2 + (390040 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 661 h2 valid toJ hM (0) (2786) (0) (390040)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 661 (0) (0) (2786) (356608) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (2786 : ℤ) • P2 + (356608 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 661 h2 valid toJ hM (0) (0) (2786) (356608)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 661 (0) (0) (0) (877590) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (877590 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 661 h2 valid toJ hM (0) (0) (0) (877590)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 661 (0) (0) (0) (2786) = s45Deg2 473 231 287 389 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 661 h2 valid toJ hM (0) (0) (0) (2786)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 473 231 287 389) := hdg_0.1
  set g0 : J45 (ZMod 661) := toJ (s45Deg2 473 231 287 389)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (2786 : ℤ) • P3 := hdg_0.2
  have hord0 : (315 : ℤ) • g0 = 0 := by
    have hlin : (315 : ℤ) • g0 = (0 : ℤ) • ((2786 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (866446 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (2786 : ℤ) • P1 + (0 : ℤ) • P2 +
        (390040 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2786 : ℤ) • P2 +
        (356608 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (877590 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat
  have ha0_lt : a0 < 315 := by
    have hnn : 0 ≤ ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hlt : ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ) < (315 : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 :=
      by
    have hnn : 0 ≤ ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ) :=
        Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ) :=
        Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 +
        m 3) (315 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (315 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (2786 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (2786 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) • g0) +
        ((m 0) • ((2786 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (866446 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (2786 : ℤ) • P1 + (0 : ℤ) • P2 + (390040 : ℤ) • P3) +
        (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (2786 : ℤ) • P2 + (356608 : ℤ) • P3) + (-m 0 +
        -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (877590 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q3_chk : (sieve45DivCanonical 661 (sieve45Nsmul 661 105 (s45Deg2 473 231 287 389)) &&
      !(sieve45DivEq (sieve45Nsmul 661 105 (s45Deg2 473 231 287 389)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (105 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 661 (sieve45Nsmul 661 105 (s45Deg2 473 231 287 389)) hnz_q3_chk.1
    rcases hComb.2.2.1 661 h2 valid toJ hM 105
        (by decide) (s45Deg2 473 231 287 389) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 661 105 (s45Deg2 473 231 287 389)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 661 105 (s45Deg2 473 231 287 389)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 661 (sieve45Nsmul 661 63 (s45Deg2 473 231 287 389)) &&
      !(sieve45DivEq (sieve45Nsmul 661 63 (s45Deg2 473 231 287 389)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (63 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 661 (sieve45Nsmul 661 63 (s45Deg2 473 231 287 389)) hnz_q5_chk.1
    rcases hComb.2.2.1 661 h2 valid toJ hM 63
        (by decide) (s45Deg2 473 231 287 389) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 661 63 (s45Deg2 473 231 287 389)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 661 63 (s45Deg2 473 231 287 389)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hnz_q7_chk : (sieve45DivCanonical 661 (sieve45Nsmul 661 45 (s45Deg2 473 231 287 389)) &&
      !(sieve45DivEq (sieve45Nsmul 661 45 (s45Deg2 473 231 287 389)) s45Zero)) = true := by
        decide +kernel
  have hnz_q7 : (45 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
    have hne := hComb.2.1 661 (sieve45Nsmul 661 45 (s45Deg2 473 231 287 389)) hnz_q7_chk.1
    rcases hComb.2.2.1 661 h2 valid toJ hM 45
        (by decide) (s45Deg2 473 231 287 389) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 661 45 (s45Deg2 473 231 287 389)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 661 45 (s45Deg2 473 231 287 389)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 315 → q = 3 ∨ q = 5 ∨ q = 7 := by
    intro q hqp hqd
    have hle : q ≤ 315 := Nat.le_of_dvd (by omega) hqd
    have hprod : 315 = 3 * 3 * 5 * 7 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 : ℕ, d0 < 315 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 315 / Nat.gcd d0 315
    have hg_dvd : Nat.gcd d0 315 ∣ 315 := Nat.gcd_dvd_right d0 315
    have hg_lt : Nat.gcd d0 315 < 315 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 315)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 315 = 315 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 315 := dvd_trans hqd ⟨Nat.gcd d0 315, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 315 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 315 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 315 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 315) * k := by rw [hqt]; ring
        _ = 315 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (315 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 315) o0 := by
          have hpos : 0 < Nat.gcd d0 315 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 315) := by
          have hpos : 0 < Nat.gcd d0 315 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 315 * (t * (d0 / Nat.gcd d0 315)) = Nat.gcd d0 315 * (o0 * k) := by
            calc Nat.gcd d0 315 * (t * (d0 / Nat.gcd d0 315)) = t * (Nat.gcd d0 315 *
                (d0 / Nat.gcd d0 315)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 315)]
              _ = 315 * k := hk
              _ = (o0 * Nat.gcd d0 315) * k := by rw [ho_mul]
              _ = Nat.gcd d0 315 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 315
    have hr0_lt : r0 < 315 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 315
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((315 * ((t * d0) / 315) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((315 * ((t * d0) / 315) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (315 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 315 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 315
      have h1 : q * (t * d0) = 315 * (q * ((t * d0) / 315)) + q * r0 := by
        calc q * (t * d0) = q * (315 * ((t * d0) / 315) + r0) := by conv_lhs => rw [← hdiv]
          _ = 315 * (q * ((t * d0) / 315)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 315), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 105 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 105 = 315 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (105 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((315 : ℤ) • g0) +
            (105 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (105 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 105)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (105 : ℤ) = (315 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (315 : ℤ) + (105 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (105 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (105 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (105 : ℤ)) + (105 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (315 : ℤ) + (105 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 63 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 63 = 315 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (63 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((315 : ℤ) • g0) +
            (63 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (63 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 63)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (63 : ℤ) = (315 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (315 : ℤ) + (63 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (63 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (63 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (63 : ℤ)) + (63 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (315 : ℤ) + (63 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
    · have hdvd_sq : 45 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 7) (by rw [show 7 * 45 = 315 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 7 := by omega
      have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (45 : ℤ) • g0 = 0 := by
        have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((315 : ℤ) • g0) +
            (45 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (45 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 45)
          have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (7 : ℤ) * (45 : ℤ) = (315 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (315 : ℤ) + (45 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (45 : ℤ) := by rw [hrc]; ring
              _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (45 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (45 : ℤ)) + (45 : ℤ) := by ring
              _ = (((k * c) / 7 : ℕ) : ℤ) * (315 : ℤ) + (45 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q7 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 315 → v0 < 315 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (315 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (315 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (315 : ℤ) < (315 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 315 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (315 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (315 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (315 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (315 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 661 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 661 a2 b2 w
        match Nat.beq r.1 661 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 661 a2 b2 w).1 661 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 661 a2 b2 w).1 ≠ 661 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 661 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 661)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 661 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 473 231 287 389, 0), (s45Deg2 471 93 319 571,
      0), (s45Deg2 466 309 466 400, 498), (s45Deg2 168 74 296 565, 19), (s45Deg2 556 167 541 327,
      265), (s45Deg2 283 643 201 234, 194), (s45Deg2 469 380 168 330, 430), (s45Deg2 217 4 172 390,
      504), (s45Deg2 346 510 395 644, 19), (s45Deg2 183 485 60 49, 187), (s45Deg2 224 654 636 107,
      440), (s45Deg2 52 561 287 586, 258), (s45Deg2 587 448 354 208, 205), (s45Deg2 524 435 331 9,
      393), (s45Deg2 569 482 650 164, 349), (s45Deg2 26 518 32 128, 54), (s45Deg2 83 567 541 620,
      378)]
  have hbaby_chk : chkChain (s45Deg2 473 231 287 389) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 18 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 473 231 287 389) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 661 (s45Deg2 558 151 336 190) && sieve45DivEq (stepAdd
      (getBaby 17) (s45Deg2 473 231 287 389) 252) (s45Deg2 558 151 336 190)) = true := by
        decide +kernel
  have hstepB_ok : valid (s45Deg2 558 151 336 190) ∧ toJ (s45Deg2 558 151 336 190) =
      (18 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 17) (s45Deg2 473 231 287 389) 252 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 661 _ hstepB_chk.1
    rcases hgetBaby 17 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 17) (s45Deg2 473 231 287 389) 252 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 558 151 336 190, 0),
      (s45Deg2 156 643 127 188, 0), (s45Deg2 589 91 642 360, 370), (s45Deg2 97 636 371 531, 560),
      (s45Deg2 181 49 633 333, 244), (s45Deg2 375 649 340 425, 215), (s45Deg2 523 54 529 229, 170),
      (s45Deg2 291 397 95 349, 311), (s45Deg2 217 94 215 425, 10), (s45Deg2 348 337 382 205, 259),
      (s45Deg2 17 455 610 214, 119), (s45Deg2 606 656 448 174, 367), (s45Deg2 587 155 563 636,
      144), (s45Deg2 114 156 579 489, 89), (s45Deg2 390 175 30 504, 99), (s45Deg2 331 511 390 534,
      116), (s45Deg2 346 510 266 17, 251)]
  have hgiant_chk : chkChain (s45Deg2 558 151 336 190) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 18 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((18 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((18 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 558 151 336 190) ((18 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
          s45Zero 0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 95379669029 (BinaryTree.node 47332994521 (BinaryTree.node 26142356138
      (BinaryTree.node 15715805497 (BinaryTree.node 3000023264 (BinaryTree.node 2425594406
      (BinaryTree.node 1117626235 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 2744588861 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 12432864331 (BinaryTree.node 9395129091 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 14435812302 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 21721718260
      (BinaryTree.node 16069996670 (BinaryTree.node 15881128063 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 18404125296 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 23943049685
      (BinaryTree.node 22492533127 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 24924119566
      (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 37133768262 (BinaryTree.node
      29613812214 (BinaryTree.node 27885221145 (BinaryTree.node 26730241129 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 28098612024 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 32322065925 (BinaryTree.node 32032127445 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 36797387802 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 44943838598
      (BinaryTree.node 42420253599 (BinaryTree.node 37672186035 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 43331574677 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 45650085972
      (BinaryTree.node 45618600755 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 46881676037
      (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 75560556519 (BinaryTree.node
      54350359118 (BinaryTree.node 50448643646 (BinaryTree.node 49710790006 (BinaryTree.node
      47552817580 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 49938420821 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 53475167940 (BinaryTree.node 51398516183 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 53887182173 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 63921234095 (BinaryTree.node 60226798119 (BinaryTree.node 54987495509
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 62071482638 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 65693615169 (BinaryTree.node 64554517490 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 70673072495 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 88053855909 (BinaryTree.node 79056927145 (BinaryTree.node 76309990156
      (BinaryTree.node 75711599398 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 78718898972
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 86939038242 (BinaryTree.node 84647781409
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 88021171499 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 90355088588 (BinaryTree.node 89439468801 (BinaryTree.node
      88760441254 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 90250647842 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 94708560964 (BinaryTree.node 94676085513 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 94740671448 (BinaryTree.nil) (BinaryTree.nil)))))))
      (BinaryTree.node 145539838834 (BinaryTree.node 114880502194 (BinaryTree.node 103169222569
      (BinaryTree.node 100022089926 (BinaryTree.node 96481586382 (BinaryTree.node 95810473135
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 96909949322 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 101751028739 (BinaryTree.node 100939483186
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 102752437739 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 107777269637 (BinaryTree.node 106514703334
      (BinaryTree.node 104250722104 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 106541892719
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 112471046222 (BinaryTree.node
      112132720687 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 113166838070 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 136839296234 (BinaryTree.node 126635748538
      (BinaryTree.node 120517020175 (BinaryTree.node 115629707587 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 122891451351 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      136202370989 (BinaryTree.node 129118757772 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      136238191059 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 140741863664
      (BinaryTree.node 139791129851 (BinaryTree.node 137715284424 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 139944677628 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      142546297023 (BinaryTree.node 141251414453 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      143636988532 (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node 165047406616
      (BinaryTree.node 157122943926 (BinaryTree.node 150696759550 (BinaryTree.node 146438920926
      (BinaryTree.node 146246593974 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 146686330519
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 152462299797 (BinaryTree.node
      151618193873 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 153518293817 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 161113072608 (BinaryTree.node 159452935920
      (BinaryTree.node 159157787763 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 160009641139
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 163304515885 (BinaryTree.node
      163091471868 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 164459974117 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 179296150273 (BinaryTree.node 172785791436
      (BinaryTree.node 168697659673 (BinaryTree.node 166304059961 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 171618476944 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      175474221463 (BinaryTree.node 175309231753 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      178757329085 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 186163637137
      (BinaryTree.node 180485325546 (BinaryTree.node 179404632689 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 184439185163 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node
      190072851105 (BinaryTree.node 188445626123 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      190108685367 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (95379669029, 7,
      0) (BinaryTree.node (47332994521, 98, 93) (BinaryTree.node (26142356138, 313,
      415) (BinaryTree.node (15715805497, 273, 124) (BinaryTree.node (3000023264, 111,
      298) (BinaryTree.node (2425594406, 238, 634) (BinaryTree.node (1117626235, 266,
      170) (BinaryTree.node (0, 0,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (2744588861, 14,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12432864331, 187,
      73) (BinaryTree.node (9395129091, 56,
      33) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (14435812302, 168,
      263) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (21721718260, 91,
      361) (BinaryTree.node (16069996670, 253, 643) (BinaryTree.node (15881128063, 134,
      340) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (18404125296, 78,
      159) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (23943049685, 218,
      36) (BinaryTree.node (22492533127, 241,
      318) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (24924119566, 248,
      301) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (37133768262, 286,
      268) (BinaryTree.node (29613812214, 280, 603) (BinaryTree.node (27885221145, 311,
      29) (BinaryTree.node (26730241129, 122,
      608) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (28098612024, 89,
      337) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (32322065925, 79,
      543) (BinaryTree.node (32032127445, 265,
      27) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (36797387802, 27,
      195) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (44943838598, 96,
      642) (BinaryTree.node (42420253599, 186, 196) (BinaryTree.node (37672186035, 243,
      1) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (43331574677, 156,
      171) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (45650085972, 285,
      305) (BinaryTree.node (45618600755, 45,
      154) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (46881676037, 258,
      327) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (75560556519, 59,
      569) (BinaryTree.node (54350359118, 228, 229) (BinaryTree.node (50448643646, 216,
      0) (BinaryTree.node (49710790006, 63, 326) (BinaryTree.node (47552817580, 209,
      322) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (49938420821, 133,
      176) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (53475167940, 125,
      423) (BinaryTree.node (51398516183, 227,
      324) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (53887182173, 151,
      337) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (63921234095, 211,
      478) (BinaryTree.node (60226798119, 13, 0) (BinaryTree.node (54987495509, 83,
      177) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (62071482638, 198,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (65693615169, 213,
      463) (BinaryTree.node (64554517490, 64,
      537) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (70673072495, 275,
      267) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (88053855909, 197,
      429) (BinaryTree.node (79056927145, 263, 456) (BinaryTree.node (76309990156, 184,
      229) (BinaryTree.node (75711599398, 115,
      131) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (78718898972, 314,
      563) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (86939038242, 261,
      304) (BinaryTree.node (84647781409, 291,
      191) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (88021171499, 274,
      233) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (90355088588, 171,
      488) (BinaryTree.node (89439468801, 250, 344) (BinaryTree.node (88760441254, 136,
      626) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (90250647842, 55,
      231) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (94708560964, 282,
      395) (BinaryTree.node (94676085513, 5,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (94740671448, 225,
      25) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (145539838834, 30,
      533) (BinaryTree.node (114880502194, 131, 475) (BinaryTree.node (103169222569, 41,
      91) (BinaryTree.node (100022089926, 124, 167) (BinaryTree.node (96481586382, 33,
      95) (BinaryTree.node (95810473135, 308,
      263) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (96909949322, 167,
      30) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (101751028739, 65,
      280) (BinaryTree.node (100939483186, 260,
      554) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (102752437739, 109,
      222) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (107777269637, 169,
      319) (BinaryTree.node (106514703334, 277, 395) (BinaryTree.node (104250722104, 54,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (106541892719, 24,
      462) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (112471046222, 1,
      0) (BinaryTree.node (112132720687, 52,
      453) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (113166838070, 66,
      572) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (136839296234, 87,
      300) (BinaryTree.node (126635748538, 251, 654) (BinaryTree.node (120517020175, 40,
      391) (BinaryTree.node (115629707587, 256,
      49) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (122891451351, 108,
      0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (136202370989, 232,
      232) (BinaryTree.node (129118757772, 117,
      234) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (136238191059, 231,
      303) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (140741863664, 99,
      74) (BinaryTree.node (139791129851, 88, 408) (BinaryTree.node (137715284424, 190,
      299) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (139944677628, 119,
      184) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (142546297023, 192,
      255) (BinaryTree.node (141251414453, 182,
      153) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (143636988532, 106,
      307) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (165047406616, 2,
      0) (BinaryTree.node (157122943926, 73, 197) (BinaryTree.node (150696759550, 86,
      404) (BinaryTree.node (146438920926, 101, 125) (BinaryTree.node (146246593974, 219,
      476) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (146686330519, 165,
      125) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (152462299797, 68,
      19) (BinaryTree.node (151618193873, 276,
      37) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (153518293817, 72,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (161113072608, 289,
      514) (BinaryTree.node (159452935920, 20, 6) (BinaryTree.node (159157787763, 50,
      287) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (160009641139, 304,
      273) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (163304515885, 4,
      0) (BinaryTree.node (163091471868, 226,
      430) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (164459974117, 193,
      569) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (179296150273, 17,
      0) (BinaryTree.node (172785791436, 237, 82) (BinaryTree.node (168697659673, 74,
      501) (BinaryTree.node (166304059961, 262,
      655) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (171618476944, 293,
      462) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (175474221463, 42,
      344) (BinaryTree.node (175309231753, 181,
      463) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (178757329085, 128,
      289) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (186163637137, 9,
      0) (BinaryTree.node (180485325546, 23, 274) (BinaryTree.node (179404632689, 264,
      312) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (184439185163, 25,
      237) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (190072851105, 49,
      297) (BinaryTree.node (188445626123, 301,
      554) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (190108685367, 95,
      99) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 18)) (getBaby (c0 % 18)) w0
          Nat.beq pk pk' && Nat.blt c0 315 && Nat.testBit
            0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 c0 &&
            sieve45DivCanonical 661 dc && Nat.beq (sieve45DivPack 661 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        315 ∧ Nat.testBit
        0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 c0 =
        true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 661 dc = pk := by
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
          have hc0_lt : c0 < 315 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 18 < 18 := by omega
          have hb_lt : c0 % 18 < 18 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 18) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 18) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 661 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((18 * (c0 / 18) : ℕ) : ℤ) + ((c0 % 18 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 18
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 661 2786 529 true bst 0 ([(true,
      0x8800000000004a013800000000003201130000000001030019000500050005), (true,
      0x137014000000000000001480000000000ec00000000), (true,
      0x9000ae00000053000000d500000000007d011f0000012800b50000), (true,
      0x5d0000013e0010010d00d8000000e900000029001400e40000005b0000008e)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x8800000000004a013800000000003201130000000001030019000500050005), (true,
      0x137014000000000000001480000000000ec00000000), (true,
      0x9000ae00000053000000d500000000007d011f0000012800b50000), (true,
      0x5d0000013e0010010d00d8000000e900000029001400e40000005b0000008e)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 661 2786 529 true bst 64 ([(true,
      0x6d011b0000000000e10056004a000000000020000001080036011900000048), (true,
      0x3500000000004601190077000c0000010d0000000200000100001a00000000), (true,
      0x10200d20000000000000000002d00000122007800f0010f00c10000), (true,
      0x3800c7014800e60110000000000000010e0000000000f4007a000000b60095)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x6d011b0000000000e10056004a000000000020000001080036011900000048), (true,
      0x3500000000004601190077000c0000010d0000000200000100001a00000000), (true,
      0x10200d20000000000000000002d00000122007800f0010f00c10000), (true,
      0x3800c7014800e60110000000000000010e0000000000f4007a000000b60095)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 661 2786 529 true bst 128 ([(true,
      0x3d00a30000006e00000000000000b40000010800c700940000004d01380000), (true,
      0x1460000000b000000000000000000000000000000000000005f000000000000), (true,
      0x89003a00000000000000d60000000000000000003c0000000000000000), (true,
      0x60008b004d00640122001f00000126000000000000012a0000000000870000)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x3d00a30000006e00000000000000b40000010800c700940000004d01380000), (true,
      0x1460000000b000000000000000000000000000000000000005f000000000000), (true,
      0x89003a00000000000000d60000000000000000003c0000000000000000), (true,
      0x60008b004d00640122001f00000126000000000000012a0000000000870000)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 661 2786 529 true bst 192 ([(true,
      0x1009300590000002b0063007200000000000000b7000000c100b500000000), (true,
      0x49000000c100fc0098000000000000000b0000007000000071), (true,
      0x34000001340000002f00000000000000b200c9004c0083002c00000000), (true,
      0xde0000006e007600000000000000fa011b006300d90000013200c701330000)]) = true := by
        decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x1009300590000002b0063007200000000000000b7000000c100b500000000), (true,
      0x49000000c100fc0098000000000000000b0000007000000071), (true,
      0x34000001340000002f00000000000000b200c9004c0083002c00000000), (true,
      0xde0000006e007600000000000000fa011b006300d90000013200c701330000)]) = 64 := by decide
  have hyt_4 : sieve45CheckM1Tree 661 2786 529 true bst 256 ([(true,
      0x11b000600000000004b00a5000000000000000000000000007400000111), (true,
      0x77000000fb010200000081005d00000000007b013901370000006e0000), (true,
      0x12300000000000000c200230000007500000016011600fb0000001600000000), (true,
      0x14011e002b0000000400c100000000008c0063000000bb0000000000370000)]) = true := by
        decide +kernel
  have hytlen_4 : sieve45YTreeLen ([(true,
      0x11b000600000000004b00a5000000000000000000000000007400000111), (true,
      0x77000000fb010200000081005d00000000007b013901370000006e0000), (true,
      0x12300000000000000c200230000007500000016011600fb0000001600000000), (true,
      0x14011e002b0000000400c100000000008c0063000000bb0000000000370000)]) = 64 := by decide
  have hyt_5 : sieve45CheckM1Tree 661 2786 529 true bst 320 ([(false, 0), (false, 307), (false,
      50), (false, 0), (false, 0), (false, 181), (false, 19), (false, 0), (false, 0), (false, 0),
      (false, 178)]) = true := by decide +kernel
  have hytlen_5 : sieve45YTreeLen ([(false, 0), (false, 307), (false, 50), (false, 0), (false, 0),
      (false, 181), (false, 19), (false, 0), (false, 0), (false, 0), (false, 178)]) = 11 := by
        decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (2786 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 661 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x8800000000004a013800000000003201130000000001030019000500050005), (true,
                    0x137014000000000000001480000000000ec00000000), (true,
                    0x9000ae00000053000000d500000000007d011f0000012800b50000), (true,
                    0x5d0000013e0010010d00d8000000e900000029001400e40000005b0000008e)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x6d011b0000000000e10056004a000000000020000001080036011900000048), (true,
                    0x3500000000004601190077000c0000010d0000000200000100001a00000000), (true,
                    0x10200d20000000000000000002d00000122007800f0010f00c10000), (true,
                    0x3800c7014800e60110000000000000010e0000000000f4007a000000b60095)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x3d00a30000006e00000000000000b40000010800c700940000004d01380000), (true,
                    0x1460000000b000000000000000000000000000000000000005f000000000000), (true,
                    0x89003a00000000000000d60000000000000000003c0000000000000000), (true,
                    0x60008b004d00640122001f00000126000000000000012a0000000000870000)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    by_cases hxc_3 : x.val < 256
    · exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x1009300590000002b0063007200000000000000b7000000c100b500000000), (true,
                    0x49000000c100fc0098000000000000000b0000007000000071), (true,
                    0x34000001340000002f00000000000000b200c9004c0083002c00000000), (true,
                    0xde0000006e007600000000000000fa011b006300d90000013200c701330000)]) hyt_3 x y W
                    hy hs (by omega) (by rw [hytlen_3]; omega) hW
    by_cases hxc_4 : x.val < 320
    · exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 256 ([(true,
                    0x11b000600000000004b00a5000000000000000000000000007400000111), (true,
                    0x77000000fb010200000081005d00000000007b013901370000006e0000), (true,
                    0x12300000000000000c200230000007500000016011600fb0000001600000000), (true,
                    0x14011e002b0000000400c100000000008c0063000000bb0000000000370000)]) hyt_4 x y W
                    hy hs (by omega) (by rw [hytlen_4]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 661 2786 529 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 320 ([(false, 0), (false, 307), (false, 50), (false, 0), (false,
                    0), (false, 181), (false, 19), (false, 0), (false, 0), (false, 0), (false,
                    178)]) hyt_5 x y W hy hs (by omega) (by rw [hytlen_5]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 661 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 661 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
