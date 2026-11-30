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
# Mordell–Weil Sieve Stage 1 P2_67 (Pillar 6)

Proves `sieve45_stage1_p2_67` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`P2_67`). -/
theorem sieve45_stage1_p2_67 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x740a4080241855c ((((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
      (58 : ℤ) * m 3) % (60 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 67 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 67) ≠ 0 := by decide
  have h2 : (2 : ZMod 67) ≠ 0 := by decide
  have : Fact (Nat.Prime 67) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 67) ≠ 0) := ⟨h5⟩
  rcases hgp 67 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 67 := x.val_lt
  rcases hArith 67 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 67 h2 0
  set P1 := sieve45BasisModP 67 h2 1
  set P2 := sieve45BasisModP 67 h2 2
  set P3 := sieve45BasisModP 67 h2 3
  have hkr_0 : sieve45LinComb 67 (47) (47) (0) (282) = s45Zero := by decide +kernel
  have hk0 : (47 : ℤ) • P0 + (47 : ℤ) • P1 + (0 : ℤ) • P2 + (282 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 67 h2 valid toJ hM (47) (47) (0) (282)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 67 (0) (94) (0) (705) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (94 : ℤ) • P1 + (0 : ℤ) • P2 + (705 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 67 h2 valid toJ hM (0) (94) (0) (705)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 67 (0) (0) (47) (1316) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (47 : ℤ) • P2 + (1316 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 67 h2 valid toJ hM (0) (0) (47) (1316)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 67 (0) (0) (0) (1410) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (1410 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 67 h2 valid toJ hM (0) (0) (0) (1410)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 67 (0) (47) (0) (329) = s45Deg2 4 8 57 5 := by decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 67 h2 valid toJ hM (0) (47) (0) (329)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 4 8 57 5) := hdg_0.1
  set g0 : J45 (ZMod 67) := toJ (s45Deg2 4 8 57 5)
  have hg0_eq : g0 = (0 : ℤ) • P0 + (47 : ℤ) • P1 + (0 : ℤ) • P2 + (329 : ℤ) • P3 := hdg_0.2
  have hord0 : (60 : ℤ) • g0 = 0 := by
    have hlin : (60 : ℤ) • g0 = (0 : ℤ) • ((47 : ℤ) • P0 + (47 : ℤ) • P1 + (0 : ℤ) • P2 +
        (282 : ℤ) • P3) + (30 : ℤ) • ((0 : ℤ) • P0 + (94 : ℤ) • P1 + (0 : ℤ) • P2 +
        (705 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (47 : ℤ) • P2 +
        (1316 : ℤ) • P3) + (-1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (1410 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
      (58 : ℤ) * m 3) % (60 : ℤ)).toNat
  have ha0_lt : a0 < 60 := by
    have hnn : 0 ≤ ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
        (58 : ℤ) * m 3) % (60 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 + (58 : ℤ) * m 3) % (60 : ℤ) <
        (60 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 + (58 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
        (58 : ℤ) * m 3) % (60 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
        (58 : ℤ) * m 3) % (60 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
        (58 : ℤ) * m 3) (60 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (47 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (47 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 + (58 : ℤ) * m 3) • g0) +
        ((m 0) • ((47 : ℤ) • P0 + (47 : ℤ) • P1 + (0 : ℤ) • P2 + (282 : ℤ) • P3) +
        ((-29 : ℤ) * m 0 + (-7 : ℤ) * m 1 + (-28 : ℤ) * m 2 + (-29 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (94 : ℤ) • P1 + (0 : ℤ) • P2 + (705 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (47 : ℤ) • P2 + (1316 : ℤ) • P3) + (m 0 + m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
        (0 : ℤ) • P2 + (1410 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 67 (sieve45Nsmul 67 30 (s45Deg2 4 8 57 5)) &&
      !(sieve45DivEq (sieve45Nsmul 67 30 (s45Deg2 4 8 57 5)) s45Zero)) = true := by decide +kernel
  have hnz_q2 : (30 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 67 (sieve45Nsmul 67 30 (s45Deg2 4 8 57 5)) hnz_q2_chk.1
    rcases hComb.2.2.1 67 h2 valid toJ hM 30 (by decide) (s45Deg2 4 8 57 5) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 67 30 (s45Deg2 4 8 57 5)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 67 30 (s45Deg2 4 8 57 5)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 67 (sieve45Nsmul 67 20 (s45Deg2 4 8 57 5)) &&
      !(sieve45DivEq (sieve45Nsmul 67 20 (s45Deg2 4 8 57 5)) s45Zero)) = true := by decide +kernel
  have hnz_q3 : (20 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 67 (sieve45Nsmul 67 20 (s45Deg2 4 8 57 5)) hnz_q3_chk.1
    rcases hComb.2.2.1 67 h2 valid toJ hM 20 (by decide) (s45Deg2 4 8 57 5) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 67 20 (s45Deg2 4 8 57 5)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 67 20 (s45Deg2 4 8 57 5)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 67 (sieve45Nsmul 67 12 (s45Deg2 4 8 57 5)) &&
      !(sieve45DivEq (sieve45Nsmul 67 12 (s45Deg2 4 8 57 5)) s45Zero)) = true := by decide +kernel
  have hnz_q5 : (12 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 67 (sieve45Nsmul 67 12 (s45Deg2 4 8 57 5)) hnz_q5_chk.1
    rcases hComb.2.2.1 67 h2 valid toJ hM 12 (by decide) (s45Deg2 4 8 57 5) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 67 12 (s45Deg2 4 8 57 5)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 67 12 (s45Deg2 4 8 57 5)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 60 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 60 := Nat.le_of_dvd (by omega) hqd
    have hprod : 60 = 2 * 2 * 3 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with (((h0 | h1) | h2) | h3)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
  have hker : ∀ d0 : ℕ, d0 < 60 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 60 / Nat.gcd d0 60
    have hg_dvd : Nat.gcd d0 60 ∣ 60 := Nat.gcd_dvd_right d0 60
    have hg_lt : Nat.gcd d0 60 < 60 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 60)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 60 = 60 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 60 := dvd_trans hqd ⟨Nat.gcd d0 60, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 60 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 60 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 60 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 60) * k := by rw [hqt]; ring
        _ = 60 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (60 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 60) o0 := by
          have hpos : 0 < Nat.gcd d0 60 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 60) := by
          have hpos : 0 < Nat.gcd d0 60 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 60 * (t * (d0 / Nat.gcd d0 60)) = Nat.gcd d0 60 * (o0 * k) := by
            calc Nat.gcd d0 60 * (t * (d0 / Nat.gcd d0 60)) = t * (Nat.gcd d0 60 *
                (d0 / Nat.gcd d0 60)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 60)]
              _ = 60 * k := hk
              _ = (o0 * Nat.gcd d0 60) * k := by rw [ho_mul]
              _ = Nat.gcd d0 60 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 60
    have hr0_lt : r0 < 60 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 60
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((60 * ((t * d0) / 60) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
          by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((60 * ((t * d0) / 60) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 60 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 60
      have h1 : q * (t * d0) = 60 * (q * ((t * d0) / 60)) + q * r0 := by
        calc q * (t * d0) = q * (60 * ((t * d0) / 60) + r0) := by conv_lhs => rw [← hdiv]
          _ = 60 * (q * ((t * d0) / 60)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 60), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 30 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 30 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (30 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (30 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (30 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 30)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (30 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (60 : ℤ) + (30 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (30 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (30 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (30 : ℤ)) + (30 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (60 : ℤ) + (30 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 20 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 20 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (20 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (20 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (20 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 20)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (20 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (60 : ℤ) + (20 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (20 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (20 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (20 : ℤ)) + (20 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (60 : ℤ) + (20 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 12 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 12 = 60 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (12 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((60 : ℤ) • g0) +
            (12 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (12 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 12)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (12 : ℤ) = (60 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (60 : ℤ) + (12 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (12 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (12 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (12 : ℤ)) + (12 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (60 : ℤ) + (12 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 60 → v0 < 60 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) < (60 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 60 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (60 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (60 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (60 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match sieve45DivEq a s45Zero with
    | true => b
    | false => match sieve45DivEq b s45Zero with
      | true => a
      | false => match Nat.beq w 0 with
        | true => sieve45Add 67 a b
        | false =>
          match a, b with
          | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
            let r := sieve45HarleyWit 67 a2 b2 w
            match Nat.beq r.1 67 with | true => s45Invalid | false => s45Div2ToDiv r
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
          cases hrp : Nat.beq (sieve45HarleyWit 67 a2 b2 w).1 67 with
          | true => simp only [hrp] at hne; exact absurd rfl hne
          | false =>
            simp only [hrp] at hne ⊢
            have hnep : (sieve45HarleyWit 67 a2 b2 w).1 ≠ 67 := fun heq => by
                rw [heq, Nat.beq_refl] at hrp; cases hrp
            exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 67 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 67)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 67 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 4 8 57 5, 0), (s45Deg2 18 34 29 7, 0),
      (s45Deg2 18 12 39 66, 13), (s45Deg2 66 38 13 41, 12), (s45Deg2 1 62 22 66, 59),
      (s45Deg2 3 2 57 52, 62), (s45Deg2 57 21 59 49, 33)]
  have hbaby_chk : chkChain (s45Deg2 4 8 57 5) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 8 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have := hchkChain (s45Deg2 4 8 57 5) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 67 (s45Deg2 16 7 22 49) && sieve45DivEq (stepAdd (getBaby
      7) (s45Deg2 4 8 57 5) 47) (s45Deg2 16 7 22 49)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 16 7 22 49) ∧ toJ (s45Deg2 16 7 22 49) = (8 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 7) (s45Deg2 4 8 57 5) 47 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 67 _ hstepB_chk.1
    rcases hgetBaby 7 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 7) (s45Deg2 4 8 57 5) 47 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 16 7 22 49, 0), (s45Deg2 39 66 27 30, 0),
      (s45Deg2 62 50 56 58, 39), (s45Deg2 31 29 6 62, 23), (s45Deg2 39 33 42 3, 28),
      (s45Deg2 32 19 65 29, 30), (s45Deg2 66 38 54 26, 30)]
  have hgiant_chk : chkChain (s45Deg2 16 7 22 49) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 8 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((8 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((8 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 16 7 22 49) ((8 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero 0
          hgiant_chk hM.1 h0z k (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 12396742 (BinaryTree.node 2242308 (BinaryTree.node 1376095 (BinaryTree.node
      876819 (BinaryTree.node 431767 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
      (BinaryTree.node 1987604 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 8069346
      (BinaryTree.node 4560962 (BinaryTree.node 4492303 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)) (BinaryTree.node 9153044 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 18605194 (BinaryTree.node 18223148 (BinaryTree.node 15900176 (BinaryTree.node
      14841120 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 18480190
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 19089689 (BinaryTree.node 18771558
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 20030741 (BinaryTree.nil)
      (BinaryTree.nil))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (12396742, 4,
      0) (BinaryTree.node (2242308, 2, 0) (BinaryTree.node (1376095, 35,
      14) (BinaryTree.node (876819, 22, 58) (BinaryTree.node (431767, 57,
      5) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1987604, 45,
      36) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8069346, 56,
      0) (BinaryTree.node (4560962, 54, 35) (BinaryTree.node (4492303, 47,
      65) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (9153044, 16,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (18605194, 42,
      24) (BinaryTree.node (18223148, 58, 36) (BinaryTree.node (15900176, 6,
      0) (BinaryTree.node (14841120, 8,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (18480190, 15,
      62) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (19089689, 25,
      60) (BinaryTree.node (18771558, 10,
      66) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (20030741, 3,
      0) (BinaryTree.nil) (BinaryTree.nil))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 8)) (getBaby (c0 % 8)) w0
          Nat.beq pk pk' && Nat.blt c0 60 && Nat.testBit 0x740a4080241855c c0 &&
            sieve45DivCanonical 67 dc && Nat.beq (sieve45DivPack 67 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 < 60 ∧ Nat.testBit 0x740a4080241855c c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 67 dc = pk := by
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
          have hc0_lt : c0 < 60 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 8 < 8 := by omega
          have hb_lt : c0 % 8 < 8 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 8) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 8) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 67 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((8 * (c0 / 8) : ℕ) : ℤ) + ((c0 % 8 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 8
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  let bstDgs : Sieve45NatBST :=
      BinaryTree.node 9589233 (BinaryTree.node 1987604 (BinaryTree.node 1097567 (BinaryTree.node
      197017 (BinaryTree.node 57 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 120704 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 511413
      (BinaryTree.node 431767 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 876819
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1695402 (BinaryTree.node 1267680
      (BinaryTree.node 1172026 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1376095
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1784108 (BinaryTree.node 1764718
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1861224 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 5620714 (BinaryTree.node 3906041 (BinaryTree.node
      2764148 (BinaryTree.node 2242308 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2764187
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 4560962 (BinaryTree.node 4492303
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 5455600 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 8069346 (BinaryTree.node 6984067 (BinaryTree.node 6742335
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 7080406 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 9153044 (BinaryTree.node 9019707 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node 17703540 (BinaryTree.node 13484139
      (BinaryTree.node 11316742 (BinaryTree.node 10477106 (BinaryTree.node 9992294 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 10873087 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 12396742 (BinaryTree.node 11443767 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 13382962 (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 15900176
      (BinaryTree.node 14841120 (BinaryTree.node 13727219 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 15008192 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 16556043
      (BinaryTree.node 15975165 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
      (BinaryTree.node 19089689 (BinaryTree.node 18605194 (BinaryTree.node 18223148 (BinaryTree.node
      17703579 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 18480190 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 18697226 (BinaryTree.node 18680704 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 18771558 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 19586971 (BinaryTree.node 19289630 (BinaryTree.node 19196746 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 19367797 (BinaryTree.nil) (BinaryTree.nil)))
      (BinaryTree.node 20030741 (BinaryTree.node 19957761 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.nil)))))
  let chkChainIn (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 67 hd.1 && sieve45DivEq nxt hd.1 &&
        sieve45BSTMem bstDgs (sieve45DivPack 67 hd.1) && ih hd.1) l
  have hchkChainIn : ∀ (step : Sieve45Div) (g : J45 (ZMod 67)), valid step → toJ step = g →
      ∀ (l : List (Sieve45Div × Nat)) (cur : Sieve45Div) (base : J45 (ZMod 67)) (k : ℕ),
        chkChainIn step l cur = true → valid cur → toJ cur = base + (k : ℤ) • g →
        ∀ i : ℕ, i < l.length →
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = base + ((k + i + 1 : ℕ) : ℤ) • g ∧
            sieve45BSTMem bstDgs (sieve45DivPack 67 dc) = true := by
    intro step g hvs hjs l; induction l with
    | nil => intro _ _ _ _ _ _ i hi; simp at hi
    | cons hd tl ih =>
      intro cur base k hchk hvc hjc i hi
      simp only [chkChainIn, Bool.and_eq_true] at hchk
      have heq : stepAdd cur step hd.2 = hd.1 := hComb.1 _ _ hchk.1.1.2
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 67 _ hchk.1.1.1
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
  have hd_off_in : sieve45BSTMem bstDgs (sieve45DivPack 67 s45Zero) = true := by decide +kernel
  let fullChain : List (Sieve45Div × Nat) := [(s45Deg2 4 8 57 5, 0), (s45Deg2 18 34 29 7, 0),
      (s45Deg2 18 12 39 66, 13), (s45Deg2 66 38 13 41, 12), (s45Deg2 1 62 22 66, 59),
      (s45Deg2 3 2 57 52, 62), (s45Deg2 57 21 59 49, 33), (s45Deg2 16 7 22 49, 47),
      (s45Deg2 47 63 54 34, 24), (s45Deg2 33 45 26 62, 32), (s45Deg2 57 64 26 22, 40),
      (s45Deg2 32 19 2 38, 14), (s45Deg2 19 49 6 53, 53), (s45Deg2 46 18 35 23, 60),
      (s45Deg2 48 51 28 61, 10), (s45Deg2 39 66 27 30, 22), (s45Deg2 34 51 11 9, 30),
      (s45Deg2 30 41 11 6, 50), (s45Deg2 53 54 13 23, 21), (s45Deg2 39 33 25 64, 54),
      (s45Deg2 7 9 65 12, 41), (s45Deg2 56 21 60 2, 6), (s45Deg2 36 59 42 0, 28),
      (s45Deg2 62 50 56 58, 16), (s45Deg2 48 36 30 63, 60), (s45Deg2 58 10 58 31, 6),
      (s45Deg2 39 26 13 4, 45), (s45Deg2 31 29 61 5, 20), (s45Deg2 61 5 8 64, 36), (s45Deg1 56 0,
      0), (s45Deg2 61 5 59 3, 0), (s45Deg2 31 29 6 62, 59), (s45Deg2 39 26 54 63, 3),
      (s45Deg2 58 10 9 36, 38), (s45Deg2 48 36 37 4, 47), (s45Deg2 62 50 11 9, 26),
      (s45Deg2 36 59 25 0, 35), (s45Deg2 56 21 7 65, 51), (s45Deg2 7 9 2 55, 54),
      (s45Deg2 39 33 42 3, 53), (s45Deg2 53 54 54 44, 4), (s45Deg2 30 41 56 61, 14),
      (s45Deg2 34 51 56 58, 31), (s45Deg2 39 66 40 37, 42), (s45Deg2 48 51 39 6, 9),
      (s45Deg2 46 18 32 44, 60), (s45Deg2 19 49 61 14, 54), (s45Deg2 32 19 65 29, 27),
      (s45Deg2 57 64 41 45, 37), (s45Deg2 33 45 41 5, 1), (s45Deg2 47 63 13 33, 57),
      (s45Deg2 16 7 45 18, 49), (s45Deg2 57 21 8 18, 4), (s45Deg2 3 2 10 15, 40),
      (s45Deg2 1 62 45 1, 6), (s45Deg2 66 38 54 26, 16), (s45Deg2 18 12 28 1, 5),
      (s45Deg2 18 34 38 60, 11), (s45Deg2 4 8 10 62, 47)]
  have hfc_chk : chkChainIn (s45Deg2 4 8 57 5) fullChain s45Zero = true := by decide +kernel
  have hfc_len : fullChain.length = 59 := by decide +kernel
  have hex_in : ∀ k : ℕ, k < 60 → ∃ dc : Sieve45Div, valid dc ∧ toJ dc =
      (k : ℤ) • g0 ∧ sieve45BSTMem bstDgs (sieve45DivPack 67 dc) = true := by
    intro k hk; cases k with
    | zero => exact ⟨s45Zero, hM.1, by rw [hM.2.1, Nat.cast_zero, zero_zsmul], hd_off_in⟩
    | succ j =>
      have hj : j < fullChain.length := by rw [hfc_len]; omega
      have h0z : toJ s45Zero = (0 : J45 (ZMod 67)) + ((0 : ℕ) : ℤ) • g0 := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul, add_zero]
      rcases hchkChainIn (s45Deg2 4 8 57 5) g0 hvg0 rfl fullChain s45Zero 0 0 hfc_chk hM.1 h0z j hj
          with ⟨dc, hvdc, hjdc, hmem_dc⟩
      rw [zero_add, Nat.zero_add] at hjdc; exact ⟨dc, hvdc, hjdc, hmem_dc⟩
  let segs : List (Bool × ℕ × Sieve45YTree) := [(true, 0, [(false, 5), (false, 5), (false, 5),
      (false, 25), (false, 0), (false, 30), (false, 0), (false, 7), (false, 26), (false, 0),
      (false, 0), (false, 0)]), (false, 12, [(false, 7), (false, 0), (false, 0), (false, 0),
      (false, 7), (false, 0), (false, 0), (false, 22)]), (true, 20, [(false, 4)]), (false, 21,
      [(false, 28), (false, 9), (false, 0), (false, 0), (false, 24), (false, 0), (false, 0),
      (false, 0), (false, 0), (false, 6)]), (true, 31, [(false, 19), (false, 12), (false, 0)]),
      (false, 34, [(false, 3)]), (true, 35, [(false, 24), (false, 15), (false, 9)]), (false, 38,
      [(false, 25), (false, 4), (false, 0), (false, 20)]), (true, 42, [(false, 12), (false, 0),
      (false, 25), (false, 6), (false, 0), (false, 0), (false, 13)]), (false, 49, [(false, 21),
      (false, 0), (false, 1), (false, 0), (false, 8)]), (true, 54, [(false, 18), (false, 1),
      (false, 0)]), (false, 57, [(false, 18), (false, 2), (false, 0), (false, 1), (false, 27),
      (false, 17), (false, 0), (false, 0)]), (true, 65, [(false, 5), (false, 5)])]
  have hall_segs : @List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih =>
      sieve45CheckM1Tree 67 47 27 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) segs =
      true := by decide +kernel
  have hcov_segs : (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
      Bool) (fun pos => Nat.beq pos 67) (fun s _ ih pos => Nat.beq pos s.2.1 && ih (s.2.1 +
      sieve45YTreeLen s.2.2)) segs) 0 = true := by decide +kernel
  have hfind_seg : ∀ (xs : List (Bool × ℕ × Sieve45YTree)) (pos : ℕ),
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => ℕ →
        Bool) (fun p0 => Nat.beq p0 67) (fun s _ ih p0 => Nat.beq p0 s.2.1 && ih (s.2.1 +
        sieve45YTreeLen s.2.2)) xs) pos = true →
      (@List.rec (Bool × ℕ × Sieve45YTree) (fun _ => Bool) true (fun s _ ih => sieve45CheckM1Tree 67
        47 27 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 && ih) xs) = true →
      pos ≤ x.val → x.val < 67 →
      ∃ s : Bool × ℕ × Sieve45YTree, s.2.1 ≤ x.val ∧ x.val < s.2.1 + sieve45YTreeLen s.2.2 ∧
        sieve45CheckM1Tree 67 47 27 s.1 (if s.1 then bst else bstDgs) s.2.1 s.2.2 = true := by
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
  rcases hComb.2.2.2.2.2.2.2.2.2 67 47 27 h2 valid toJ hM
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
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 67 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 67 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
