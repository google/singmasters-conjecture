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
# Mordell–Weil Sieve Stage 1 Batch0 (Pillar 6)

Proves `sieve45_stage1_batch_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch0`). -/
theorem sieve45_stage1_batch_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 ((((3
      : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ)).toNat) = true ∧
    Nat.testBit 0xe735ed67e759b7 ((((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 +
      m 3) % (56 : ℤ)).toNat) = true ∧
    Nat.testBit 0x12f34 ((((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (18 : ℤ)).toNat) = true ∧
    Nat.testBit 0x132 (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) = true :=
  by
  have hp_193 : Nat.testBit
      0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 ((((3 : ℤ) *
      m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 193 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 193) ≠ 0 := by decide
    have h2 : (2 : ZMod 193) ≠ 0 := by decide
    have : Fact (Nat.Prime 193) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 193) ≠ 0) := ⟨h5⟩
    rcases hgp 193 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 193 := x.val_lt
    rcases hArith 193 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 193 h2 0
    set P1 := sieve45BasisModP 193 h2 1
    set P2 := sieve45BasisModP 193 h2 2
    set P3 := sieve45BasisModP 193 h2 3
    have hkr_0 : sieve45LinComb 193 (137) (548) (137) (1233) = s45Zero := by decide +kernel
    have hk0 : (137 : ℤ) • P0 + (548 : ℤ) • P1 + (137 : ℤ) • P2 + (1233 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 193 h2 valid toJ hM (137) (548) (137) (1233)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 193 (0) (685) (0) (1507) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (685 : ℤ) • P1 + (0 : ℤ) • P2 + (1507 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 193 h2 valid toJ hM (0) (685) (0) (1507)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 193 (0) (0) (274) (137) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (274 : ℤ) • P2 + (137 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 193 h2 valid toJ hM (0) (0) (274) (137)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 193 (0) (0) (0) (4110) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4110 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 193 h2 valid toJ hM (0) (0) (0) (4110)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 193 (0) (274) (137) (685) = s45Deg2 112 19 74 183 := by
      decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 193 h2 valid toJ hM (0) (274) (137) (685)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 112 19 74 183) := hdg_0.1
    set g0 : J45 (ZMod 193) := toJ (s45Deg2 112 19 74 183)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (274 : ℤ) • P1 + (137 : ℤ) • P2 + (685 : ℤ) • P3 := hdg_0.2
    have hord0 : (300 : ℤ) • g0 = 0 := by
      have hlin : (300 : ℤ) • g0 = (0 : ℤ) • ((137 : ℤ) • P0 + (548 : ℤ) • P1 + (137 : ℤ) • P2 +
          (1233 : ℤ) • P3) + (120 : ℤ) • ((0 : ℤ) • P0 + (685 : ℤ) • P1 + (0 : ℤ) • P2 +
          (1507 : ℤ) • P3) + (150 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (274 : ℤ) • P2 +
          (137 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (4110 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (300 : ℤ)).toNat
    have ha0_lt : a0 < 300 := by
      have hnn : 0 ≤ ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (300 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ) <
          (300 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) • g0 =
        (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (300 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (300 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 +
          (10 : ℤ) * m 3) (300 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (300 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (137 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (137 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) • g0) +
          ((m 0) • ((137 : ℤ) • P0 + (548 : ℤ) • P1 + (137 : ℤ) • P2 + (1233 : ℤ) • P3) +
          ((-2 : ℤ) * m 0 + (-111 : ℤ) * m 1 + (-118 : ℤ) * m 2 + (-4 : ℤ) * m 3) • ((0 : ℤ) • P0 +
          (685 : ℤ) • P1 + (0 : ℤ) • P2 + (1507 : ℤ) • P3) + ((-2 : ℤ) * m 0 + (-139 : ℤ) * m 1 +
          (-147 : ℤ) * m 2 + (-5 : ℤ) * m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (274 : ℤ) • P2 +
          (137 : ℤ) • P3) + (-m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (4110 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 193 (sieve45Nsmul 193 150 (s45Deg2 112 19 74 183)) &&
        !(sieve45DivEq (sieve45Nsmul 193 150 (s45Deg2 112 19 74 183)) s45Zero)) = true := by
          decide +kernel
    have hnz_q2 : (150 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 193 (sieve45Nsmul 193 150 (s45Deg2 112 19 74 183)) hnz_q2_chk.1
      rcases hComb.2.2.1 193 h2 valid toJ hM 150
          (by decide) (s45Deg2 112 19 74 183) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 193 150 (s45Deg2 112 19 74 183)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 193 150 (s45Deg2 112 19 74 183)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q3_chk : (sieve45DivCanonical 193 (sieve45Nsmul 193 100 (s45Deg2 112 19 74 183)) &&
        !(sieve45DivEq (sieve45Nsmul 193 100 (s45Deg2 112 19 74 183)) s45Zero)) = true := by
          decide +kernel
    have hnz_q3 : (100 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 193 (sieve45Nsmul 193 100 (s45Deg2 112 19 74 183)) hnz_q3_chk.1
      rcases hComb.2.2.1 193 h2 valid toJ hM 100
          (by decide) (s45Deg2 112 19 74 183) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 193 100 (s45Deg2 112 19 74 183)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 193 100 (s45Deg2 112 19 74 183)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hnz_q5_chk : (sieve45DivCanonical 193 (sieve45Nsmul 193 60 (s45Deg2 112 19 74 183)) &&
        !(sieve45DivEq (sieve45Nsmul 193 60 (s45Deg2 112 19 74 183)) s45Zero)) = true := by
          decide +kernel
    have hnz_q5 : (60 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
      have hne := hComb.2.1 193 (sieve45Nsmul 193 60 (s45Deg2 112 19 74 183)) hnz_q5_chk.1
      rcases hComb.2.2.1 193 h2 valid toJ hM 60
          (by decide) (s45Deg2 112 19 74 183) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 193 60 (s45Deg2 112 19 74 183)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 193 60 (s45Deg2 112 19 74 183)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 300 → q = 2 ∨ q = 3 ∨ q = 5 := by
      intro q hqp hqd
      have hle : q ≤ 300 := Nat.le_of_dvd (by omega) hqd
      have hprod : 300 = 2 * 2 * 3 * 5 * 5 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
      · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
        omega
      · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
        omega
    have hker : ∀ d0 : ℕ, d0 < 300 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 300 / Nat.gcd d0 300
      have hg_dvd : Nat.gcd d0 300 ∣ 300 := Nat.gcd_dvd_right d0 300
      have hg_lt : Nat.gcd d0 300 < 300 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                300) hd0))
      have ho_mul : o0 * Nat.gcd d0 300 = 300 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 300 := dvd_trans hqd ⟨Nat.gcd d0 300, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 300 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 300 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 300 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 300) * k := by rw [hqt]; ring
          _ = 300 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (300 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 300) o0 := by
            have hpos : 0 < Nat.gcd d0 300 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 300) := by
            have hpos : 0 < Nat.gcd d0 300 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 300 * (t * (d0 / Nat.gcd d0 300)) = Nat.gcd d0 300 * (o0 * k) := by
              calc Nat.gcd d0 300 * (t * (d0 / Nat.gcd d0 300)) =
                  t * (Nat.gcd d0 300 * (d0 / Nat.gcd d0 300)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 300)]
                _ = 300 * k := hk
                _ = (o0 * Nat.gcd d0 300) * k := by rw [ho_mul]
                _ = Nat.gcd d0 300 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 300
      have hr0_lt : r0 < 300 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 300
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((300 * ((t * d0) / 300) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((300 * ((t * d0) / 300) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (300 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 300 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 300
        have h1 : q * (t * d0) = 300 * (q * ((t * d0) / 300)) + q * r0 := by
          calc q * (t * d0) = q * (300 * ((t * d0) / 300) + r0) := by conv_lhs => rw [← hdiv]
            _ = 300 * (q * ((t * d0) / 300)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 300), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl | rfl
      · have hdvd_sq : 150 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 150 = 300 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (150 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((300 : ℤ) • g0) +
              (150 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (150 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 150)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (150 : ℤ) = (300 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (300 : ℤ) + (150 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (150 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (150 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (150 : ℤ)) + (150 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (300 : ℤ) + (150 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 100 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 100 = 300 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (100 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((300 : ℤ) • g0) +
              (100 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (100 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 100)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (100 : ℤ) = (300 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (300 : ℤ) + (100 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (100 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (100 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (100 : ℤ)) + (100 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (300 : ℤ) + (100 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
      · have hdvd_sq : 60 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 5) (by rw [show 5 * 60 = 300 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 5 := by omega
        have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (60 : ℤ) • g0 = 0 := by
          have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((300 : ℤ) • g0) +
              (60 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (60 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 60)
            have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (5 : ℤ) * (60 : ℤ) = (300 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (300 : ℤ) + (60 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (60 : ℤ) := by rw [hrc]; ring
                _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (60 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (60 : ℤ)) + (60 : ℤ) := by ring
                _ = (((k * c) / 5 : ℕ) : ℤ) * (300 : ℤ) + (60 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q5 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 300 → v0 < 300 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (300 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (300 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (300 : ℤ) < (300 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 300 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (300 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (300 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (300 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (300 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 193 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 193 a2 b2 w
          match Nat.beq r.1 193 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 193 a2 b2 w).1 193 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 193 a2 b2 w).1 ≠ 193 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 193 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 193)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 193 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 112 19 74 183, 0), (s45Deg2 114 28 48 178,
        0), (s45Deg2 173 85 167 115, 146), (s45Deg2 42 189 66 61, 188), (s45Deg2 103 20 71 97, 24),
        (s45Deg2 146 164 151 21, 97), (s45Deg2 127 128 40 118, 156), (s45Deg2 136 145 65 107, 131),
        (s45Deg2 60 162 19 141, 191), (s45Deg2 75 182 177 97, 101), (s45Deg2 78 121 124 174, 62),
        (s45Deg2 35 39 38 71, 104), (s45Deg2 71 2 46 84, 11), (s45Deg2 141 19 93 179, 121),
        (s45Deg2 92 47 56 187, 169), (s45Deg2 72 84 35 26, 4), (s45Deg2 17 173 16 36, 133)]
    have hbaby_chk : chkChain (s45Deg2 112 19 74 183) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 18 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have :=
            hchkChain (s45Deg2 112 19 74 183) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 193 (s45Deg2 25 24 163 168) && sieve45DivEq (stepAdd
        (getBaby 17) (s45Deg2 112 19 74 183) 55) (s45Deg2 25 24 163 168)) = true := by
          decide +kernel
    have hstepB_ok : valid (s45Deg2 25 24 163 168) ∧ toJ (s45Deg2 25 24 163 168) = (18 : ℤ) • g0 :=
        by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 17) (s45Deg2 112 19 74 183) 55 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 193 _ hstepB_chk.1
      rcases hgetBaby 17 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 17) (s45Deg2 112 19 74 183) 55 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 25 24 163 168, 0), (s45Deg2 97 92 163 152,
        0), (s45Deg2 90 107 18 114, 153), (s45Deg2 150 130 66 142, 111), (s45Deg2 116 77 64 32,
        167), (s45Deg2 30 144 164 153, 132), (s45Deg2 7 6 90 95, 0), (s45Deg2 169 149 104 102, 0),
        (s45Deg2 151 52 54 119, 178), (s45Deg2 176 162 91 102, 74), (s45Deg2 13 30 62 184, 4),
        (s45Deg2 155 36 138 185, 4), (s45Deg2 45 144 15 11, 136), (s45Deg2 53 114 86 80, 87),
        (s45Deg2 131 29 58 146, 48), (s45Deg2 35 39 155 122, 138)]
    have hgiant_chk : chkChain (s45Deg2 25 24 163 168) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 17 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((18 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((18 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 25 24 163 168) ((18 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail
            s45Zero 0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 726210183 (BinaryTree.node 399514645 (BinaryTree.node 156663844
        (BinaryTree.node 99682250 (BinaryTree.node 91284886 (BinaryTree.node 36802046
        (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 48283868
        (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 98875101 (BinaryTree.node 96909794
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 123772862
        (BinaryTree.node 111986693 (BinaryTree.node 104412756 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 142105797 (BinaryTree.node 135079843 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node 287881912 (BinaryTree.node 213146049
        (BinaryTree.node 195591824 (BinaryTree.node 159043154 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 208024048 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 233116098
        (BinaryTree.node 217787502 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
        (BinaryTree.node 338749667 (BinaryTree.node 320805253 (BinaryTree.node 295923910
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 378564395
        (BinaryTree.node 371435020 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
        (BinaryTree.node 605631949 (BinaryTree.node 528579294 (BinaryTree.node 476211422
        (BinaryTree.node 467557721 (BinaryTree.node 444261518 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 474914930 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 501873232
        (BinaryTree.node 493935896 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
        (BinaryTree.node 561768748 (BinaryTree.node 546716586 (BinaryTree.node 533115389
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 581474998
        (BinaryTree.node 563825788 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
        (BinaryTree.node 690817907 (BinaryTree.node 668548731 (BinaryTree.node 620897495
        (BinaryTree.node 610527888 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 688765802 (BinaryTree.node 668576547 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 704004053 (BinaryTree.node 700024421 (BinaryTree.node
        694735063 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 716066546
        (BinaryTree.node 706049338 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
        (BinaryTree.node 1026412408 (BinaryTree.node 864077073 (BinaryTree.node 833015966
        (BinaryTree.node 820280971 (BinaryTree.node 784257224 (BinaryTree.node 773916387
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 813312774 (BinaryTree.nil)
        (BinaryTree.nil))) (BinaryTree.node 830975616 (BinaryTree.node 829292557 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node 860064406 (BinaryTree.node 851815433
        (BinaryTree.node 848060996 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 861746135 (BinaryTree.node 861651569 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)))) (BinaryTree.node 927210381 (BinaryTree.node 903012858 (BinaryTree.node
        892913234 (BinaryTree.node 866204230 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 919891484 (BinaryTree.node 918580546 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 1014433344 (BinaryTree.node 995275151 (BinaryTree.node
        950549926 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1023367018
        (BinaryTree.node 1020340025 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))
        (BinaryTree.node 1255575475 (BinaryTree.node 1186778772 (BinaryTree.node 1106912924
        (BinaryTree.node 1090476690 (BinaryTree.node 1056016411 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 1098863354 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1177955227
        (BinaryTree.node 1160911952 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))
        (BinaryTree.node 1227227952 (BinaryTree.node 1199228880 (BinaryTree.node 1194305841
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1252647483
        (BinaryTree.node 1238151310 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))
        (BinaryTree.node 1303516342 (BinaryTree.node 1295077158 (BinaryTree.node 1290346418
        (BinaryTree.node 1271042062 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 1297892052 (BinaryTree.node 1295908965 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil))) (BinaryTree.node 1351558432 (BinaryTree.node 1346486016 (BinaryTree.node
        1343386165 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 1384782516
        (BinaryTree.node 1357949578 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (726210183, 255,
        56) (BinaryTree.node (399514645, 56, 38) (BinaryTree.node (156663844, 6,
        0) (BinaryTree.node (99682250, 22, 76) (BinaryTree.node (91284886, 25,
        185) (BinaryTree.node (36802046, 259, 137) (BinaryTree.node (0, 0,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (48283868, 285,
        39) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (98875101, 263,
        72) (BinaryTree.node (96909794, 58,
        149) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (123772862,
        231, 58) (BinaryTree.node (111986693, 27, 105) (BinaryTree.node (104412756, 286,
        121) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (142105797, 241,
        49) (BinaryTree.node (135079843, 95,
        123) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (287881912,
        21, 16) (BinaryTree.node (213146049, 249, 49) (BinaryTree.node (195591824, 153,
        149) (BinaryTree.node (159043154, 240,
        19) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (208024048, 23,
        175) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (233116098, 161,
        162) (BinaryTree.node (217787502, 262,
        156) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (338749667,
        212, 81) (BinaryTree.node (320805253, 140, 77) (BinaryTree.node (295923910, 264,
        142) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (378564395, 86,
        64) (BinaryTree.node (371435020, 228,
        94) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (605631949,
        13, 0) (BinaryTree.node (528579294, 101, 7) (BinaryTree.node (476211422, 89,
        183) (BinaryTree.node (467557721, 188, 141) (BinaryTree.node (444261518, 76,
        140) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (474914930, 281,
        69) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (501873232, 261,
        144) (BinaryTree.node (493935896, 186,
        35) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (561768748, 297,
        103) (BinaryTree.node (546716586, 73, 56) (BinaryTree.node (533115389, 109,
        111) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (581474998, 271,
        142) (BinaryTree.node (563825788, 269,
        175) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (690817907,
        290, 145) (BinaryTree.node (668548731, 45, 42) (BinaryTree.node (620897495, 100,
        33) (BinaryTree.node (610527888, 172,
        144) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (688765802, 91,
        43) (BinaryTree.node (668576547, 105,
        48) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (704004053, 10,
        0) (BinaryTree.node (700024421, 5, 0) (BinaryTree.node (694735063, 295,
        74) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (716066546, 145,
        136) (BinaryTree.node (706049338, 209,
        148) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))))) (BinaryTree.node (1026412408,
        181, 169) (BinaryTree.node (864077073, 202, 93) (BinaryTree.node (833015966, 3,
        0) (BinaryTree.node (820280971, 54, 0) (BinaryTree.node (784257224, 128,
        6) (BinaryTree.node (773916387, 200,
        164) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (813312774, 29,
        32) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (830975616, 31,
        135) (BinaryTree.node (829292557, 260,
        98) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (860064406, 62,
        69) (BinaryTree.node (851815433, 125, 120) (BinaryTree.node (848060996, 227,
        150) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (861746135, 78,
        161) (BinaryTree.node (861651569, 191,
        88) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (927210381,
        112, 54) (BinaryTree.node (903012858, 116, 15) (BinaryTree.node (892913234, 39,
        188) (BinaryTree.node (866204230, 199,
        8) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (919891484, 19,
        92) (BinaryTree.node (918580546, 211,
        106) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1014433344, 9,
        0) (BinaryTree.node (995275151, 244, 2) (BinaryTree.node (950549926, 224,
        40) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1023367018, 72,
        0) (BinaryTree.node (1020340025, 64,
        163) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))) (BinaryTree.node (1255575475,
        11, 0) (BinaryTree.node (1186778772, 277, 89) (BinaryTree.node (1106912924, 279,
        38) (BinaryTree.node (1090476690, 63, 140) (BinaryTree.node (1056016411, 88,
        22) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1098863354, 36,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1177955227, 55,
        122) (BinaryTree.node (1160911952, 107,
        25) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1227227952, 34,
        122) (BinaryTree.node (1199228880, 147, 32) (BinaryTree.node (1194305841, 201,
        20) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1252647483, 59,
        166) (BinaryTree.node (1238151310, 294,
        4) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)))) (BinaryTree.node (1303516342,
        275, 74) (BinaryTree.node (1295077158, 278, 154) (BinaryTree.node (1290346418, 14,
        0) (BinaryTree.node (1271042062, 69,
        120) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1297892052,
        242, 14) (BinaryTree.node (1295908965, 37,
        61) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))) (BinaryTree.node (1351558432, 68,
        65) (BinaryTree.node (1346486016, 15, 0) (BinaryTree.node (1343386165, 254,
        106) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1384782516, 71,
        79) (BinaryTree.node (1357949578, 41,
        137) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 18)) (getBaby (c0 % 18)) w0
            Nat.beq pk pk' && Nat.blt c0 300 && Nat.testBit
              0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 c0 &&
              sieve45DivCanonical 193 dc && Nat.beq (sieve45DivPack 193 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 <
          300 ∧ Nat.testBit
          0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 193 dc = pk := by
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
            have hc0_lt : c0 < 300 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 18 < 17 := by omega
            have hb_lt : c0 % 18 < 18 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 18) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 18) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 193 _ hchk.1.1.1.2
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
    have hyt_0 : sieve45CheckM1Tree 193 137 116 true bst 0 ([(true,
        0x5500000027002e000f002000000000005200400000005e0019000500050005), (true,
        0x70016005c002e00000000004000000000003e000900000000002500000000), (true,
        0x3e00000000000000000000000000480000005c0000002b004f0018005e0000), (true,
        0x900000032000000210000003a004f0000001b000f00550000004e0008005e)]) = true := by
          decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x5500000027002e000f002000000000005200400000005e0019000500050005), (true,
        0x70016005c002e00000000004000000000003e000900000000002500000000), (true,
        0x3e00000000000000000000000000480000005c0000002b004f0018005e0000), (true,
        0x900000032000000210000003a004f0000001b000f00550000004e0008005e)]) = 64 := by decide
    have hyt_1 : sieve45CheckM1Tree 193 137 116 true bst 64 ([(true,
        0xf00000000000000270000000000220036000f00460000003700000018), (true,
        0x20000000000420000000000390000004d0041001a0036000000000000), (true,
        0x5c0000000000000000000000000042003e0000000000100019000000000058), (true,
        0xc0013002500000000001c00000000001c004e000000250000004a004b)]) = true := by decide +kernel
    have hytlen_1 : sieve45YTreeLen ([(true,
        0xf00000000000000270000000000220036000f00460000003700000018), (true,
        0x20000000000420000000000390000004d0041001a0036000000000000), (true,
        0x5c0000000000000000000000000042003e0000000000100019000000000058), (true,
        0xc0013002500000000001c00000000001c004e000000250000004a004b)]) = 64 := by decide
    have hyt_2 : sieve45CheckM1Tree 193 137 116 true bst 128 ([(true,
        0x490000002500260015000000000023000000000020000e00520000002e), (true,
        0x12005100000000000000000000000000000000004300000033004c), (true,
        0xf0022000000520000004b004d003b00000000000000000060000100420033), (true,
        0x5000200330000003b0009002900480032002500000000005c00000048005b)]) = true := by
          decide +kernel
    have hytlen_2 : sieve45YTreeLen ([(true,
        0x490000002500260015000000000023000000000020000e00520000002e), (true,
        0x12005100000000000000000000000000000000004300000033004c), (true,
        0xf0022000000520000004b004d003b00000000000000000060000100420033), (true,
        0x5000200330000003b0009002900480032002500000000005c00000048005b)]) = 64 := by decide
    have hyt_3 : sieve45CheckM1Tree 193 137 116 true bst 192 ([(false, 5)]) = true := by
      decide +kernel
    have hytlen_3 : sieve45YTreeLen ([(false, 5)]) = 1 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (137 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 193 d) = true := by
      by_cases hxc_0 : x.val < 64
      · exact hComb.2.2.2.2.2.2.2.2.2 193 137 116 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x5500000027002e000f002000000000005200400000005e0019000500050005), (true,
                      0x70016005c002e00000000004000000000003e000900000000002500000000), (true,
                      0x3e00000000000000000000000000480000005c0000002b004f0018005e0000), (true,
                      0x900000032000000210000003a004f0000001b000f00550000004e0008005e)]) hyt_0 x y W
                      hy hs (by omega) (by rw [hytlen_0]; omega) hW
      by_cases hxc_1 : x.val < 128
      · exact hComb.2.2.2.2.2.2.2.2.2 193 137 116 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 64 ([(true,
                      0xf00000000000000270000000000220036000f00460000003700000018), (true,
                      0x20000000000420000000000390000004d0041001a0036000000000000), (true,
                      0x5c0000000000000000000000000042003e0000000000100019000000000058), (true,
                      0xc0013002500000000001c00000000001c004e000000250000004a004b)]) hyt_1 x y W hy
                      hs (by omega) (by rw [hytlen_1]; omega) hW
      by_cases hxc_2 : x.val < 192
      · exact hComb.2.2.2.2.2.2.2.2.2 193 137 116 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 128 ([(true,
                      0x490000002500260015000000000023000000000020000e00520000002e), (true,
                      0x12005100000000000000000000000000000000004300000033004c), (true,
                      0xf0022000000520000004b004d003b00000000000000000060000100420033), (true,
                      0x5000200330000003b0009002900480032002500000000005c00000048005b)]) hyt_2 x y W
                      hy hs (by omega) (by rw [hytlen_2]; omega) hW
      exact hComb.2.2.2.2.2.2.2.2.2 193 137 116 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 192 ([(false, 5)]) hyt_3 x y W hy hs
                      (by omega) (by rw [hytlen_3]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 193 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 193 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  have hp_61 : Nat.testBit 0xe735ed67e759b7 ((((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 +
      m 3) % (56 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 61 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 61) ≠ 0 := by decide
    have h2 : (2 : ZMod 61) ≠ 0 := by decide
    have : Fact (Nat.Prime 61) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 61) ≠ 0) := ⟨h5⟩
    rcases hgp 61 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 61 := x.val_lt
    rcases hArith 61 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 61 h2 0
    set P1 := sieve45BasisModP 61 h2 1
    set P2 := sieve45BasisModP 61 h2 2
    set P3 := sieve45BasisModP 61 h2 3
    have hkr_0 : sieve45LinComb 61 (74) (0) (0) (3996) = s45Zero := by decide +kernel
    have hk0 : (74 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3996 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 61 h2 valid toJ hM (74) (0) (0) (3996)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 61 (0) (74) (0) (2812) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (74 : ℤ) • P1 + (0 : ℤ) • P2 + (2812 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 61 h2 valid toJ hM (0) (74) (0) (2812)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 61 (0) (0) (74) (3108) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (74 : ℤ) • P2 + (3108 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 61 h2 valid toJ hM (0) (0) (74) (3108)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 61 (0) (0) (0) (4144) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4144 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 61 h2 valid toJ hM (0) (0) (0) (4144)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 61 (0) (0) (0) (74) = s45Deg2 52 0 2 5 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 61 h2 valid toJ hM (0) (0) (0) (74)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 52 0 2 5) := hdg_0.1
    set g0 : J45 (ZMod 61) := toJ (s45Deg2 52 0 2 5)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (74 : ℤ) • P3 := hdg_0.2
    have hord0 : (56 : ℤ) • g0 = 0 := by
      have hlin : (56 : ℤ) • g0 = (0 : ℤ) • ((74 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (3996 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (74 : ℤ) • P1 + (0 : ℤ) • P2 +
          (2812 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (74 : ℤ) • P2 +
          (3108 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (4144 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ)).toNat
    have ha0_lt : a0 < 56 := by
      have hnn : 0 ≤ ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hlt : ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ) < (56 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 :=
        by
      have hnn : 0 ≤ ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ) :=
          Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 +
          m 3) (56 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (56 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (74 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (74 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) • g0) +
          ((m 0) • ((74 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3996 : ℤ) • P3) +
          (m 1) • ((0 : ℤ) • P0 + (74 : ℤ) • P1 + (0 : ℤ) • P2 + (2812 : ℤ) • P3) +
          (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (74 : ℤ) • P2 + (3108 : ℤ) • P3) + (-m 0 + -m 1 +
          -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (4144 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 61 (sieve45Nsmul 61 28 (s45Deg2 52 0 2 5)) &&
        !(sieve45DivEq (sieve45Nsmul 61 28 (s45Deg2 52 0 2 5)) s45Zero)) = true := by decide +kernel
    have hnz_q2 : (28 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 61 (sieve45Nsmul 61 28 (s45Deg2 52 0 2 5)) hnz_q2_chk.1
      rcases hComb.2.2.1 61 h2 valid toJ hM 28 (by decide) (s45Deg2 52 0 2 5) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 61 28 (s45Deg2 52 0 2 5)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 61 28 (s45Deg2 52 0 2 5)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q7_chk : (sieve45DivCanonical 61 (sieve45Nsmul 61 8 (s45Deg2 52 0 2 5)) &&
        !(sieve45DivEq (sieve45Nsmul 61 8 (s45Deg2 52 0 2 5)) s45Zero)) = true := by decide +kernel
    have hnz_q7 : (8 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q7_chk
      have hne := hComb.2.1 61 (sieve45Nsmul 61 8 (s45Deg2 52 0 2 5)) hnz_q7_chk.1
      rcases hComb.2.2.1 61 h2 valid toJ hM 8 (by decide) (s45Deg2 52 0 2 5) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 61 8 (s45Deg2 52 0 2 5)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 61 8 (s45Deg2 52 0 2 5)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q7_chk; cases hnz_q7_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 56 → q = 2 ∨ q = 7 := by
      intro q hqp hqd
      have hle : q ≤ 56 := Nat.le_of_dvd (by omega) hqd
      have hprod : 56 = 2 * 2 * 2 * 7 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with (((h0 | h1) | h2) | h3)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
      · have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
        omega
    have hker : ∀ d0 : ℕ, d0 < 56 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 56 / Nat.gcd d0 56
      have hg_dvd : Nat.gcd d0 56 ∣ 56 := Nat.gcd_dvd_right d0 56
      have hg_lt : Nat.gcd d0 56 < 56 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                56) hd0))
      have ho_mul : o0 * Nat.gcd d0 56 = 56 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 56 := dvd_trans hqd ⟨Nat.gcd d0 56, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 56 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 56 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 56 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 56) * k := by rw [hqt]; ring
          _ = 56 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (56 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 56) o0 := by
            have hpos : 0 < Nat.gcd d0 56 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 56) := by
            have hpos : 0 < Nat.gcd d0 56 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 56 * (t * (d0 / Nat.gcd d0 56)) = Nat.gcd d0 56 * (o0 * k) := by
              calc Nat.gcd d0 56 * (t * (d0 / Nat.gcd d0 56)) = t * (Nat.gcd d0 56 *
                  (d0 / Nat.gcd d0 56)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 56)]
                _ = 56 * k := hk
                _ = (o0 * Nat.gcd d0 56) * k := by rw [ho_mul]
                _ = Nat.gcd d0 56 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 56
      have hr0_lt : r0 < 56 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 56
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((56 * ((t * d0) / 56) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((56 * ((t * d0) / 56) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (56 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 56 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 56
        have h1 : q * (t * d0) = 56 * (q * ((t * d0) / 56)) + q * r0 := by
          calc q * (t * d0) = q * (56 * ((t * d0) / 56) + r0) := by conv_lhs => rw [← hdiv]
            _ = 56 * (q * ((t * d0) / 56)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 56), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl
      · have hdvd_sq : 28 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 28 = 56 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (28 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((56 : ℤ) • g0) +
              (28 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (28 : ℤ) := by
              exact_mod_cast (by linarith : r0 = c * 28)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (28 : ℤ) = (56 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (56 : ℤ) + (28 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (28 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (28 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (28 : ℤ)) + (28 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (56 : ℤ) + (28 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 8 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 7) (by rw [show 7 * 8 = 56 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 7 := by omega
        have hinv : ∀ u < 7, 0 < u → ∃ k < 7, (k * u) % 7 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (8 : ℤ) • g0 = 0 := by
          have hkm : k * c = 7 * ((k * c) / 7) + 1 := by linarith [Nat.div_add_mod (k * c) 7]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 7 : ℕ) : ℤ) • ((56 : ℤ) • g0) +
              (8 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (8 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 8)
            have hkmz : (k : ℤ) * (c : ℤ) = (7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (7 : ℤ) * (8 : ℤ) = (56 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 7 : ℕ) : ℤ) * (56 : ℤ) + (8 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (8 : ℤ) := by rw [hrc]; ring
                _ = ((7 : ℤ) * (((k * c) / 7 : ℕ) : ℤ) + 1) * (8 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 7 : ℕ) : ℤ) * ((7 : ℤ) * (8 : ℤ)) + (8 : ℤ) := by ring
                _ = (((k * c) / 7 : ℕ) : ℤ) * (56 : ℤ) + (8 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q7 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 56 → v0 < 56 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (56 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (56 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (56 : ℤ) < (56 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 56 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (56 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (56 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (56 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (56 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 61 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 61 a2 b2 w
          match Nat.beq r.1 61 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 61 a2 b2 w).1 61 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 61 a2 b2 w).1 ≠ 61 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 61 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 61)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 61 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 52 0 2 5, 0), (s45Deg2 14 10 45 23, 0),
        (s45Deg2 11 29 29 32, 11), (s45Deg2 39 7 14 40, 25), (s45Deg2 26 11 22 34, 13),
        (s45Deg2 23 37 34 22, 7), (s45Deg2 15 50 36 30, 46)]
    have hbaby_chk : chkChain (s45Deg2 52 0 2 5) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 8 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 52 0 2 5) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 61 (s45Deg2 20 50 31 37) && sieve45DivEq (stepAdd
        (getBaby 7) (s45Deg2 52 0 2 5) 15) (s45Deg2 20 50 31 37)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 20 50 31 37) ∧ toJ (s45Deg2 20 50 31 37) = (8 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 7) (s45Deg2 52 0 2 5) 15 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 61 _ hstepB_chk.1
      rcases hgetBaby 7 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 7) (s45Deg2 52 0 2 5) 15 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 20 50 31 37, 0), (s45Deg2 7 14 29 27, 0),
        (s45Deg2 26 37 41 34, 1), (s45Deg2 26 37 20 27, 40), (s45Deg2 7 14 32 34, 20),
        (s45Deg2 20 50 30 24, 39)]
    have hgiant_chk : chkChain (s45Deg2 20 50 31 37) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 7 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((8 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((8 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 20 50 31 37) ((8 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
            0 hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 7136223 (BinaryTree.node 4858665 (BinaryTree.node 1625018 (BinaryTree.node
        1146121 (BinaryTree.node 406218 (BinaryTree.node 0 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 1293170 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 3977289 (BinaryTree.node 2811144 (BinaryTree.node 2127967 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 4017632 (BinaryTree.nil)
        (BinaryTree.nil)))) (BinaryTree.node 6208912 (BinaryTree.node 5717796 (BinaryTree.node
        5565966 (BinaryTree.node 5392354 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil))
        (BinaryTree.node 5952011 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 6707023
        (BinaryTree.node 6240979 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 6950173
        (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node 9135522 (BinaryTree.node 8132517
        (BinaryTree.node 7841009 (BinaryTree.node 7803635 (BinaryTree.node 7662948 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 7875920 (BinaryTree.nil)
        (BinaryTree.nil))) (BinaryTree.node 8689160 (BinaryTree.node 8520440 (BinaryTree.node
        8367148 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 8958728
        (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 12460570 (BinaryTree.node 11272698
        (BinaryTree.node 10109497 (BinaryTree.node 10067978 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.nil)) (BinaryTree.node 11958849 (BinaryTree.nil) (BinaryTree.nil)))
        (BinaryTree.node 12934249 (BinaryTree.node 12548083 (BinaryTree.nil) (BinaryTree.nil))
        (BinaryTree.node 13675304 (BinaryTree.nil) (BinaryTree.nil)))))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (7136223, 49,
        39) (BinaryTree.node (4858665, 23, 55) (BinaryTree.node (1625018, 34,
        48) (BinaryTree.node (1146121, 1, 0) (BinaryTree.node (406218, 39, 32) (BinaryTree.node (0,
        0, 0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (1293170, 25,
        59) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (3977289, 35,
        38) (BinaryTree.node (2811144, 30, 21) (BinaryTree.node (2127967, 11,
        30) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (4017632, 18,
        30) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (6208912, 32,
        0) (BinaryTree.node (5717796, 42, 30) (BinaryTree.node (5565966, 48,
        0) (BinaryTree.node (5392354, 2,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (5952011, 44,
        53) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (6707023, 53,
        16) (BinaryTree.node (6240979, 16,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (6950173, 7,
        0) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (9135522, 4,
        0) (BinaryTree.node (8132517, 12, 4) (BinaryTree.node (7841009, 40,
        0) (BinaryTree.node (7803635, 5, 0) (BinaryTree.node (7662948, 29,
        2) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (7875920, 24,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (8689160, 54,
        60) (BinaryTree.node (8520440, 8, 0) (BinaryTree.node (8367148, 14,
        28) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (8958728, 50,
        5) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (12460570, 22,
        36) (BinaryTree.node (11272698, 26, 47) (BinaryTree.node (10109497, 21,
        39) (BinaryTree.node (10067978, 38,
        26) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (11958849, 45,
        13) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (12934249, 55,
        57) (BinaryTree.node (12548083, 37,
        42) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (13675304, 17,
        50) (BinaryTree.nil) (BinaryTree.nil)))))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 8)) (getBaby (c0 % 8)) w0
            Nat.beq pk pk' && Nat.blt c0 56 && Nat.testBit 0xe735ed67e759b7 c0 &&
              sieve45DivCanonical 61 dc && Nat.beq (sieve45DivPack 61 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 56 ∧ Nat.testBit 0xe735ed67e759b7 c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 61 dc = pk := by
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
            have hc0_lt : c0 < 56 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 8 < 7 := by omega
            have hb_lt : c0 % 8 < 8 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 8) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 8) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 61 _ hchk.1.1.1.2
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
    have hyt_0 : sieve45CheckM1Tree 61 74 49 true bst 0 ([(true,
        0xb00000000000e0000000000170000001e0015000000000019000500050005), (true,
        0x1b0003000d00000016000b0007000000000000000c0000000d00000000), (true,
        0xa000800120000000a00000019000100000000001800080017), (false, 0), (false, 0), (false, 0),
        (false, 25), (false, 3), (false, 0), (false, 2), (false, 6), (false, 28), (false, 0),
        (false, 0), (false, 5), (false, 5)]) = true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0xb00000000000e0000000000170000001e0015000000000019000500050005), (true,
        0x1b0003000d00000016000b0007000000000000000c0000000d00000000), (true,
        0xa000800120000000a00000019000100000000001800080017), (false, 0), (false, 0), (false, 0),
        (false, 25), (false, 3), (false, 0), (false, 2), (false, 6), (false, 28), (false, 0),
        (false, 0), (false, 5), (false, 5)]) = 61 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (74 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 61 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 61 74 49 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0xb00000000000e0000000000170000001e0015000000000019000500050005), (true,
                      0x1b0003000d00000016000b0007000000000000000c0000000d00000000), (true,
                      0xa000800120000000a00000019000100000000001800080017), (false, 0), (false, 0),
                      (false, 0), (false, 25), (false, 3), (false, 0), (false, 2), (false, 6),
                      (false, 28), (false, 0), (false, 0), (false, 5), (false,
                      5)]) hyt_0 x y W hy hs (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 61 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 61 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  have hp_17 : Nat.testBit 0x12f34 ((((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (18 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 17 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 17) ≠ 0 := by decide
    have h2 : (2 : ZMod 17) ≠ 0 := by decide
    have : Fact (Nat.Prime 17) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 17) ≠ 0) := ⟨h5⟩
    rcases hgp 17 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 17 := x.val_lt
    rcases hArith 17 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 17 h2 0
    set P1 := sieve45BasisModP 17 h2 1
    set P2 := sieve45BasisModP 17 h2 2
    set P3 := sieve45BasisModP 17 h2 3
    have hkr_0 : sieve45LinComb 17 (38) (0) (0) (0) = s45Zero := by decide +kernel
    have hk0 : (38 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (0 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 17 h2 valid toJ hM (38) (0) (0) (0)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 17 (0) (19) (0) (133) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (19 : ℤ) • P1 + (0 : ℤ) • P2 + (133 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 17 h2 valid toJ hM (0) (19) (0) (133)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 17 (0) (0) (19) (152) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (19 : ℤ) • P2 + (152 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 17 h2 valid toJ hM (0) (0) (19) (152)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 17 (0) (0) (0) (171) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (171 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 17 h2 valid toJ hM (0) (0) (0) (171)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 17 (19) (0) (0) (19) = s45Deg2 14 3 0 8 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 17 h2 valid toJ hM (19) (0) (0) (19)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 14 3 0 8) := hdg_0.1
    set g0 : J45 (ZMod 17) := toJ (s45Deg2 14 3 0 8)
    have hg0_eq : g0 = (19 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (19 : ℤ) • P3 := hdg_0.2
    have hord0 : (18 : ℤ) • g0 = 0 := by
      have hlin : (18 : ℤ) • g0 = (9 : ℤ) • ((38 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (0 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (19 : ℤ) • P1 + (0 : ℤ) • P2 +
          (133 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (19 : ℤ) • P2 +
          (152 : ℤ) • P3) + (2 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (171 : ℤ) • P3) := by rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
        (10 : ℤ) * m 3) % (18 : ℤ)).toNat
    have ha0_lt : a0 < 18 := by
      have hnn : 0 ≤ ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (18 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) % (18 : ℤ) <
          (18 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) • g0 =
        (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (18 : ℤ) := Int.emod_nonneg _ (by omega)
      have hca : (a0 : ℤ) = ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (18 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
          (10 : ℤ) * m 3) (18 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (18 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (19 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (19 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          (((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) • g0) +
          (((-4 : ℤ) * m 0 + -m 1 + (-5 : ℤ) * m 2 + (-5 : ℤ) * m 3) • ((38 : ℤ) • P0 +
          (0 : ℤ) • P1 + (0 : ℤ) • P2 + (0 : ℤ) • P3) + (m 1) • ((0 : ℤ) • P0 + (19 : ℤ) • P1 +
          (0 : ℤ) • P2 + (133 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (19 : ℤ) • P2 +
          (152 : ℤ) • P3) + (-m 0 + -m 1 + (-2 : ℤ) * m 2 + -m 3) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 +
          (0 : ℤ) • P2 + (171 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q2_chk : (sieve45DivCanonical 17 (sieve45Nsmul 17 9 (s45Deg2 14 3 0 8)) &&
        !(sieve45DivEq (sieve45Nsmul 17 9 (s45Deg2 14 3 0 8)) s45Zero)) = true := by decide +kernel
    have hnz_q2 : (9 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
      have hne := hComb.2.1 17 (sieve45Nsmul 17 9 (s45Deg2 14 3 0 8)) hnz_q2_chk.1
      rcases hComb.2.2.1 17 h2 valid toJ hM 9 (by decide) (s45Deg2 14 3 0 8) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 17 9 (s45Deg2 14 3 0 8)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 17 9 (s45Deg2 14 3 0 8)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
    have hnz_q3_chk : (sieve45DivCanonical 17 (sieve45Nsmul 17 6 (s45Deg2 14 3 0 8)) &&
        !(sieve45DivEq (sieve45Nsmul 17 6 (s45Deg2 14 3 0 8)) s45Zero)) = true := by decide +kernel
    have hnz_q3 : (6 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 17 (sieve45Nsmul 17 6 (s45Deg2 14 3 0 8)) hnz_q3_chk.1
      rcases hComb.2.2.1 17 h2 valid toJ hM 6 (by decide) (s45Deg2 14 3 0 8) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 17 6 (s45Deg2 14 3 0 8)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 17 6 (s45Deg2 14 3 0 8)) s45Zero = true := by
        rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 18 → q = 2 ∨ q = 3 := by
      intro q hqp hqd
      have hle : q ≤ 18 := Nat.le_of_dvd (by omega) hqd
      have hprod : 18 = 2 * 3 * 3 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with ((h0 | h1) | h2)
      · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
        omega
    have hker : ∀ d0 : ℕ, d0 < 18 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 18 / Nat.gcd d0 18
      have hg_dvd : Nat.gcd d0 18 ∣ 18 := Nat.gcd_dvd_right d0 18
      have hg_lt : Nat.gcd d0 18 < 18 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0
                18) hd0))
      have ho_mul : o0 * Nat.gcd d0 18 = 18 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 18 := dvd_trans hqd ⟨Nat.gcd d0 18, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 18 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 18 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 18 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 18) * k := by rw [hqt]; ring
          _ = 18 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (18 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 18) o0 := by
            have hpos : 0 < Nat.gcd d0 18 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 18) := by
            have hpos : 0 < Nat.gcd d0 18 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 18 * (t * (d0 / Nat.gcd d0 18)) = Nat.gcd d0 18 * (o0 * k) := by
              calc Nat.gcd d0 18 * (t * (d0 / Nat.gcd d0 18)) = t * (Nat.gcd d0 18 *
                  (d0 / Nat.gcd d0 18)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 18)]
                _ = 18 * k := hk
                _ = (o0 * Nat.gcd d0 18) * k := by rw [ho_mul]
                _ = Nat.gcd d0 18 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 18
      have hr0_lt : r0 < 18 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 18
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((18 * ((t * d0) / 18) : ℕ) : ℤ) • g0 +
            (r0 : ℤ) • g0 := by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((18 * ((t * d0) / 18) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (18 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 18 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 18
        have h1 : q * (t * d0) = 18 * (q * ((t * d0) / 18)) + q * r0 := by
          calc q * (t * d0) = q * (18 * ((t * d0) / 18) + r0) := by conv_lhs => rw [← hdiv]
            _ = 18 * (q * ((t * d0) / 18)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 18), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl | rfl
      · have hdvd_sq : 9 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 2) (by rw [show 2 * 9 = 18 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 2 := by omega
        have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (9 : ℤ) • g0 = 0 := by
          have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((18 : ℤ) • g0) +
              (9 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (9 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 9)
            have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (2 : ℤ) * (9 : ℤ) = (18 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (18 : ℤ) + (9 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (9 : ℤ) := by rw [hrc]; ring
                _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (9 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (9 : ℤ)) + (9 : ℤ) := by ring
                _ = (((k * c) / 2 : ℕ) : ℤ) * (18 : ℤ) + (9 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q2 h1
      · have hdvd_sq : 6 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 6 = 18 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (6 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((18 : ℤ) • g0) +
              (6 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (6 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 6)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (6 : ℤ) = (18 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (18 : ℤ) + (6 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (6 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (6 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (6 : ℤ)) + (6 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (18 : ℤ) + (6 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 18 → v0 < 18 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (18 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (18 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (18 : ℤ) < (18 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 18 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (18 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (18 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (18 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (18 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 17 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 17 a2 b2 w
          match Nat.beq r.1 17 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 17 a2 b2 w).1 17 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 17 a2 b2 w).1 ≠ 17 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 17 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 17)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 17 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 14 3 0 8, 0), (s45Deg2 7 7 3 3, 0),
        (s45Deg2 9 7 11 11, 8), (s45Deg2 12 11 6 11, 5)]
    have hbaby_chk : chkChain (s45Deg2 14 3 0 8) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 5 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 14 3 0 8) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 17 (s45Deg2 9 6 3 6) && sieve45DivEq (stepAdd (getBaby 4)
        (s45Deg2 14 3 0 8) 1) (s45Deg2 9 6 3 6)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 9 6 3 6) ∧ toJ (s45Deg2 9 6 3 6) = (5 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 4) (s45Deg2 14 3 0 8) 1 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 17 _ hstepB_chk.1
      rcases hgetBaby 4 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 4) (s45Deg2 14 3 0 8) 1 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 9 6 3 6, 0), (s45Deg2 11 12 4 14, 0),
        (s45Deg2 9 7 6 6, 4)]
    have hgiant_chk : chkChain (s45Deg2 9 6 3 6) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 4 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((5 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((5 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 9 6 3 6) ((5 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero 0
            hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 46846 (BinaryTree.node 19001 (BinaryTree.node 16022 (BinaryTree.node 12
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 30746 (BinaryTree.nil)
        (BinaryTree.nil))) (BinaryTree.node 70443 (BinaryTree.node 58490 (BinaryTree.node 56266
        (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 73244 (BinaryTree.nil)
        (BinaryTree.nil)))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (46846, 11,
        13) (BinaryTree.node (19001, 8, 2) (BinaryTree.node (16022, 2, 0) (BinaryTree.node (12, 9,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (30746, 5,
        0) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (70443, 10,
        0) (BinaryTree.node (58490, 13, 4) (BinaryTree.node (56266, 4,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (73244, 16,
        15) (BinaryTree.nil) (BinaryTree.nil)))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 5)) (getBaby (c0 % 5)) w0
            Nat.beq pk pk' && Nat.blt c0 18 && Nat.testBit 0x12f34 c0 &&
              sieve45DivCanonical 17 dc && Nat.beq (sieve45DivPack 17 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 18 ∧ Nat.testBit 0x12f34 c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 17 dc = pk := by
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
            have hc0_lt : c0 < 18 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 5 < 4 := by omega
            have hb_lt : c0 % 5 < 5 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 5) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 5) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 17 _ hchk.1.1.1.2
            rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
            refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((5 * (c0 / 5) : ℕ) : ℤ) + ((c0 % 5 : ℕ) : ℤ) = (c0 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c0 5
            rw [hjd, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 17 19 7 true bst 0 ([(true,
        0x5000000000000000000000000000000030004000000020008000500050005), (false, 5)]) = true := by
          decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(true,
        0x5000000000000000000000000000000030004000000020008000500050005), (false, 5)]) = 17 := by
          decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (19 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 17 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 17 19 7 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(true,
                      0x5000000000000000000000000000000030004000000020008000500050005), (false,
                      5)]) hyt_0 x y W hy hs (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 17 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 17 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  have hp_3 : Nat.testBit 0x132 (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
      true := by
    have hp : Sieve45GoodPrime 3 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 3) ≠ 0 := by decide
    have h2 : (2 : ZMod 3) ≠ 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 3) ≠ 0) := ⟨h5⟩
    rcases hgp 3 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have hlo : 0 ≤ x.val := Nat.zero_le _
    have hhi : x.val < 3 := x.val_lt
    rcases hArith 3 hp h2 with ⟨valid, toJ, hM⟩
    set P0 := sieve45BasisModP 3 h2 0
    set P1 := sieve45BasisModP 3 h2 1
    set P2 := sieve45BasisModP 3 h2 2
    set P3 := sieve45BasisModP 3 h2 3
    have hkr_0 : sieve45LinComb 3 (6) (0) (0) (48) = s45Zero := by decide +kernel
    have hk0 : (6 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (48 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 3 h2 valid toJ hM (6) (0) (0) (48)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
      rw [hkr_0, hM.2.1] at h; exact h.2.symm
    have hkr_1 : sieve45LinComb 3 (0) (6) (0) (30) = s45Zero := by decide +kernel
    have hk1 : (0 : ℤ) • P0 + (6 : ℤ) • P1 + (0 : ℤ) • P2 + (30 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 3 h2 valid toJ hM (0) (6) (0) (30)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
      rw [hkr_1, hM.2.1] at h; exact h.2.symm
    have hkr_2 : sieve45LinComb 3 (0) (0) (6) (6) = s45Zero := by decide +kernel
    have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (6 : ℤ) • P2 + (6 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 3 h2 valid toJ hM (0) (0) (6) (6)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
      rw [hkr_2, hM.2.1] at h; exact h.2.symm
    have hkr_3 : sieve45LinComb 3 (0) (0) (0) (54) = s45Zero := by decide +kernel
    have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (54 : ℤ) • P3 = 0 := by
      have h := hComb.2.2.2.2.1 3 h2 valid toJ hM (0) (0) (0) (54)
          (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
      rw [hkr_3, hM.2.1] at h; exact h.2.symm
    have hdge_0 : sieve45LinComb 3 (0) (0) (0) (6) = s45Deg2 0 2 2 0 := by decide +kernel
    have hdg_0 := hComb.2.2.2.2.1 3 h2 valid toJ hM (0) (0) (0) (6)
        (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
    rw [hdge_0] at hdg_0
    have hvg0 : valid (s45Deg2 0 2 2 0) := hdg_0.1
    set g0 : J45 (ZMod 3) := toJ (s45Deg2 0 2 2 0)
    have hg0_eq : g0 = (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (6 : ℤ) • P3 := hdg_0.2
    have hord0 : (9 : ℤ) • g0 = 0 := by
      have hlin : (9 : ℤ) • g0 = (0 : ℤ) • ((6 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (48 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (6 : ℤ) • P1 + (0 : ℤ) • P2 + (30 : ℤ) • P3) +
          (0 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (6 : ℤ) • P2 + (6 : ℤ) • P3) +
          (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (54 : ℤ) • P3) := by
            rw [hg0_eq]; module
      rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
    set a0 : ℕ := ((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat
    have ha0_lt : a0 < 9 := by
      have hnn : 0 ≤ (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ) := Int.emod_nonneg _
          (by omega)
      have hlt : (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ) < (9 : ℤ) :=
          Int.emod_lt_of_pos _ (by omega)
      omega
    have ha0_smul : (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) • g0 = (a0 : ℤ) • g0 := by
      have hnn : 0 ≤ (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ) := Int.emod_nonneg _
          (by omega)
      have hca : (a0 : ℤ) = (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ) :=
          Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) (9 : ℤ)
      rw [← hdiv, add_zsmul, mul_comm (9 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
    have hphi_m : (6 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
      have h1 : (6 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
          ((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) • g0) + ((m 0) • ((6 : ℤ) • P0 +
          (0 : ℤ) • P1 + (0 : ℤ) • P2 + (48 : ℤ) • P3) + (m 1) • ((0 : ℤ) • P0 + (6 : ℤ) • P1 +
          (0 : ℤ) • P2 + (30 : ℤ) • P3) + (m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (6 : ℤ) • P2 +
          (6 : ℤ) • P3) + (-m 0 + -m 1 + -m 2) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
          (54 : ℤ) • P3)) := by
        rw [hg0_eq, ← natCast_zsmul]; module
      rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
    have hnz_q3_chk : (sieve45DivCanonical 3 (sieve45Nsmul 3 3 (s45Deg2 0 2 2 0)) && !(sieve45DivEq
        (sieve45Nsmul 3 3 (s45Deg2 0 2 2 0)) s45Zero)) = true := by decide +kernel
    have hnz_q3 : (3 : ℤ) • g0 ≠ 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
      have hne := hComb.2.1 3 (sieve45Nsmul 3 3 (s45Deg2 0 2 2 0)) hnz_q3_chk.1
      rcases hComb.2.2.1 3 h2 valid toJ hM 3 (by decide) (s45Deg2 0 2 2 0) hvg0 hne with ⟨hv, hj⟩
      intro h0; have hj0 : toJ (sieve45Nsmul 3 3 (s45Deg2 0 2 2 0)) = toJ s45Zero := by
        rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
      have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
      have h1 : sieve45DivEq (sieve45Nsmul 3 3 (s45Deg2 0 2 2 0)) s45Zero = true := by rw [heq]; rfl
      rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
    have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 9 → q = 3 := by
      intro q hqp hqd
      have hle : q ≤ 9 := Nat.le_of_dvd (by omega) hqd
      have hprod : 9 = 3 * 3 := by decide
      rw [hprod] at hqd
      simp only [hqp.dvd_mul] at hqd
      rcases hqd with (h0 | h1)
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
        omega
      · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
        omega
    have hker : ∀ d0 : ℕ, d0 < 9 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
      intro d0 hd0 h0; by_contra hne
      set o0 := 9 / Nat.gcd d0 9
      have hg_dvd : Nat.gcd d0 9 ∣ 9 := Nat.gcd_dvd_right d0 9
      have hg_lt : Nat.gcd d0 9 < 9 := lt_of_le_of_ne (Nat.le_of_dvd
          (by
              omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 9)
                hd0))
      have ho_mul : o0 * Nat.gcd d0 9 = 9 := Nat.div_mul_cancel hg_dvd
      have ho_gt1 : 1 < o0 := by nlinarith
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
      have hqs : q ∣ 9 := dvd_trans hqd ⟨Nat.gcd d0 9, ho_mul.symm⟩
      set t := o0 / q
      have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
      have hsdvd : 9 ∣ q * (t * d0) := by
        rcases Nat.gcd_dvd_left d0 9 with ⟨k, hk⟩
        exact ⟨k, by
            calc q * (t * d0) = (q * t) * (Nat.gcd d0 9 * k) := by (conv_lhs => rw [hk]); ring
          _ = (o0 * Nat.gcd d0 9) * k := by rw [hqt]; ring
          _ = 9 * k := by rw [ho_mul]⟩
      have hndvd : ¬ (9 ∣ t * d0) := by
        intro ⟨k, hk⟩
        have hdvd_o : o0 ∣ t := by
          have hcop : Nat.Coprime (d0 / Nat.gcd d0 9) o0 := by
            have hpos : 0 < Nat.gcd d0 9 := Nat.gcd_pos_of_pos_right d0 (by omega)
            simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
          have hm : o0 ∣ t * (d0 / Nat.gcd d0 9) := by
            have hpos : 0 < Nat.gcd d0 9 := Nat.gcd_pos_of_pos_right d0 (by omega)
            refine ⟨k, ?_⟩
            have h1 : Nat.gcd d0 9 * (t * (d0 / Nat.gcd d0 9)) = Nat.gcd d0 9 * (o0 * k) := by
              calc Nat.gcd d0 9 * (t * (d0 / Nat.gcd d0 9)) = t * (Nat.gcd d0 9 *
                  (d0 / Nat.gcd d0 9)) := by ring
                _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 9)]
                _ = 9 * k := hk
                _ = (o0 * Nat.gcd d0 9) * k := by rw [ho_mul]
                _ = Nat.gcd d0 9 * (o0 * k) := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos h1
          exact hcop.symm.dvd_of_dvd_mul_right hm
        have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
        have := hqp.two_le; nlinarith
      set r0 := (t * d0) % 9
      have hr0_lt : r0 < 9 := Nat.mod_lt _ (by omega)
      have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
      have hr0_zero : (r0 : ℤ) • g0 = 0 := by
        have hdiv := Nat.div_add_mod (t * d0) 9
        have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
        have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((9 * ((t * d0) / 9) : ℕ) : ℤ) • g0 + (r0 : ℤ) • g0 :=
            by
          have hcast : ((t * d0 : ℕ) : ℤ) = ((9 * ((t * d0) / 9) : ℕ) : ℤ) + (r0 : ℤ) := by
            exact_mod_cast hdiv.symm
          rw [hcast, add_zsmul]
        rw [hsp] at htd; push_cast at htd; rw [mul_comm (9 : ℤ), mul_zsmul, hord0, smul_zero,
            zero_add] at htd; exact htd
      have hqr0 : 9 ∣ q * r0 := by
        have hdiv := Nat.div_add_mod (t * d0) 9
        have h1 : q * (t * d0) = 9 * (q * ((t * d0) / 9)) + q * r0 := by
          calc q * (t * d0) = q * (9 * ((t * d0) / 9) + r0) := by conv_lhs => rw [← hdiv]
            _ = 9 * (q * ((t * d0) / 9)) + q * r0 := by ring
        exact (Nat.dvd_add_right ⟨q * ((t * d0) / 9), rfl⟩).mp (h1 ▸ hsdvd)
      rcases hq_fac q hqp hqs with rfl
      · have hdvd_sq : 3 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
          (by omega : 0 < 3) (by rw [show 3 * 3 = 9 by decide]; exact hqr0)
        rcases hdvd_sq with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        have hc_lt : c < 3 := by omega
        have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
        rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
        have h1 : (3 : ℤ) • g0 = 0 := by
          have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
          have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((9 : ℤ) • g0) +
              (3 : ℤ) • g0 := by
            have hrc : (r0 : ℤ) = (c : ℤ) * (3 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 3)
            have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
              exact_mod_cast hkm
            have hqs_eq : (3 : ℤ) * (3 : ℤ) = (9 : ℤ) := by decide
            have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (9 : ℤ) + (3 : ℤ) := by
              calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (3 : ℤ) := by rw [hrc]; ring
                _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (3 : ℤ) := by rw [hkmz]
                _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (3 : ℤ)) + (3 : ℤ) := by ring
                _ = (((k * c) / 3 : ℕ) : ℤ) * (9 : ℤ) + (3 : ℤ) := by rw [hqs_eq]
            rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
          rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
        exact hnz_q3 h1
    have hinj : ∀ u0 v0 : ℕ, u0 < 9 → v0 < 9 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
      intro u0 v0 hu hv heq
      set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (9 : ℤ)).toNat
      have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (9 : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (9 : ℤ) < (9 : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hd0_lt : d0 < 9 := by omega
      have hd0_z : (d0 : ℤ) • g0 = 0 := by
        have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (9 : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (9 : ℤ)
        have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
        rw [← hdiv, add_zsmul, mul_comm (9 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
            ← hca] at hsub; exact hsub
      have hd0_eq := hker d0 hd0_lt hd0_z
      have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (9 : ℤ) = 0 := by omega
      have hdvd := Int.dvd_of_emod_eq_zero hmod0
      rcases hdvd with ⟨k, hk⟩; omega
    let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
      match Nat.beq w 0 with
      | true => sieve45Add 3 a b
      | false =>
        match a, b with
        | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
          let r := sieve45HarleyWit 3 a2 b2 w
          match Nat.beq r.1 3 with | true => s45Invalid | false => s45Div2ToDiv r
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
        cases hrp : Nat.beq (sieve45HarleyWit 3 a2 b2 w).1 3 with
        | true => simp only [hrp] at hne; exact absurd rfl hne
        | false =>
          simp only [hrp] at hne ⊢
          have hnep : (sieve45HarleyWit 3 a2 b2 w).1 ≠ 3 := fun heq => by
              rw [heq, Nat.beq_refl] at hrp; cases hrp
          exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
    let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
      List.rec (fun _ => true) (fun hd _ ih cur =>
        let nxt := stepAdd cur step hd.2
        sieve45DivCanonical 3 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
    have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 3)), valid step → toJ step = g →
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
        have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 3 _ hchk.1.1
        rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
        rw [heq] at hvn hjn
        have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
          rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
        cases i with
        | zero => simpa using And.intro hvn hjn'
        | succ i' =>
          have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
    let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 0 2 2 0, 0), (s45Deg2 1 2 2 2, 0),
        (s45Deg2 2 0 0 1, 1)]
    have hbaby_chk : chkChain (s45Deg2 0 2 2 0) babyTail s45Zero = true := by decide +kernel
    let getBaby (i : Nat) : Sieve45Div := match i with
    | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
    have hgetBaby : ∀ i : ℕ, i < 4 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
      intro i hi; cases i with
      | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
      | succ j =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have := hchkChain (s45Deg2 0 2 2 0) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
            (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
        simpa only [getBaby, Nat.zero_add] using this
    have hstepB_chk : (sieve45DivCanonical 3 (s45Deg2 1 0 0 1) && sieve45DivEq (stepAdd (getBaby 3)
        (s45Deg2 0 2 2 0) 0) (s45Deg2 1 0 0 1)) = true := by decide +kernel
    have hstepB_ok : valid (s45Deg2 1 0 0 1) ∧ toJ (s45Deg2 1 0 0 1) = (4 : ℤ) • g0 := by
      simp only [Bool.and_eq_true] at hstepB_chk
      have heq := hComb.1 _ _ hstepB_chk.2
      have hne : stepAdd (getBaby 3) (s45Deg2 0 2 2 0) 0 ≠ s45Invalid := by
        rw [heq]; exact hComb.2.1 3 _ hstepB_chk.1
      rcases hgetBaby 3 (by omega) with ⟨hvb, hjb⟩
      rcases hstepAdd (getBaby 3) (s45Deg2 0 2 2 0) 0 hvb hvg0 hne with ⟨hv, hj⟩
      rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
    let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 1 0 0 1, 0), (s45Deg2 0 2 1 0, 0)]
    have hgiant_chk : chkChain (s45Deg2 1 0 0 1) giantTail s45Zero = true := by decide +kernel
    let getGiant (j : Nat) : Sieve45Div := match j with
    | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
    have hgetGiant : ∀ j : ℕ, j < 3 → valid (getGiant j) ∧ toJ (getGiant j) =
        ((4 * j : ℕ) : ℤ) • g0 := by
      intro j hj; cases j with
      | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
      | succ k =>
        have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((4 : ℤ) • g0) := by
          rw [hM.2.1, Nat.cast_zero, zero_zsmul]
        have h1 :=
            hchkChain (s45Deg2 1 0 0 1) ((4 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero 0
            hgiant_chk hM.1 h0z k
            (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
        refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
    let bst : Sieve45NatBST :=
        BinaryTree.node 38 (BinaryTree.node 34 (BinaryTree.node 25 (BinaryTree.nil)
        (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node 65 (BinaryTree.nil) (BinaryTree.nil))
    let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (38, 4, 0) (BinaryTree.node (34, 1,
        0) (BinaryTree.node (25, 8,
        0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.nil)) (BinaryTree.node (65, 5,
        0) (BinaryTree.nil) (BinaryTree.nil))
    let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
      @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
        (fun tw => match tw with | BinaryTree.nil => true | _ => false)
        (fun pk _ _ ihl ihr tw => match tw with
          | BinaryTree.node (pk', c0, w0) lw rw =>
            let dc := stepAdd (getGiant (c0 / 4)) (getBaby (c0 % 4)) w0
            Nat.beq pk pk' && Nat.blt c0 9 && Nat.testBit 0x132 c0 &&
              sieve45DivCanonical 3 dc && Nat.beq (sieve45DivPack 3 dc) pk && ihl lw && ihr rw
          | BinaryTree.nil => false) t
    have hbstW_ok : chkBST bst bstW = true := by decide +kernel
    have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
        ∃ c0 : ℕ, c0 < 9 ∧ Nat.testBit 0x132 c0 = true ∧
          ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 3 dc = pk := by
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
            have hc0_lt : c0 < 9 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
            have hg_lt : c0 / 4 < 3 := by omega
            have hb_lt : c0 % 4 < 4 := Nat.mod_lt _ (by omega)
            rcases hgetGiant (c0 / 4) hg_lt with ⟨hvg, hjg⟩
            rcases hgetBaby (c0 % 4) hb_lt with ⟨hvb, hjb⟩
            have hne := hComb.2.1 3 _ hchk.1.1.1.2
            rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
            refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
                (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
            have hcast : ((4 * (c0 / 4) : ℕ) : ℤ) + ((c0 % 4 : ℕ) : ℤ) = (c0 : ℤ) := by
              exact_mod_cast Nat.div_add_mod c0 4
            rw [hjd, hjg, hjb, ← add_zsmul, hcast]
          | false =>
            rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
            | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
            | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
    have hyt_0 : sieve45CheckM1Tree 3 6 2 true bst 0 ([(false, 1), (false, 1), (false, 1)]) =
        true := by decide +kernel
    have hytlen_0 : sieve45YTreeLen ([(false, 1), (false, 1), (false, 1)]) = 3 := by decide
    have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
        (6 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 3 d) = true := by
      exact hComb.2.2.2.2.2.2.2.2.2 3 6 2 h2 valid toJ hM
          (by
              decide)
                (by
                    decide) true bst 0 ([(false, 1), (false, 1), (false, 1)]) hyt_0 x y W hy hs
                      (by omega) (by rw [hytlen_0]; omega) hW
    rcases hx_res with ⟨d, hvd, hjd, hmem⟩
    rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 3 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
        hjdc, hpk⟩
    have hd_eq : dc = d :=
        hComb.2.2.2.2.2.2.2.2.1 3 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
    have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
    have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
    simpa [a0, ha0_eq] using hbit
  exact ⟨hp_193, hp_61, hp_17, hp_3⟩

end SingmastersConjecture
