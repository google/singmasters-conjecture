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
# Mordell–Weil Sieve Stage 1 Batch8 (Pillar 6)

Proves `sieve45_stage1_batch_8` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Batch8`). -/
theorem sieve45_stage1_batch_8 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
      0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 ((((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 + (18 : ℤ) * m 3) % (450 : ℤ)).toNat) = true :=
  by
  have hp : Sieve45GoodPrime 233 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
  have h5 : (5 : ZMod 233) ≠ 0 := by decide
  have h2 : (2 : ZMod 233) ≠ 0 := by decide
  have : Fact (Nat.Prime 233) := ⟨hp.1⟩
  have : Fact ((5 : ZMod 233) ≠ 0) := ⟨h5⟩
  rcases hgp 233 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
  have hlo : 0 ≤ x.val := Nat.zero_le _
  have hhi : x.val < 233 := x.val_lt
  rcases hArith 233 hp h2 with ⟨valid, toJ, hM⟩
  set P0 := sieve45BasisModP 233 h2 0
  set P1 := sieve45BasisModP 233 h2 1
  set P2 := sieve45BasisModP 233 h2 2
  set P3 := sieve45BasisModP 233 h2 3
  have hkr_0 : sieve45LinComb 233 (290) (0) (435) (3335) = s45Zero := by decide +kernel
  have hk0 : (290 : ℤ) • P0 + (0 : ℤ) • P1 + (435 : ℤ) • P2 + (3335 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 233 h2 valid toJ hM (290) (0) (435) (3335)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_0]; decide)
    rw [hkr_0, hM.2.1] at h; exact h.2.symm
  have hkr_1 : sieve45LinComb 233 (0) (145) (1160) (2175) = s45Zero := by decide +kernel
  have hk1 : (0 : ℤ) • P0 + (145 : ℤ) • P1 + (1160 : ℤ) • P2 + (2175 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 233 h2 valid toJ hM (0) (145) (1160) (2175)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_1]; decide)
    rw [hkr_1, hM.2.1] at h; exact h.2.symm
  have hkr_2 : sieve45LinComb 233 (0) (0) (1305) (2030) = s45Zero := by decide +kernel
  have hk2 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (1305 : ℤ) • P2 + (2030 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 233 h2 valid toJ hM (0) (0) (1305) (2030)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_2]; decide)
    rw [hkr_2, hM.2.1] at h; exact h.2.symm
  have hkr_3 : sieve45LinComb 233 (0) (0) (0) (3625) = s45Zero := by decide +kernel
  have hk3 : (0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3625 : ℤ) • P3 = 0 := by
    have h := hComb.2.2.2.2.1 233 h2 valid toJ hM (0) (0) (0) (3625)
        (by decide) (by decide) (by decide) (by decide) (by rw [hkr_3]; decide)
    rw [hkr_3, hM.2.1] at h; exact h.2.symm
  have hdge_0 : sieve45LinComb 233 (145) (0) (725) (2465) = s45Deg2 104 192 203 203 := by
    decide +kernel
  have hdg_0 := hComb.2.2.2.2.1 233 h2 valid toJ hM (145) (0) (725) (2465)
      (by decide) (by decide) (by decide) (by decide) (by rw [hdge_0]; decide)
  rw [hdge_0] at hdg_0
  have hvg0 : valid (s45Deg2 104 192 203 203) := hdg_0.1
  set g0 : J45 (ZMod 233) := toJ (s45Deg2 104 192 203 203)
  have hg0_eq : g0 = (145 : ℤ) • P0 + (0 : ℤ) • P1 + (725 : ℤ) • P2 + (2465 : ℤ) • P3 := hdg_0.2
  have hord0 : (450 : ℤ) • g0 = 0 := by
    have hlin : (450 : ℤ) • g0 = (225 : ℤ) • ((290 : ℤ) • P0 + (0 : ℤ) • P1 + (435 : ℤ) • P2 +
        (3335 : ℤ) • P3) + (0 : ℤ) • ((0 : ℤ) • P0 + (145 : ℤ) • P1 + (1160 : ℤ) • P2 +
        (2175 : ℤ) • P3) + (175 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (1305 : ℤ) • P2 +
        (2030 : ℤ) • P3) + (1 : ℤ) • ((0 : ℤ) • P0 + (0 : ℤ) • P1 + (0 : ℤ) • P2 +
        (3625 : ℤ) • P3) := by rw [hg0_eq]; module
    rw [hlin, hk0, hk1, hk2, hk3]; simp only [smul_zero, add_zero]
  set a0 : ℕ := (((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 +
      (18 : ℤ) * m 3) % (450 : ℤ)).toNat
  have ha0_lt : a0 < 450 := by
    have hnn : 0 ≤ ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (450 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 + (18 : ℤ) * m 3) % (450 : ℤ) <
        (450 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have ha0_smul : ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 + (18 : ℤ) * m 3) • g0 =
      (a0 : ℤ) • g0 := by
    have hnn : 0 ≤ ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (450 : ℤ) := Int.emod_nonneg _ (by omega)
    have hca : (a0 : ℤ) = ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 +
        (18 : ℤ) * m 3) % (450 : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.mul_ediv_add_emod ((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 +
        (18 : ℤ) * m 3) (450 : ℤ)
    rw [← hdiv, add_zsmul, mul_comm (450 : ℤ), mul_zsmul, hord0, smul_zero, zero_add, hca]
  have hphi_m : (145 : ℕ) • j45Point x y hy hs = (a0 : ℤ) • g0 := by
    have h1 : (145 : ℕ) • (m 0 • P0 + m 1 • P1 + m 2 • P2 + m 3 • P3) =
        (((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 + (18 : ℤ) * m 3) • g0) +
        (((-142 : ℤ) * m 0 + (-202 : ℤ) * m 1 + (-211 : ℤ) * m 2 +
        (-9 : ℤ) * m 3) • ((290 : ℤ) • P0 + (0 : ℤ) • P1 + (435 : ℤ) • P2 + (3335 : ℤ) • P3) +
        (m 1) • ((0 : ℤ) • P0 + (145 : ℤ) • P1 + (1160 : ℤ) • P2 + (2175 : ℤ) • P3) +
        ((-111 : ℤ) * m 0 + (-158 : ℤ) * m 1 + (-164 : ℤ) * m 2 + (-7 : ℤ) * m 3) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (1305 : ℤ) • P2 + (2030 : ℤ) • P3) + (-m 0 + -m 1 + -m 2) • ((0 : ℤ) • P0 +
        (0 : ℤ) • P1 + (0 : ℤ) • P2 + (3625 : ℤ) • P3)) := by
      rw [hg0_eq, ← natCast_zsmul]; module
    rw [hpt, h1, hk0, hk1, hk2, hk3, ha0_smul]; simp only [smul_zero, add_zero]
  have hnz_q2_chk : (sieve45DivCanonical 233 (sieve45Nsmul 233 225 (s45Deg2 104 192 203 203)) &&
      !(sieve45DivEq (sieve45Nsmul 233 225 (s45Deg2 104 192 203 203)) s45Zero)) = true := by
        decide +kernel
  have hnz_q2 : (225 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q2_chk
    have hne := hComb.2.1 233 (sieve45Nsmul 233 225 (s45Deg2 104 192 203 203)) hnz_q2_chk.1
    rcases hComb.2.2.1 233 h2 valid toJ hM 225
        (by decide) (s45Deg2 104 192 203 203) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 233 225 (s45Deg2 104 192 203 203)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 233 225 (s45Deg2 104 192 203 203)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q2_chk; cases hnz_q2_chk.2
  have hnz_q3_chk : (sieve45DivCanonical 233 (sieve45Nsmul 233 150 (s45Deg2 104 192 203 203)) &&
      !(sieve45DivEq (sieve45Nsmul 233 150 (s45Deg2 104 192 203 203)) s45Zero)) = true := by
        decide +kernel
  have hnz_q3 : (150 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q3_chk
    have hne := hComb.2.1 233 (sieve45Nsmul 233 150 (s45Deg2 104 192 203 203)) hnz_q3_chk.1
    rcases hComb.2.2.1 233 h2 valid toJ hM 150
        (by decide) (s45Deg2 104 192 203 203) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 233 150 (s45Deg2 104 192 203 203)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 233 150 (s45Deg2 104 192 203 203)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q3_chk; cases hnz_q3_chk.2
  have hnz_q5_chk : (sieve45DivCanonical 233 (sieve45Nsmul 233 90 (s45Deg2 104 192 203 203)) &&
      !(sieve45DivEq (sieve45Nsmul 233 90 (s45Deg2 104 192 203 203)) s45Zero)) = true := by
        decide +kernel
  have hnz_q5 : (90 : ℤ) • g0 ≠ 0 := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnz_q5_chk
    have hne := hComb.2.1 233 (sieve45Nsmul 233 90 (s45Deg2 104 192 203 203)) hnz_q5_chk.1
    rcases hComb.2.2.1 233 h2 valid toJ hM 90
        (by decide) (s45Deg2 104 192 203 203) hvg0 hne with ⟨hv, hj⟩
    intro h0; have hj0 : toJ (sieve45Nsmul 233 90 (s45Deg2 104 192 203 203)) = toJ s45Zero := by
      rw [hj, hM.2.1, ← natCast_zsmul]; exact h0
    have heq := hM.2.2.2.2.2.1 _ s45Zero hv hM.1 hj0
    have h1 : sieve45DivEq (sieve45Nsmul 233 90 (s45Deg2 104 192 203 203)) s45Zero = true := by
      rw [heq]; rfl
    rw [h1] at hnz_q5_chk; cases hnz_q5_chk.2
  have hq_fac : ∀ q : ℕ, q.Prime → q ∣ 450 → q = 2 ∨ q = 3 ∨ q = 5 := by
    intro q hqp hqd
    have hle : q ≤ 450 := Nat.le_of_dvd (by omega) hqd
    have hprod : 450 = 2 * 3 * 3 * 5 * 5 := by decide
    rw [hprod] at hqd
    simp only [hqp.dvd_mul] at hqd
    rcases hqd with ((((h0 | h1) | h2) | h3) | h4)
    · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h0
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h1
      omega
    · have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3
      omega
    · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4
      omega
  have hker : ∀ d0 : ℕ, d0 < 450 → (d0 : ℤ) • g0 = 0 → d0 = 0 := by
    intro d0 hd0 h0; by_contra hne
    set o0 := 450 / Nat.gcd d0 450
    have hg_dvd : Nat.gcd d0 450 ∣ 450 := Nat.gcd_dvd_right d0 450
    have hg_lt : Nat.gcd d0 450 < 450 := lt_of_le_of_ne (Nat.le_of_dvd
        (by
            omega) hg_dvd) (fun heq => hne (Nat.eq_zero_of_dvd_of_lt (heq ▸ Nat.gcd_dvd_left d0 450)
              hd0))
    have ho_mul : o0 * Nat.gcd d0 450 = 450 := Nat.div_mul_cancel hg_dvd
    have ho_gt1 : 1 < o0 := by nlinarith
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : o0 ≠ 1)
    have hqs : q ∣ 450 := dvd_trans hqd ⟨Nat.gcd d0 450, ho_mul.symm⟩
    set t := o0 / q
    have hqt : q * t = o0 := Nat.mul_div_cancel' hqd
    have hsdvd : 450 ∣ q * (t * d0) := by
      rcases Nat.gcd_dvd_left d0 450 with ⟨k, hk⟩
      exact ⟨k, by
          calc q * (t * d0) = (q * t) * (Nat.gcd d0 450 * k) := by (conv_lhs => rw [hk]); ring
        _ = (o0 * Nat.gcd d0 450) * k := by rw [hqt]; ring
        _ = 450 * k := by rw [ho_mul]⟩
    have hndvd : ¬ (450 ∣ t * d0) := by
      intro ⟨k, hk⟩
      have hdvd_o : o0 ∣ t := by
        have hcop : Nat.Coprime (d0 / Nat.gcd d0 450) o0 := by
          have hpos : 0 < Nat.gcd d0 450 := Nat.gcd_pos_of_pos_right d0 (by omega)
          simpa [o0] using Nat.coprime_div_gcd_div_gcd hpos
        have hm : o0 ∣ t * (d0 / Nat.gcd d0 450) := by
          have hpos : 0 < Nat.gcd d0 450 := Nat.gcd_pos_of_pos_right d0 (by omega)
          refine ⟨k, ?_⟩
          have h1 : Nat.gcd d0 450 * (t * (d0 / Nat.gcd d0 450)) = Nat.gcd d0 450 * (o0 * k) := by
            calc Nat.gcd d0 450 * (t * (d0 / Nat.gcd d0 450)) = t * (Nat.gcd d0 450 *
                (d0 / Nat.gcd d0 450)) := by ring
              _ = t * d0 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d0 450)]
              _ = 450 * k := hk
              _ = (o0 * Nat.gcd d0 450) * k := by rw [ho_mul]
              _ = Nat.gcd d0 450 * (o0 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        exact hcop.symm.dvd_of_dvd_mul_right hm
      have hle := Nat.le_of_dvd (by have := hqp.two_le; nlinarith) hdvd_o
      have := hqp.two_le; nlinarith
    set r0 := (t * d0) % 450
    have hr0_lt : r0 < 450 := Nat.mod_lt _ (by omega)
    have hr0_ne : r0 ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hr0_zero : (r0 : ℤ) • g0 = 0 := by
      have hdiv := Nat.div_add_mod (t * d0) 450
      have htd : ((t * d0 : ℕ) : ℤ) • g0 = 0 := by push_cast; rw [mul_zsmul, h0, smul_zero]
      have hsp : ((t * d0 : ℕ) : ℤ) • g0 = ((450 * ((t * d0) / 450) : ℕ) : ℤ) • g0 +
          (r0 : ℤ) • g0 := by
        have hcast : ((t * d0 : ℕ) : ℤ) = ((450 * ((t * d0) / 450) : ℕ) : ℤ) + (r0 : ℤ) := by
          exact_mod_cast hdiv.symm
        rw [hcast, add_zsmul]
      rw [hsp] at htd; push_cast at htd; rw [mul_comm (450 : ℤ), mul_zsmul, hord0, smul_zero,
          zero_add] at htd; exact htd
    have hqr0 : 450 ∣ q * r0 := by
      have hdiv := Nat.div_add_mod (t * d0) 450
      have h1 : q * (t * d0) = 450 * (q * ((t * d0) / 450)) + q * r0 := by
        calc q * (t * d0) = q * (450 * ((t * d0) / 450) + r0) := by conv_lhs => rw [← hdiv]
          _ = 450 * (q * ((t * d0) / 450)) + q * r0 := by ring
      exact (Nat.dvd_add_right ⟨q * ((t * d0) / 450), rfl⟩).mp (h1 ▸ hsdvd)
    rcases hq_fac q hqp hqs with rfl | rfl | rfl
    · have hdvd_sq : 225 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 2) (by rw [show 2 * 225 = 450 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 := by omega
      have hinv : ∀ u < 2, 0 < u → ∃ k < 2, (k * u) % 2 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (225 : ℤ) • g0 = 0 := by
        have hkm : k * c = 2 * ((k * c) / 2) + 1 := by linarith [Nat.div_add_mod (k * c) 2]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 2 : ℕ) : ℤ) • ((450 : ℤ) • g0) +
            (225 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (225 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 225)
          have hkmz : (k : ℤ) * (c : ℤ) = (2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (2 : ℤ) * (225 : ℤ) = (450 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 2 : ℕ) : ℤ) * (450 : ℤ) + (225 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (225 : ℤ) := by rw [hrc]; ring
              _ = ((2 : ℤ) * (((k * c) / 2 : ℕ) : ℤ) + 1) * (225 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 2 : ℕ) : ℤ) * ((2 : ℤ) * (225 : ℤ)) + (225 : ℤ) := by ring
              _ = (((k * c) / 2 : ℕ) : ℤ) * (450 : ℤ) + (225 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q2 h1
    · have hdvd_sq : 150 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 3) (by rw [show 3 * 150 = 450 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 3 := by omega
      have hinv : ∀ u < 3, 0 < u → ∃ k < 3, (k * u) % 3 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (150 : ℤ) • g0 = 0 := by
        have hkm : k * c = 3 * ((k * c) / 3) + 1 := by linarith [Nat.div_add_mod (k * c) 3]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 3 : ℕ) : ℤ) • ((450 : ℤ) • g0) +
            (150 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (150 : ℤ) := by
            exact_mod_cast (by linarith : r0 = c * 150)
          have hkmz : (k : ℤ) * (c : ℤ) = (3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (3 : ℤ) * (150 : ℤ) = (450 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 3 : ℕ) : ℤ) * (450 : ℤ) + (150 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (150 : ℤ) := by rw [hrc]; ring
              _ = ((3 : ℤ) * (((k * c) / 3 : ℕ) : ℤ) + 1) * (150 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 3 : ℕ) : ℤ) * ((3 : ℤ) * (150 : ℤ)) + (150 : ℤ) := by ring
              _ = (((k * c) / 3 : ℕ) : ℤ) * (450 : ℤ) + (150 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q3 h1
    · have hdvd_sq : 90 ∣ r0 := Nat.dvd_of_mul_dvd_mul_left
        (by omega : 0 < 5) (by rw [show 5 * 90 = 450 by decide]; exact hqr0)
      rcases hdvd_sq with ⟨c, hc⟩
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 5 := by omega
      have hinv : ∀ u < 5, 0 < u → ∃ k < 5, (k * u) % 5 = 1 := by decide
      rcases hinv c hc_lt hc_pos with ⟨k, _, hk⟩
      have h1 : (90 : ℤ) • g0 = 0 := by
        have hkm : k * c = 5 * ((k * c) / 5) + 1 := by linarith [Nat.div_add_mod (k * c) 5]
        have h2 : (k : ℤ) • ((r0 : ℤ) • g0) = (((k * c) / 5 : ℕ) : ℤ) • ((450 : ℤ) • g0) +
            (90 : ℤ) • g0 := by
          have hrc : (r0 : ℤ) = (c : ℤ) * (90 : ℤ) := by exact_mod_cast (by linarith : r0 = c * 90)
          have hkmz : (k : ℤ) * (c : ℤ) = (5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1 := by
            exact_mod_cast hkm
          have hqs_eq : (5 : ℤ) * (90 : ℤ) = (450 : ℤ) := by decide
          have hsc : (k : ℤ) * (r0 : ℤ) = (((k * c) / 5 : ℕ) : ℤ) * (450 : ℤ) + (90 : ℤ) := by
            calc (k : ℤ) * (r0 : ℤ) = ((k : ℤ) * (c : ℤ)) * (90 : ℤ) := by rw [hrc]; ring
              _ = ((5 : ℤ) * (((k * c) / 5 : ℕ) : ℤ) + 1) * (90 : ℤ) := by rw [hkmz]
              _ = (((k * c) / 5 : ℕ) : ℤ) * ((5 : ℤ) * (90 : ℤ)) + (90 : ℤ) := by ring
              _ = (((k * c) / 5 : ℕ) : ℤ) * (450 : ℤ) + (90 : ℤ) := by rw [hqs_eq]
          rw [← mul_zsmul, hsc, add_zsmul, mul_zsmul]
        rw [hr0_zero, smul_zero, hord0, smul_zero, zero_add] at h2; exact h2.symm
      exact hnz_q5 h1
  have hinj : ∀ u0 v0 : ℕ, u0 < 450 → v0 < 450 → (u0 : ℤ) • g0 = (v0 : ℤ) • g0 → u0 = v0 := by
    intro u0 v0 hu hv heq
    set d0 := (((u0 : ℤ) - (v0 : ℤ)) % (450 : ℤ)).toNat
    have hnn : 0 ≤ ((u0 : ℤ) - (v0 : ℤ)) % (450 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((u0 : ℤ) - (v0 : ℤ)) % (450 : ℤ) < (450 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hd0_lt : d0 < 450 := by omega
    have hd0_z : (d0 : ℤ) • g0 = 0 := by
      have hca : (d0 : ℤ) = ((u0 : ℤ) - (v0 : ℤ)) % (450 : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod ((u0 : ℤ) - (v0 : ℤ)) (450 : ℤ)
      have hsub : ((u0 : ℤ) - (v0 : ℤ)) • g0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      rw [← hdiv, add_zsmul, mul_comm (450 : ℤ), mul_zsmul, hord0, smul_zero, zero_add,
          ← hca] at hsub; exact hsub
    have hd0_eq := hker d0 hd0_lt hd0_z
    have hmod0 : ((u0 : ℤ) - (v0 : ℤ)) % (450 : ℤ) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases hdvd with ⟨k, hk⟩; omega
  let stepAdd (a b : Sieve45Div) (w : Nat) : Sieve45Div :=
    match Nat.beq w 0 with
    | true => sieve45Add 233 a b
    | false =>
      match a, b with
      | some (some (Sum.inr a2)), some (some (Sum.inr b2)) =>
        let r := sieve45HarleyWit 233 a2 b2 w
        match Nat.beq r.1 233 with | true => s45Invalid | false => s45Div2ToDiv r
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
      cases hrp : Nat.beq (sieve45HarleyWit 233 a2 b2 w).1 233 with
      | true => simp only [hrp] at hne; exact absurd rfl hne
      | false =>
        simp only [hrp] at hne ⊢
        have hnep : (sieve45HarleyWit 233 a2 b2 w).1 ≠ 233 := fun heq => by
            rw [heq, Nat.beq_refl] at hrp; cases hrp
        exact hM.2.2.2.2.2.2.2.2.2.1 a2 b2 w hva hvb hnep
  let chkChain (step : Sieve45Div) : List (Sieve45Div × Nat) → Sieve45Div → Bool := fun l =>
    List.rec (fun _ => true) (fun hd _ ih cur =>
      let nxt := stepAdd cur step hd.2
      sieve45DivCanonical 233 hd.1 && sieve45DivEq nxt hd.1 && ih hd.1) l
  have hchkChain : ∀ (step : Sieve45Div) (g : J45 (ZMod 233)), valid step → toJ step = g →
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
      have hne : stepAdd cur step hd.2 ≠ s45Invalid := by rw [heq]; exact hComb.2.1 233 _ hchk.1.1
      rcases hstepAdd cur step hd.2 hvc hvs hne with ⟨hvn, hjn⟩
      rw [heq] at hvn hjn
      have hjn' : toJ hd.1 = ((k + 1 : ℕ) : ℤ) • g := by
        rw [hjn, hjc, hjs]; push_cast; rw [add_zsmul, one_zsmul]
      cases i with
      | zero => simpa using And.intro hvn hjn'
      | succ i' =>
        have hrec := ih hd.1 (k + 1) hchk.2 hvn hjn' i' (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrec
  let babyTail : List (Sieve45Div × Nat) := [(s45Deg2 104 192 203 203, 0), (s45Deg2 149 118 228 57,
      0), (s45Deg2 108 98 2 54, 12), (s45Deg2 78 15 80 81, 43), (s45Deg2 222 159 153 109, 143),
      (s45Deg2 144 7 180 111, 7), (s45Deg2 71 137 159 118, 181), (s45Deg2 49 71 66 150, 40),
      (s45Deg2 226 0 28 228, 141), (s45Deg2 8 81 193 53, 19), (s45Deg2 186 132 104 179, 150),
      (s45Deg2 175 22 223 49, 46), (s45Deg2 124 188 26 94, 172), (s45Deg2 73 142 99 203, 102),
      (s45Deg2 116 23 132 209, 76), (s45Deg2 88 133 169 40, 71), (s45Deg2 127 178 96 74, 207),
      (s45Deg2 178 53 67 111, 124), (s45Deg2 95 175 176 83, 25), (s45Deg2 231 12 43 226, 151),
      (s45Deg2 97 90 202 115, 99)]
  have hbaby_chk : chkChain (s45Deg2 104 192 203 203) babyTail s45Zero = true := by decide +kernel
  let getBaby (i : Nat) : Sieve45Div := match i with
  | 0 => s45Zero | j + 1 => (babyTail.getD j (s45Zero, 0)).1
  have hgetBaby : ∀ i : ℕ, i < 22 → valid (getBaby i) ∧ toJ (getBaby i) = (i : ℤ) • g0 := by
    intro i hi; cases i with
    | zero => exact ⟨hM.1, by simp only [getBaby, hM.2.1, Nat.cast_zero, zero_zsmul]⟩
    | succ j =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • g0 := by rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have :=
          hchkChain (s45Deg2 104 192 203 203) g0 hvg0 rfl babyTail s45Zero 0 hbaby_chk hM.1 h0z j
          (by simp only [babyTail, List.length_cons, List.length_nil]; omega)
      simpa only [getBaby, Nat.zero_add] using this
  have hstepB_chk : (sieve45DivCanonical 233 (s45Deg2 218 3 1 153) && sieve45DivEq (stepAdd (getBaby
      21) (s45Deg2 104 192 203 203) 102) (s45Deg2 218 3 1 153)) = true := by decide +kernel
  have hstepB_ok : valid (s45Deg2 218 3 1 153) ∧ toJ (s45Deg2 218 3 1 153) = (22 : ℤ) • g0 := by
    simp only [Bool.and_eq_true] at hstepB_chk
    have heq := hComb.1 _ _ hstepB_chk.2
    have hne : stepAdd (getBaby 21) (s45Deg2 104 192 203 203) 102 ≠ s45Invalid := by
      rw [heq]; exact hComb.2.1 233 _ hstepB_chk.1
    rcases hgetBaby 21 (by omega) with ⟨hvb, hjb⟩
    rcases hstepAdd (getBaby 21) (s45Deg2 104 192 203 203) 102 hvb hvg0 hne with ⟨hv, hj⟩
    rw [heq] at hv hj; refine ⟨hv, ?_⟩; rw [hj, hjb]; module
  let giantTail : List (Sieve45Div × Nat) := [(s45Deg2 218 3 1 153, 0), (s45Deg2 94 123 186 192,
      0), (s45Deg2 150 84 60 202, 128), (s45Deg2 84 51 175 161, 171), (s45Deg2 14 142 58 120, 56),
      (s45Deg2 89 121 63 165, 128), (s45Deg2 125 136 210 200, 73), (s45Deg2 41 188 214 10, 25),
      (s45Deg2 165 207 46 141, 106), (s45Deg2 45 157 123 170, 213), (s45Deg2 33 28 184 152, 211),
      (s45Deg2 195 46 63 95, 82), (s45Deg2 166 231 114 199, 152), (s45Deg2 92 135 87 136, 11),
      (s45Deg2 203 170 167 199, 155), (s45Deg2 178 214 30 230, 203), (s45Deg2 8 24 56 60, 155),
      (s45Deg2 80 223 166 188, 11), (s45Deg2 194 38 127 111, 150), (s45Deg2 8 81 40 180, 181)]
  have hgiant_chk : chkChain (s45Deg2 218 3 1 153) giantTail s45Zero = true := by decide +kernel
  let getGiant (j : Nat) : Sieve45Div := match j with
  | 0 => s45Zero | k + 1 => (giantTail.getD k (s45Zero, 0)).1
  have hgetGiant : ∀ j : ℕ, j < 21 → valid (getGiant j) ∧ toJ (getGiant j) =
      ((22 * j : ℕ) : ℤ) • g0 := by
    intro j hj; cases j with
    | zero => exact ⟨hM.1, by simp only [getGiant, hM.2.1, mul_zero, Nat.cast_zero, zero_zsmul]⟩
    | succ k =>
      have h0z : toJ s45Zero = ((0 : ℕ) : ℤ) • ((22 : ℤ) • g0) := by
        rw [hM.2.1, Nat.cast_zero, zero_zsmul]
      have h1 :=
          hchkChain (s45Deg2 218 3 1 153) ((22 : ℤ) • g0) hstepB_ok.1 hstepB_ok.2 giantTail s45Zero
          0 hgiant_chk hM.1 h0z k
          (by simp only [giantTail, List.length_cons, List.length_nil]; omega)
      refine ⟨h1.1, ?_⟩; simp only [getGiant]; rw [h1.2]; push_cast; module
  let bst : Sieve45NatBST :=
      BinaryTree.node 1523759815 (BinaryTree.node 896914184 (BinaryTree.node 434804618
      (BinaryTree.node 139122889 (BinaryTree.node 72638845 (BinaryTree.node 12393554
      (BinaryTree.node 84944 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 55916102
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 98917586 (BinaryTree.node 88754016
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 128026098 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 278441687 (BinaryTree.node 179243788 (BinaryTree.node
      155290110 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 229582731 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 319612138 (BinaryTree.node 310517088 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 401676821 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 693875088 (BinaryTree.node 602560999 (BinaryTree.node 502937467
      (BinaryTree.node 444517787 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 520634788
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 631983551 (BinaryTree.node 609120738
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 666633004 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 810452832 (BinaryTree.node 789653854 (BinaryTree.node
      720459853 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 800739910 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 869466618 (BinaryTree.node 812229283 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 893900039 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 1223091081 (BinaryTree.node 1024597215 (BinaryTree.node 967293649
      (BinaryTree.node 953173008 (BinaryTree.node 947138100 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 964390073 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1020767475
      (BinaryTree.node 999759823 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1023317679
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 1139451126 (BinaryTree.node 1107855837
      (BinaryTree.node 1059032116 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1121563164
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1163164307 (BinaryTree.node 1143828179
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1206172872 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 1416462792 (BinaryTree.node 1289451001 (BinaryTree.node
      1260004439 (BinaryTree.node 1250404892 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      1286616852 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1384358732 (BinaryTree.node
      1302551149 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1407780587 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 1459024483 (BinaryTree.node 1438963046 (BinaryTree.node
      1426822856 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1458777423 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1501044169 (BinaryTree.node 1482999174 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1514504346 (BinaryTree.nil) (BinaryTree.nil)))))))
      (BinaryTree.node 2090643384 (BinaryTree.node 1756457630 (BinaryTree.node 1670668359
      (BinaryTree.node 1552297905 (BinaryTree.node 1543607630 (BinaryTree.node 1533337874
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1549037086 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1641032985 (BinaryTree.node 1575781746 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1657601209 (BinaryTree.nil) (BinaryTree.nil))))
      (BinaryTree.node 1709689832 (BinaryTree.node 1700071073 (BinaryTree.node 1697622958
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1700822097 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 1753948882 (BinaryTree.node 1729508278 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 1754845794 (BinaryTree.nil) (BinaryTree.nil)))))
      (BinaryTree.node 1939337355 (BinaryTree.node 1816251733 (BinaryTree.node 1786156497
      (BinaryTree.node 1771561722 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1796934093
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 1838503698 (BinaryTree.node 1820669498
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1861797346 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2006922498 (BinaryTree.node 1992812859 (BinaryTree.node
      1985116325 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 1995663917 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2084402696 (BinaryTree.node 2063150482 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 2088620911 (BinaryTree.nil) (BinaryTree.nil))))))
      (BinaryTree.node 2558470213 (BinaryTree.node 2351037592 (BinaryTree.node 2159376424
      (BinaryTree.node 2147847261 (BinaryTree.node 2096347157 (BinaryTree.nil) (BinaryTree.nil))
      (BinaryTree.node 2149653884 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2293457178
      (BinaryTree.node 2170440280 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2328080489
      (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node 2457124311 (BinaryTree.node 2363330776
      (BinaryTree.node 2357507213 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2397546366
      (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2523515288 (BinaryTree.node 2515643137
      (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2525256852 (BinaryTree.nil)
      (BinaryTree.nil))))) (BinaryTree.node 2732977630 (BinaryTree.node 2649612942 (BinaryTree.node
      2575681938 (BinaryTree.node 2573277471 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node
      2630282781 (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node 2681707139 (BinaryTree.node
      2650937346 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2730568383 (BinaryTree.nil)
      (BinaryTree.nil)))) (BinaryTree.node 2832052610 (BinaryTree.node 2771847808 (BinaryTree.node
      2748570524 (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node 2783790948 (BinaryTree.nil)
      (BinaryTree.nil))) (BinaryTree.node 2871391000 (BinaryTree.node 2861141906 (BinaryTree.nil)
      (BinaryTree.nil)) (BinaryTree.node 2878976251 (BinaryTree.nil) (BinaryTree.nil)))))))
  let bstW : BinaryTree (Nat × Nat × Nat) := BinaryTree.node (1523759815, 370,
      120) (BinaryTree.node (896914184, 165, 40) (BinaryTree.node (434804618, 355,
      121) (BinaryTree.node (139122889, 79, 151) (BinaryTree.node (72638845, 39,
      220) (BinaryTree.node (12393554, 419, 118) (BinaryTree.node (84944, 225,
      76) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (55916102, 305,
      225) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (98917586, 430,
      44) (BinaryTree.node (88754016, 229,
      5) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (128026098, 265,
      116) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (278441687, 232,
      4) (BinaryTree.node (179243788, 167, 189) (BinaryTree.node (155290110, 331,
      188) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (229582731, 327,
      206) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (319612138, 342,
      196) (BinaryTree.node (310517088, 49,
      157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (401676821, 259,
      171) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (693875088, 402,
      74) (BinaryTree.node (602560999, 38, 23) (BinaryTree.node (502937467, 170,
      167) (BinaryTree.node (444517787, 415,
      215) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (520634788, 312,
      114) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (631983551, 12,
      0) (BinaryTree.node (609120738, 369,
      46) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (666633004, 397,
      53) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (810452832, 278,
      147) (BinaryTree.node (789653854, 73, 80) (BinaryTree.node (720459853, 101,
      179) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (800739910, 140,
      157) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (869466618, 318,
      209) (BinaryTree.node (812229283, 420,
      80) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (893900039, 228,
      16) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (1223091081, 346,
      172) (BinaryTree.node (1024597215, 428, 98) (BinaryTree.node (967293649, 57,
      172) (BinaryTree.node (953173008, 67, 84) (BinaryTree.node (947138100, 210,
      60) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (964390073, 217,
      57) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1020767475, 422,
      23) (BinaryTree.node (999759823, 70,
      189) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1023317679, 238,
      64) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1139451126, 409,
      50) (BinaryTree.node (1107855837, 281, 98) (BinaryTree.node (1059032116, 442,
      231) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1121563164, 263,
      39) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1163164307, 390,
      160) (BinaryTree.node (1143828179, 118,
      128) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1206172872, 190,
      5) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1416462792, 289,
      88) (BinaryTree.node (1289451001, 328, 69) (BinaryTree.node (1260004439, 74,
      167) (BinaryTree.node (1250404892, 72,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1286616852, 97,
      89) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1384358732, 163,
      46) (BinaryTree.node (1302551149, 46,
      52) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1407780587, 18,
      0) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1459024483, 257,
      120) (BinaryTree.node (1438963046, 340, 1) (BinaryTree.node (1426822856, 341,
      29) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1458777423, 443,
      28) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1501044169, 193,
      145) (BinaryTree.node (1482999174, 92,
      157) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1514504346, 421,
      74) (BinaryTree.nil) (BinaryTree.nil))))))) (BinaryTree.node (2090643384, 132,
      0) (BinaryTree.node (1756457630, 155, 4) (BinaryTree.node (1670668359, 122,
      141) (BinaryTree.node (1552297905, 432, 79) (BinaryTree.node (1543607630, 161,
      205) (BinaryTree.node (1533337874, 109,
      161) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1549037086, 32,
      110) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1641032985, 262,
      114) (BinaryTree.node (1575781746, 287,
      86) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1657601209, 404,
      21) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (1709689832, 378,
      21) (BinaryTree.node (1700071073, 376, 162) (BinaryTree.node (1697622958, 366,
      111) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1700822097, 189,
      69) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1753948882, 260,
      49) (BinaryTree.node (1729508278, 248,
      42) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1754845794, 313,
      86) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (1939337355, 28,
      76) (BinaryTree.node (1816251733, 332, 132) (BinaryTree.node (1786156497, 198,
      0) (BinaryTree.node (1771561722, 90,
      77) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1796934093, 60,
      220) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (1838503698, 187,
      163) (BinaryTree.node (1820669498, 41,
      73) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1861797346, 111,
      80) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2006922498, 383,
      101) (BinaryTree.node (1992812859, 393, 30) (BinaryTree.node (1985116325, 55,
      228) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (1995663917, 233,
      107) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2084402696, 136,
      171) (BinaryTree.node (2063150482, 285,
      47) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2088620911, 128,
      77) (BinaryTree.nil) (BinaryTree.nil)))))) (BinaryTree.node (2558470213, 191,
      120) (BinaryTree.node (2351037592, 81, 153) (BinaryTree.node (2159376424, 310,
      113) (BinaryTree.node (2147847261, 30, 167) (BinaryTree.node (2096347157, 275,
      90) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2149653884, 172,
      190) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2293457178, 53,
      192) (BinaryTree.node (2170440280, 377,
      150) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2328080489, 438,
      53) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2457124311, 280,
      167) (BinaryTree.node (2363330776, 247, 20) (BinaryTree.node (2357507213, 412,
      53) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2397546366, 36,
      187) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2523515288, 286,
      0) (BinaryTree.node (2515643137, 35,
      12) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2525256852, 95,
      102) (BinaryTree.nil) (BinaryTree.nil))))) (BinaryTree.node (2732977630, 338,
      146) (BinaryTree.node (2649612942, 401, 116) (BinaryTree.node (2575681938, 249,
      215) (BinaryTree.node (2573277471, 14,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2630282781, 158,
      218) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2681707139, 218,
      202) (BinaryTree.node (2650937346, 15,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2730568383, 123,
      207) (BinaryTree.nil) (BinaryTree.nil)))) (BinaryTree.node (2832052610, 185,
      38) (BinaryTree.node (2771847808, 78, 191) (BinaryTree.node (2748570524, 333,
      150) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2783790948, 326,
      67) (BinaryTree.nil) (BinaryTree.nil))) (BinaryTree.node (2871391000, 221,
      59) (BinaryTree.node (2861141906, 20,
      0) (BinaryTree.nil) (BinaryTree.nil)) (BinaryTree.node (2878976251, 250,
      84) (BinaryTree.nil) (BinaryTree.nil)))))))
  let chkBST : BinaryTree Nat → BinaryTree (Nat × Nat × Nat) → Bool := fun t =>
    @BinaryTree.rec Nat (fun _ => BinaryTree (Nat × Nat × Nat) → Bool)
      (fun tw => match tw with | BinaryTree.nil => true | _ => false)
      (fun pk _ _ ihl ihr tw => match tw with
        | BinaryTree.node (pk', c0, w0) lw rw =>
          let dc := stepAdd (getGiant (c0 / 22)) (getBaby (c0 % 22)) w0
          Nat.beq pk pk' && Nat.blt c0 450 && Nat.testBit
            0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 c0 &&
            sieve45DivCanonical 233 dc && Nat.beq (sieve45DivPack 233 dc) pk && ihl lw && ihr rw
        | BinaryTree.nil => false) t
  have hbstW_ok : chkBST bst bstW = true := by decide +kernel
  have hbst_map : ∀ t tw, chkBST t tw = true → ∀ pk, sieve45BSTMem t pk = true →
      ∃ c0 : ℕ, c0 <
        450 ∧ Nat.testBit
        0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 c0 = true ∧
        ∃ dc : Sieve45Div, valid dc ∧ toJ dc = (c0 : ℤ) • g0 ∧ sieve45DivPack 233 dc = pk := by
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
          have hc0_lt : c0 < 450 := Nat.blt_eq.mp hchk.1.1.1.1.1.2
          have hg_lt : c0 / 22 < 21 := by omega
          have hb_lt : c0 % 22 < 22 := Nat.mod_lt _ (by omega)
          rcases hgetGiant (c0 / 22) hg_lt with ⟨hvg, hjg⟩
          rcases hgetBaby (c0 % 22) hb_lt with ⟨hvb, hjb⟩
          have hne := hComb.2.1 233 _ hchk.1.1.1.2
          rcases hstepAdd _ _ w0 hvg hvb hne with ⟨hvd, hjd⟩
          refine ⟨c0, hc0_lt, hchk.1.1.1.1.2, _, hvd, ?_,
              (Nat.eq_of_beq_eq_true hchk.1.1.2).trans hpkv.symm⟩
          have hcast : ((22 * (c0 / 22) : ℕ) : ℤ) + ((c0 % 22 : ℕ) : ℤ) = (c0 : ℤ) := by
            exact_mod_cast Nat.div_add_mod c0 22
          rw [hjd, hjg, hjb, ← add_zsmul, hcast]
        | false =>
          rw [hbeq] at hmem; cases hblt : Nat.blt pk v with
          | true => rw [hblt] at hmem; exact ihl lw hchk.1.2 pk hmem
          | false => rw [hblt] at hmem; exact ihr rw hchk.2 pk hmem
  have hyt_0 : sieve45CheckM1Tree 233 145 140 true bst 0 ([(true,
      0x49000000060018001700000000003f002a0000000000000019000500050005), (true,
      0x33000900000066000b00000000005000150037000f002a00000000), (true,
      0x550000000c005f000000000011002f001c002c005100000066000000000033), (true,
      0x2200000000002a00000000006a003c00690051003b00190030000f00660000)]) = true := by
        decide +kernel
  have hytlen_0 : sieve45YTreeLen ([(true,
      0x49000000060018001700000000003f002a0000000000000019000500050005), (true,
      0x33000900000066000b00000000005000150037000f002a00000000), (true,
      0x550000000c005f000000000011002f001c002c005100000066000000000033), (true,
      0x2200000000002a00000000006a003c00690051003b00190030000f00660000)]) = 64 := by decide
  have hyt_1 : sieve45CheckM1Tree 233 145 140 true bst 64 ([(true,
      0x68005900000000006a0000006500000000005a006e0000002b0034), (true,
      0x140054005c00000000006a0000000000280000003800570052000000000064), (true,
      0x400019000700200006000b00350000004b000000000000000800000063002f), (true,
      0x42006c00000001006700470054001d00000000000000520000006f0034006e)]) = true := by
        decide +kernel
  have hytlen_1 : sieve45YTreeLen ([(true,
      0x68005900000000006a0000006500000000005a006e0000002b0034), (true,
      0x140054005c00000000006a0000000000280000003800570052000000000064), (true,
      0x400019000700200006000b00350000004b000000000000000800000063002f), (true,
      0x42006c00000001006700470054001d00000000000000520000006f0034006e)]) = 64 := by decide
  have hyt_2 : sieve45CheckM1Tree 233 145 140 true bst 128 ([(true,
      0x6d006300330030006e003e005f00000000003b0037002000000000005e0051), (true,
      0x6200000000002c0000001b00380000003200000000000900680055), (true,
      0x1d000000030054003c004d000400450000006d), (true,
      0x370000002f000000000000000000240048005c0067000800350000005a006d)]) = true := by
        decide +kernel
  have hytlen_2 : sieve45YTreeLen ([(true,
      0x6d006300330030006e003e005f00000000003b0037002000000000005e0051), (true,
      0x6200000000002c0000001b00380000003200000000000900680055), (true,
      0x1d000000030054003c004d000400450000006d), (true,
      0x370000002f000000000000000000240048005c0067000800350000005a006d)]) = 64 := by decide
  have hyt_3 : sieve45CheckM1Tree 233 145 140 true bst 192 ([(true,
      0x240011002800000000000000000025002300240000003500000000005f0000), (true,
      0x390056006c000300000000007300000048000000000000000000130042), (false, 0), (false, 0),
      (false, 0), (false, 26), (false, 70), (false, 0), (false, 103), (false, 5), (false, 5)]) =
      true := by decide +kernel
  have hytlen_3 : sieve45YTreeLen ([(true,
      0x240011002800000000000000000025002300240000003500000000005f0000), (true,
      0x390056006c000300000000007300000048000000000000000000130042), (false, 0), (false, 0),
      (false, 0), (false, 26), (false, 70), (false, 0), (false, 103), (false, 5), (false, 5)]) =
      41 := by decide
  have hx_res : ∃ d : Sieve45Div, valid d ∧ toJ d =
      (145 : ℕ) • j45Point x y hy hs ∧ sieve45BSTMem bst (sieve45DivPack 233 d) = true := by
    by_cases hxc_0 : x.val < 64
    · exact hComb.2.2.2.2.2.2.2.2.2 233 145 140 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 0 ([(true,
                    0x49000000060018001700000000003f002a0000000000000019000500050005), (true,
                    0x33000900000066000b00000000005000150037000f002a00000000), (true,
                    0x550000000c005f000000000011002f001c002c005100000066000000000033), (true,
                    0x2200000000002a00000000006a003c00690051003b00190030000f00660000)]) hyt_0 x y W
                    hy hs (by omega) (by rw [hytlen_0]; omega) hW
    by_cases hxc_1 : x.val < 128
    · exact hComb.2.2.2.2.2.2.2.2.2 233 145 140 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 64 ([(true,
                    0x68005900000000006a0000006500000000005a006e0000002b0034), (true,
                    0x140054005c00000000006a0000000000280000003800570052000000000064), (true,
                    0x400019000700200006000b00350000004b000000000000000800000063002f), (true,
                    0x42006c00000001006700470054001d00000000000000520000006f0034006e)]) hyt_1 x y W
                    hy hs (by omega) (by rw [hytlen_1]; omega) hW
    by_cases hxc_2 : x.val < 192
    · exact hComb.2.2.2.2.2.2.2.2.2 233 145 140 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 128 ([(true,
                    0x6d006300330030006e003e005f00000000003b0037002000000000005e0051), (true,
                    0x6200000000002c0000001b00380000003200000000000900680055), (true,
                    0x1d000000030054003c004d000400450000006d), (true,
                    0x370000002f000000000000000000240048005c0067000800350000005a006d)]) hyt_2 x y W
                    hy hs (by omega) (by rw [hytlen_2]; omega) hW
    exact hComb.2.2.2.2.2.2.2.2.2 233 145 140 h2 valid toJ hM
        (by
            decide)
              (by
                  decide) true bst 192 ([(true,
                    0x240011002800000000000000000025002300240000003500000000005f0000), (true,
                    0x390056006c000300000000007300000048000000000000000000130042), (false, 0),
                    (false, 0), (false, 0), (false, 26), (false, 70), (false, 0), (false, 103),
                    (false, 5), (false, 5)]) hyt_3 x y W hy hs
                      (by omega) (by rw [hytlen_3]; omega) hW
  rcases hx_res with ⟨d, hvd, hjd, hmem⟩
  rcases hbst_map bst bstW hbstW_ok (sieve45DivPack 233 d) hmem with ⟨c0, hc0, hbit, dc, hvdc,
      hjdc, hpk⟩
  have hd_eq : dc = d :=
      hComb.2.2.2.2.2.2.2.2.1 233 dc d (hM.2.2.2.2.2.2.1 dc hvdc) (hM.2.2.2.2.2.2.1 d hvd) hpk
  have hj_eq : (a0 : ℤ) • g0 = (c0 : ℤ) • g0 := by rw [← hphi_m, ← hjd, ← hd_eq, hjdc]
  have ha0_eq : a0 = c0 := hinj a0 c0 ha0_lt hc0 hj_eq
  simpa [a0, ha0_eq] using hbit

end SingmastersConjecture
