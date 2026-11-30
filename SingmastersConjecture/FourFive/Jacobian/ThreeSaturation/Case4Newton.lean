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
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_case4_newton_approximation (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0)
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (k : ℕ) (hk : 1 ≤ k) (c₁ c₀ : ZLoc45 q)
    (hc₁_nz : redZLoc45 q c₁ ≠ 0)
    (hc₁_eq : (c₁ : ℚ) = (q : ℚ) ^ k * (-a.coeff 1))
    (hc₀_eq : (c₀ : ℚ) = (q : ℚ) ^ k * a.coeff 0) :
    ∃ r₂ y₂ e_rem : ZLoc45 q,
      redZLoc45 q r₂ = redZLoc45 q c₀ * (redZLoc45 q c₁)⁻¹ ∧
      (y₂ : ℚ) = b.coeff 1 * (r₂ : ℚ) + b.coeff 0 ∧
      (e_rem : ℚ) = b.coeff 1 * ((q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ)) ∧
      redZLoc45 q e_rem = 0 :=
by
  have _ := h2
  have hq_prime : Nat.Prime q := Fact.out
  have hq_ne0_nat : q ≠ 0 := hq_prime.ne_zero
  have hq_ne0_Q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0_nat
  have hq_prime_Z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hzloc_inv : ∀ z : ZLoc45 q, redZLoc45 q z ≠ 0 →
      ∃ z_inv : ZLoc45 q, (z_inv : ℚ) = (z : ℚ)⁻¹ ∧ z * z_inv = 1 ∧
        redZLoc45 q z_inv = (redZLoc45 q z)⁻¹ := by
    intro z hz
    have hnum_ne : z.1.num ≠ 0 := by
      intro h0
      apply hz
      change (z.1.num : ZMod q) * ((z.1.den : ZMod q))⁻¹ = 0
      rw [h0]
      simp
    have hz_ne0 : (z : ℚ) ≠ 0 := fun h0 => hnum_ne (by simp [h0])
    have hden_inv : (z : ℚ)⁻¹.den = z.1.num.natAbs := by
      rw [Rat.den_inv, if_neg hnum_ne]
    have hmem : (z : ℚ)⁻¹ ∈ ZLoc45 q := by
      change ¬ q ∣ (z : ℚ)⁻¹.den
      rw [hden_inv]
      intro hd
      have hdZ : (q : ℤ) ∣ z.1.num := Int.natCast_dvd.mpr hd
      have hnum_mod : (z.1.num : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num q).mpr hdZ
      apply hz
      change (z.1.num : ZMod q) * ((z.1.den : ZMod q))⁻¹ = 0
      rw [hnum_mod]
      simp
    refine ⟨⟨(z : ℚ)⁻¹, hmem⟩, rfl, ?_, ?_⟩
    · exact Subtype.ext (mul_inv_cancel₀ hz_ne0)
    · have hmul : redZLoc45 q z * redZLoc45 q ⟨(z : ℚ)⁻¹, hmem⟩ = 1 := by
        rw [← map_mul]
        have h1 : z * ⟨(z : ℚ)⁻¹, hmem⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz_ne0)
        rw [h1, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
  have hquad_int : ∀ (B : ℚ) (β₁ β₀ : ZLoc45 q),
      B ^ 2 + (β₁ : ℚ) * B + (β₀ : ℚ) = 0 → B ∈ ZLoc45 q := by
    intro B β₁ β₀ hB hq_dvd
    have hBq : ((B.num : ℚ) / (B.den : ℚ)) ^ 2 +
        ((β₁.1.num : ℚ) / (β₁.1.den : ℚ)) * ((B.num : ℚ) / (B.den : ℚ)) +
        ((β₀.1.num : ℚ) / (β₀.1.den : ℚ)) = 0 := by
      rw [Rat.num_div_den B, Rat.num_div_den β₁.1, Rat.num_div_den β₀.1]
      exact hB
    have hdB : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
    have hd1 : (β₁.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β₁.1.den_nz
    have hd0 : (β₀.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β₀.1.den_nz
    have hq_eq : (B.num : ℚ) ^ 2 * ((β₁.1.den : ℚ) * (β₀.1.den : ℚ)) =
        -(B.den : ℚ) * ((β₁.1.num : ℚ) * (B.num : ℚ) * (β₀.1.den : ℚ) +
          (β₀.1.num : ℚ) * (β₁.1.den : ℚ) * (B.den : ℚ)) := by
      field_simp at hBq
      linarith
    have hz_eq : B.num ^ 2 * ((β₁.1.den : ℤ) * (β₀.1.den : ℤ)) =
        -(B.den : ℤ) * (β₁.1.num * B.num * (β₀.1.den : ℤ) +
          β₀.1.num * (β₁.1.den : ℤ) * (B.den : ℤ)) := by
      exact_mod_cast hq_eq
    have hdvd : (q : ℤ) ∣ B.num ^ 2 * ((β₁.1.den : ℤ) * (β₀.1.den : ℤ)) := by
      rw [hz_eq]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hq_dvd)) _
    rcases Int.Prime.dvd_mul' hq_prime hdvd with hdBnum | hdDen
    · have hd_num : (q : ℤ) ∣ B.num := hq_prime_Z.dvd_of_dvd_pow hdBnum
      have hd_nat : q ∣ B.num.natAbs := Int.natCast_dvd.mp hd_num
      have hgcd : q ∣ Nat.gcd B.num.natAbs B.den := Nat.dvd_gcd hd_nat hq_dvd
      rw [B.reduced] at hgcd
      exact hq_prime.not_dvd_one hgcd
    · rcases Int.Prime.dvd_mul' hq_prime hdDen with hd1_dvd | hd0_dvd
      · exact β₁.2 (Int.natCast_dvd_natCast.mp hd1_dvd)
      · exact β₀.2 (Int.natCast_dvd_natCast.mp hd0_dvd)
  set s₁ : ℚ := -a.coeff 1
  set s₂ : ℚ := a.coeff 0
  set b₁ : ℚ := b.coeff 1
  set b₀ : ℚ := b.coeff 0
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [s₁, s₂]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [s₁, s₂]
      · rcases eq_or_ne n 2 with rfl | hn2
        · have hlc : a.coeff 2 = 1 := by
            simpa [Polynomial.leadingCoeff, hdeg] using hab.1.leadingCoeff
          simp [s₁, s₂, hlc]
        · have hlt : a.natDegree < n := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            hn0, hn1.symm, hn2]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have hdegb : b.degree < (2 : WithBot ℕ) := by
      have hdega : a.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
      rw [← hdega]; exact hab.2.2.1
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [b₀]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [b₁]
      · have hn2 : 2 ≤ n := by omega
        have hcoeff0 : b.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdegb (by exact_mod_cast hn2))
        rw [hcoeff0]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, hn0, hn1.symm]
  let q₂ : ℚ := 5 * s₁
  let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  let q₀ : ℚ := 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2
  let q_exp : Polynomial ℚ :=
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
      Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  let R : Polynomial ℚ := (curvePoly45 ℚ - b ^ 2) - a * q_exp
  have hR_eq : R = Polynomial.C (20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀) * Polynomial.X +
      Polynomial.C (25 - s₂ * q₀ - b₀ ^ 2) := by
    dsimp only [R]
    rw [ha_eq, hb_eq]
    simp only [curvePoly45, polyF45, q_exp, q₂, q₁, q₀, map_ofNat, map_add, map_sub,
      map_mul, map_pow]
    ring
  have hR_deg : R.degree ≤ 1 := by
    rw [hR_eq]
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_C_mul_X_le _) (Polynomial.degree_C_le.trans (by decide)))
  have ha_dvd_R : a ∣ R := dvd_sub hab.2.2.2 (dvd_mul_right a q_exp)
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hle := Polynomial.degree_le_of_dvd ha_dvd_R hR_ne
    have hdega : a.degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
    have h2le1 : (2 : WithBot ℕ) ≤ 1 := hdega ▸ hle.trans hR_deg
    exact absurd h2le1 (by decide)
  have hF_sub_b : curvePoly45 ℚ - b ^ 2 = a * q_exp := sub_eq_zero.mp hR_zero
  have h2b₁b₀ : 2 * b₁ * b₀ = 20 + s₁ * q₀ - s₂ * q₁ := by
    have hR_c1 : R.coeff 1 = 0 := by rw [hR_zero, Polynomial.coeff_zero]
    rw [hR_eq] at hR_c1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hR_c1
    norm_num at hR_c1
    linarith
  have hb₀_sq : b₀ ^ 2 = 25 - s₂ * q₀ := by
    have hR_c0 : R.coeff 0 = 0 := by rw [hR_zero, Polynomial.coeff_zero]
    rw [hR_eq] at hR_c0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at hR_c0
    norm_num at hR_c0
    linarith
  let q_A : ZLoc45 q := (q : ZLoc45 q)
  have hqA_coe : (q_A : ℚ) = (q : ℚ) := by simp [q_A]
  have hcoe2 : ((2 : ZLoc45 q) : ℚ) = 2 := rfl
  have hcoe4 : ((4 : ZLoc45 q) : ℚ) = 4 := rfl
  have hcoe5 : ((5 : ZLoc45 q) : ℚ) = 5 := rfl
  have hcoe10 : ((10 : ZLoc45 q) : ℚ) = 10 := rfl
  have hcoe20 : ((20 : ZLoc45 q) : ℚ) = 20 := rfl
  have hcoe25 : ((25 : ZLoc45 q) : ℚ) = 25 := rfl
  have hqA_mod : redZLoc45 q q_A = 0 := by
    change redZLoc45 q (q : ZLoc45 q) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hqk_mod : ∀ m : ℕ, 1 ≤ m → redZLoc45 q (q_A ^ m) = 0 := by
    intro m hm
    rw [map_pow, hqA_mod, zero_pow (by omega)]
  let U_A : ZLoc45 q := 5 * c₁ ^ 3 - 10 * q_A ^ k * c₁ * c₀ - 25 * q_A ^ (2 * k) * c₁
  let Q₁_A : ZLoc45 q := 5 * c₁ ^ 2 - 5 * q_A ^ k * c₀ - 25 * q_A ^ (2 * k)
  let W_A : ZLoc45 q := 20 * q_A ^ (4 * k) + c₁ * U_A - q_A ^ k * c₀ * Q₁_A
  let A₂ : ZLoc45 q := c₁ ^ 2 - 4 * q_A ^ k * c₀
  let A₁ : ZLoc45 q := -(2 * c₁ * W_A + 4 * q_A ^ k * (25 * q_A ^ (4 * k) - c₀ * U_A))
  let A₀ : ZLoc45 q := W_A ^ 2
  have hA₂_mod : redZLoc45 q A₂ = (redZLoc45 q c₁) ^ 2 := by
    simp only [A₂, map_sub, map_pow, map_mul, map_ofNat, hqk_mod k hk, mul_zero, zero_mul,
      sub_zero]
  have hA₂_nz : redZLoc45 q A₂ ≠ 0 := by
    rw [hA₂_mod]
    exact pow_ne_zero 2 hc₁_nz
  obtain ⟨A2_inv, hA2_inv_coe, hA2_inv_mul, _⟩ := hzloc_inv A₂ hA₂_nz
  let B : ℚ := (q : ℚ) ^ (3 * k) * b₁ ^ 2
  have hs₁_eq : s₁ = (c₁ : ℚ) / (q : ℚ) ^ k := by
    have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    have hc1 : (c₁ : ℚ) = (q : ℚ) ^ k * s₁ := hc₁_eq
    field_simp
    linarith
  have hs₂_eq : s₂ = (c₀ : ℚ) / (q : ℚ) ^ k := by
    have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    have hc0 : (c₀ : ℚ) = (q : ℚ) ^ k * s₂ := hc₀_eq
    field_simp
    linarith
  have hB_quad0 : (A₂ : ℚ) * B ^ 2 + (A₁ : ℚ) * B + (A₀ : ℚ) = 0 := by
    have hident : (2 * b₁ * b₀) ^ 2 - 4 * b₁ ^ 2 * b₀ ^ 2 = 0 := by ring
    rw [h2b₁b₀, hb₀_sq] at hident
    have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    have hdiff : (A₂ : ℚ) * B ^ 2 + (A₁ : ℚ) * B + (A₀ : ℚ) =
        (q : ℚ) ^ (8 * k) *
          ((20 + s₁ * q₀ - s₂ * q₁) ^ 2 - 4 * b₁ ^ 2 * (25 - s₂ * q₀)) := by
      dsimp only [A₂, A₁, A₀, W_A, Q₁_A, U_A, B, q₀, q₁]
      push_cast
      rw [hqA_coe, hs₁_eq, hs₂_eq]
      have hp2 : (q : ℚ) ^ (2 * k) = ((q : ℚ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
      have hp3 : (q : ℚ) ^ (3 * k) = ((q : ℚ) ^ k) ^ 3 := by rw [← pow_mul, mul_comm 3 k]
      have hp4 : (q : ℚ) ^ (4 * k) = ((q : ℚ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm 4 k]
      have hp8 : (q : ℚ) ^ (8 * k) = ((q : ℚ) ^ k) ^ 8 := by rw [← pow_mul, mul_comm 8 k]
      rw [hp2, hp3, hp4, hp8]
      simp only [hcoe2, hcoe4, hcoe5, hcoe10, hcoe20, hcoe25]
      field_simp
      ring
    rw [hdiff, hident, mul_zero]
  have hB_monic : B ^ 2 + ((A₁ * A2_inv : ZLoc45 q) : ℚ) * B +
      ((A₀ * A2_inv : ZLoc45 q) : ℚ) = 0 := by
    have hmul := congrArg (· * (A2_inv : ℚ)) hB_quad0
    have hA2_1 : (A₂ : ℚ) * (A2_inv : ℚ) = 1 := by
      have := congrArg (fun z : ZLoc45 q => (z : ℚ)) hA2_inv_mul
      simpa using this
    push_cast
    linear_combination hmul - B ^ 2 * hA2_1
  have hB_mem : B ∈ ZLoc45 q := hquad_int B (A₁ * A2_inv) (A₀ * A2_inv) hB_monic
  let B_loc : ZLoc45 q := ⟨B, hB_mem⟩
  obtain ⟨c1_inv, _, hc1_mul, hc1_inv_mod⟩ := hzloc_inv c₁ hc₁_nz
  let α_loc : ZLoc45 q → ZLoc45 q := fun r => q_A ^ k * r ^ 2 - c₁ * r + c₀
  let α'_loc : ZLoc45 q → ZLoc45 q := fun r => 2 * q_A ^ k * r - c₁
  have hα'_inv : ∀ r : ZLoc45 q, ∃ d : ZLoc45 q, α'_loc r * d = 1 := by
    intro r
    have hmod : redZLoc45 q (α'_loc r) = -redZLoc45 q c₁ := by
      simp only [α'_loc, map_sub, map_mul, map_ofNat, hqk_mod k hk, mul_zero, zero_mul,
        zero_sub]
    have hnz : redZLoc45 q (α'_loc r) ≠ 0 := by
      rw [hmod]
      exact neg_ne_zero.mpr hc₁_nz
    obtain ⟨d, _, hd, _⟩ := hzloc_inv (α'_loc r) hnz
    exact ⟨d, hd⟩
  have hnewton_step : ∀ r δ d : ZLoc45 q, α'_loc r * d = 1 →
      α_loc (r - δ * d) = α_loc r - δ + q_A ^ k * (δ * d) ^ 2 := by
    intro r δ d hd
    dsimp only [α_loc, α'_loc] at hd ⊢
    linear_combination -δ * hd
  let r₀ : ZLoc45 q := c₀ * c1_inv
  let u₀ : ZLoc45 q := r₀ ^ 2
  have hα₀ : α_loc r₀ = q_A ^ k * u₀ := by
    dsimp only [α_loc, r₀, u₀]
    have hc1r0 : c₁ * (c₀ * c1_inv) = c₀ := by
      calc c₁ * (c₀ * c1_inv) = c₀ * (c₁ * c1_inv) := by ring
        _ = c₀ * 1 := by rw [hc1_mul]
        _ = c₀ := mul_one c₀
    linear_combination -hc1r0
  obtain ⟨d₀, hd₀⟩ := hα'_inv r₀
  let r₁ : ZLoc45 q := r₀ - q_A ^ k * u₀ * d₀
  let u₁ : ZLoc45 q := (u₀ * d₀) ^ 2
  have hα₁ : α_loc r₁ = q_A ^ (3 * k) * u₁ := by
    have hst := hnewton_step r₀ (q_A ^ k * u₀) d₀ hd₀
    rw [hα₀] at hst
    have hpow : q_A ^ k * (q_A ^ k * u₀ * d₀) ^ 2 = q_A ^ (3 * k) * u₁ := by
      dsimp only [u₁]
      rw [show 3 * k = k + (k + k) by omega, pow_add, pow_add]
      ring
    calc α_loc r₁
        = q_A ^ k * u₀ - q_A ^ k * u₀ + q_A ^ k * (q_A ^ k * u₀ * d₀) ^ 2 := hst
      _ = q_A ^ (3 * k) * u₁ := by rw [sub_self, zero_add, hpow]
  obtain ⟨d₁, hd₁⟩ := hα'_inv r₁
  let r₂ : ZLoc45 q := r₁ - q_A ^ (3 * k) * u₁ * d₁
  let u₂ : ZLoc45 q := (u₁ * d₁) ^ 2
  have hα₂ : α_loc r₂ = q_A ^ (7 * k) * u₂ := by
    have hst := hnewton_step r₁ (q_A ^ (3 * k) * u₁) d₁ hd₁
    rw [hα₁] at hst
    have hpow : q_A ^ k * (q_A ^ (3 * k) * u₁ * d₁) ^ 2 = q_A ^ (7 * k) * u₂ := by
      dsimp only [u₂]
      rw [show 7 * k = k + (3 * k + 3 * k) by omega, pow_add, pow_add]
      ring
    calc α_loc (r₁ - q_A ^ (3 * k) * u₁ * d₁)
        = q_A ^ (3 * k) * u₁ - q_A ^ (3 * k) * u₁ + q_A ^ k * (q_A ^ (3 * k) * u₁ * d₁) ^ 2 := hst
      _ = q_A ^ (7 * k) * u₂ := by rw [sub_self, zero_add, hpow]
  have hr₂_mod : redZLoc45 q r₂ = redZLoc45 q c₀ * (redZLoc45 q c₁)⁻¹ := by
    have hk3 : 1 ≤ 3 * k := by omega
    simp only [r₂, r₁, r₀, map_sub, map_mul, hqk_mod k hk, hqk_mod (3 * k) hk3,
      zero_mul, sub_zero, hc1_inv_mod]
  let Q_r2 : ZLoc45 q :=
    5 * q_A ^ (3 * k) * r₂ ^ 3 + 5 * q_A ^ (2 * k) * c₁ * r₂ ^ 2 +
      (5 * q_A ^ k * c₁ ^ 2 - 5 * q_A ^ (2 * k) * c₀ - 25 * q_A ^ (3 * k)) * r₂ +
      (U_A - B_loc)
  have ha_eval_r2 : (q : ℚ) ^ k * a.eval (r₂ : ℚ) = (q : ℚ) ^ (7 * k) * (u₂ : ℚ) := by
    have hα₂Q := congrArg (fun z : ZLoc45 q => (z : ℚ)) hα₂
    rw [ha_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    dsimp only [α_loc] at hα₂Q
    push_cast at hα₂Q ⊢
    rw [hqA_coe] at hα₂Q
    rw [hs₁_eq, hs₂_eq]
    calc (q : ℚ) ^ k * ((r₂ : ℚ) ^ 2 - (c₁ : ℚ) / (q : ℚ) ^ k * (r₂ : ℚ) + (c₀ : ℚ) / (q : ℚ) ^ k)
        = (q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ) := by
            field_simp
      _ = (q : ℚ) ^ (7 * k) * (u₂ : ℚ) := hα₂Q
  have hQ_eval_r2 : (q : ℚ) ^ (3 * k) * q_exp.eval (r₂ : ℚ) = (Q_r2 : ℚ) := by
    dsimp only [Q_r2, U_A, B_loc, B, q_exp, q₂, q₁, q₀]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    rw [hqA_coe, hs₁_eq, hs₂_eq]
    have hqk : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    have hp2 : (q : ℚ) ^ (2 * k) = ((q : ℚ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    have hp3 : (q : ℚ) ^ (3 * k) = ((q : ℚ) ^ k) ^ 3 := by rw [← pow_mul, mul_comm 3 k]
    rw [hp2, hp3]
    simp only [hcoe5, hcoe10, hcoe25]
    field_simp
  let y₂_Q : ℚ := b₁ * (r₂ : ℚ) + b₀
  have hy₂_sq_Q : y₂_Q ^ 2 =
      (curvePoly45 ℚ).eval (r₂ : ℚ) - (q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ) := by
    have hev := congrArg (Polynomial.eval (r₂ : ℚ)) hF_sub_b
    have hb_ev : b.eval (r₂ : ℚ) = y₂_Q := by
      rw [hb_eq]
      simp [y₂_Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hb_ev] at hev
    have h4k : (q : ℚ) ^ (4 * k) ≠ 0 := pow_ne_zero (4 * k) hq_ne0_Q
    have hprod : (q : ℚ) ^ (4 * k) * ((curvePoly45 ℚ).eval (r₂ : ℚ) - y₂_Q ^ 2) =
        (q : ℚ) ^ (4 * k) * ((q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ)) := by
      calc (q : ℚ) ^ (4 * k) * ((curvePoly45 ℚ).eval (r₂ : ℚ) - y₂_Q ^ 2)
          = (q : ℚ) ^ (4 * k) * (a.eval (r₂ : ℚ) * q_exp.eval (r₂ : ℚ)) := by rw [hev]
        _ = ((q : ℚ) ^ k * a.eval (r₂ : ℚ)) * ((q : ℚ) ^ (3 * k) * q_exp.eval (r₂ : ℚ)) := by
            rw [show 4 * k = k + 3 * k by omega, pow_add]; ring
        _ = ((q : ℚ) ^ (7 * k) * (u₂ : ℚ)) * (Q_r2 : ℚ) := by rw [ha_eval_r2, hQ_eval_r2]
        _ = (q : ℚ) ^ (4 * k) * ((q : ℚ) ^ (3 * k) * (u₂ : ℚ) * (Q_r2 : ℚ)) := by
            rw [show 7 * k = 4 * k + 3 * k by omega, pow_add]; ring
    have hcancel := mul_left_cancel₀ h4k hprod
    linarith
  let F_r2_loc : ZLoc45 q := 5 * (r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5)
  let y₂_sq_loc : ZLoc45 q := F_r2_loc - q_A ^ (3 * k) * u₂ * Q_r2
  have hy₂_quad : y₂_Q ^ 2 + ((0 : ZLoc45 q) : ℚ) * y₂_Q + ((-y₂_sq_loc : ZLoc45 q) : ℚ) = 0 := by
    have hF_coe : (F_r2_loc : ℚ) = (curvePoly45 ℚ).eval (r₂ : ℚ) := by
      dsimp only [F_r2_loc]
      simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      push_cast
      simp only [hcoe4, hcoe5]
    dsimp only [y₂_sq_loc]
    push_cast
    rw [hF_coe, hqA_coe]
    linarith [hy₂_sq_Q]
  have hy₂_mem : y₂_Q ∈ ZLoc45 q := hquad_int y₂_Q 0 (-y₂_sq_loc) hy₂_quad
  let y₂ : ZLoc45 q := ⟨y₂_Q, hy₂_mem⟩
  let e_rat : ℚ := b₁ * ((q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) + (c₀ : ℚ))
  have hk11 : 11 * k = 1 + (11 * k - 1) := by omega
  let e_sq_loc : ZLoc45 q := q_A * (B_loc * q_A ^ (11 * k - 1) * u₂ ^ 2)
  have he_sq_eq : e_rat ^ 2 = (e_sq_loc : ℚ) := by
    have hα₂Q := congrArg (fun z : ZLoc45 q => (z : ℚ)) hα₂
    dsimp only [α_loc] at hα₂Q
    push_cast at hα₂Q
    rw [hqA_coe] at hα₂Q
    have he_eq' : e_rat = b₁ * ((q : ℚ) ^ (7 * k) * (u₂ : ℚ)) := by
      dsimp only [e_rat]
      rw [hα₂Q]
    have hp14 : (q : ℚ) ^ (14 * k) = (q : ℚ) ^ (3 * k) * ((q : ℚ) * (q : ℚ) ^ (11 * k - 1)) := by
      have hp11 : (q : ℚ) ^ (11 * k) = (q : ℚ) * (q : ℚ) ^ (11 * k - 1) := by
        conv_lhs => rw [hk11]
        rw [pow_add, pow_one]
      rw [show 14 * k = 3 * k + 11 * k by omega, pow_add, hp11]
    dsimp only [e_sq_loc, B_loc, B]
    push_cast
    rw [hqA_coe, he_eq']
    calc (b₁ * ((q : ℚ) ^ (7 * k) * (u₂ : ℚ))) ^ 2
        = b₁ ^ 2 * ((q : ℚ) ^ (14 * k)) * (u₂ : ℚ) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, show 7 * k * 2 = 14 * k by omega]; ring
      _ = b₁ ^ 2 * ((q : ℚ) ^ (3 * k) * ((q : ℚ) * (q : ℚ) ^ (11 * k - 1))) * (u₂ : ℚ) ^ 2 := by
            rw [hp14]
      _ = (q : ℚ) * ((q : ℚ) ^ (3 * k) * b₁ ^ 2 * (q : ℚ) ^ (11 * k - 1) * (u₂ : ℚ) ^ 2) := by
            ring
  have he_quad : e_rat ^ 2 + ((0 : ZLoc45 q) : ℚ) * e_rat + ((-e_sq_loc : ZLoc45 q) : ℚ) = 0 := by
    push_cast
    linarith [he_sq_eq]
  have he_mem : e_rat ∈ ZLoc45 q := hquad_int e_rat 0 (-e_sq_loc) he_quad
  let e_rem : ZLoc45 q := ⟨e_rat, he_mem⟩
  have he_rem_mod : redZLoc45 q e_rem = 0 := by
    have he_sq_loc : e_rem ^ 2 = e_sq_loc := by
      apply Subtype.ext
      push_cast
      exact he_sq_eq
    have hmod_sq : (redZLoc45 q e_rem) ^ 2 = 0 := by
      rw [← map_pow, he_sq_loc]
      dsimp only [e_sq_loc]
      rw [map_mul, hqA_mod, zero_mul]
    exact sq_eq_zero_iff.mp hmod_sq
  exact ⟨r₂, y₂, e_rem, hr₂_mod, rfl, rfl, he_rem_mod⟩

end SingmastersConjecture
