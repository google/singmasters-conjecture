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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.CantorHelpers
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Deg4Reduction

/-!
# Coprime Degree-2 CRT and Degree-4 Kummer Formula (Pillar 5)

Proves `kummer45_coprime_deg2_crt_and_deg4`: nonvanishing of the resultant `R`, curve relations,
and projective equality of `kummer45CoprimeU4` with `kummerVec45 (cantorAdd45 D (±E))`.
-/

@[expose] public section

namespace SingmastersConjecture

section

open Polynomial

private lemma crt_unpack_deg2_aux (a b : (ℚ)[X]) (hred : IsMumfordRed45 a b)
    (hdeg : a.natDegree = 2) :
    let u₁ := -a.coeff 1; let u₂ := a.coeff 0; let v₁ := b.coeff 1; let v₀ := b.coeff 0
    a = X ^ 2 - C u₁ * X + C u₂ ∧ b = C v₁ * X + C v₀ ∧
    2 * v₁ * v₀ = 5 * (u₁ ^ 4 - 3 * u₁ ^ 2 * u₂ + u₂ ^ 2 - 5 * u₁ ^ 2 + 5 * u₂ + 4) -
      u₁ * v₁ ^ 2 ∧
    v₀ ^ 2 = 5 * (-u₁ ^ 3 * u₂ + 2 * u₁ * u₂ ^ 2 + 5 * u₁ * u₂ + 5) + u₂ * v₁ ^ 2 := by
  dsimp only; set u₁ := -a.coeff 1; set u₂ := a.coeff 0; set v₁ := b.coeff 1; set v₀ := b.coeff 0
  obtain ⟨ha_eq, hb_eq⟩ := deg2_poly_form_45 (D := (a, b)) hred hdeg
  dsimp only at ha_eq hb_eq
  let q₂ : ℚ := 5 * u₁; let q₁ : ℚ := 5 * u₁ ^ 2 - 5 * u₂ - 25
  let q₀ : ℚ := u₁ * q₁ - u₂ * q₂ - v₁ ^ 2
  let q := C 5 * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀
  have hrem : (curvePoly45 ℚ - b ^ 2) - a * q =
      C (5 * (u₁ ^ 4 - 3 * u₁ ^ 2 * u₂ + u₂ ^ 2 - 5 * u₁ ^ 2 + 5 * u₂ + 4) - u₁ * v₁ ^ 2 -
        2 * v₁ * v₀) * X +
      C (5 * (-u₁ ^ 3 * u₂ + 2 * u₁ * u₂ ^ 2 + 5 * u₁ * u₂ + 5) + u₂ * v₁ ^ 2 - v₀ ^ 2) := by
    rw [ha_eq, hb_eq]; simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, u₁, u₂, v₁, v₀, map_add,
      map_sub, map_mul, map_pow, map_ofNat, map_neg]; ring
  have hdeg_lt : ((curvePoly45 ℚ - b ^ 2) - a * q).degree < a.degree := by
    rw [hrem, degree_eq_natDegree hred.1.ne_zero, hdeg]
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_mul_le _ _).trans_lt (by
      calc (C _).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
        _ < 2 := by decide)) (degree_C_le.trans_lt (by decide)))
  have hzero := eq_zero_of_dvd_of_degree_lt (dvd_sub hred.2.2.2 (dvd_mul_right a q)) hdeg_lt
  rw [hrem] at hzero
  have hc1 := congrArg (coeff · 1) hzero; have hc0 := congrArg (coeff · 0) hzero
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc1 hc0; norm_num at hc1 hc0
  exact ⟨ha_eq, hb_eq, by linarith only [hc1], by linarith only [hc0]⟩

private lemma crt_deg4_extract_aux (A H : (ℚ)[X]) (hA_mon : A.Monic) (hA_deg : A.natDegree = 4)
    (hH_deg : H.natDegree ≤ 3) (hA_dvd : A ∣ curvePoly45 ℚ - H ^ 2) :
    let E₁ := -A.coeff 3; let E₂ := A.coeff 2; let c₃ := H.coeff 3; let c₂ := H.coeff 2
    let c₁ := H.coeff 1; let z₁ := c₃ ^ 2; let z₂ := 5 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest := -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ -
      4 * E₂ * c₂ * c₃ + 25 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let z₄ := W ^ 2 + 5 * rest
    ∃ (a_new : (ℚ)[X]) (α : ℚ), a_new = polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A) ∧ α ≠ 0 ∧
      ∀ t : Fin 4, α * kummerVec45 (a_new, (-H) %ₘ a_new) t = ![z₁, z₂, z₃, z₄] t := by
  dsimp only
  set E₁ := -A.coeff 3; set E₂ := A.coeff 2; set E₃ := -A.coeff 1; set E₄ := A.coeff 0
  set c₃ := H.coeff 3; set c₂ := H.coeff 2; set c₁ := H.coeff 1; set c₀ := H.coeff 0
  set z₁ := c₃ ^ 2; set z₂ := 5 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
  set z₃ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
  set W := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
  set rest := -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ -
    4 * E₂ * c₂ * c₃ + 25 + 2 * c₁ * c₂ - 10 * c₂ * c₃
  set z₄ := W ^ 2 + 5 * rest
  have hA_eq : A = X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄ := by
    ext n; rcases lt_or_ge n 5 with hn | hn
    · interval_cases n <;> simp [E₁, E₂, E₃, E₄, coeff_X_pow, coeff_X, coeff_C]
      have := hA_mon.coeff_natDegree; rwa [hA_deg] at this
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 4 by omega, show n ≠ 3 by omega,
        show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
  have hH_eq : H = C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
    ext n; rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [c₃, c₂, c₁, c₀, coeff_X_pow, coeff_X, coeff_C]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
  have hF_exp : curvePoly45 ℚ = 5 * X ^ 5 - 25 * X ^ 3 + 20 * X + 25 := by
    simp only [curvePoly45, polyF45]; ring
  rcases hA_dvd with ⟨Q', hQ'⟩
  have hQ'_ne : Q' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ'
    by_cases hc3 : c₃ = 0
    · have h5 := congrArg (coeff · 5) hQ'
      have hsq : (H ^ 2).natDegree < 5 := by
        rw [hH_eq, hc3, map_zero, zero_mul, zero_add]; compute_degree!
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hsq, sub_zero, hF_exp] at h5
      simp [coeff_X_pow, coeff_X] at h5
    · have h6 := congrArg (coeff · 6) hQ'
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [hF_exp]; compute_degree!), zero_sub,
        hH_eq] at h6
      set rl := C c₂ * X ^ 2 + C c₁ * X + C c₀
      have hrem : (2 * C c₃ * X ^ 3 * rl + rl ^ 2).natDegree < 6 := by
        dsimp only [rl]; compute_degree!
      have hsq : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) ^ 2 =
          C (c₃ ^ 2) * X ^ 6 + (2 * C c₃ * X ^ 3 * rl + rl ^ 2) := by
        dsimp [rl]; rw [C_pow]; ring
      rw [hsq, coeff_add, coeff_eq_zero_of_natDegree_lt hrem, add_zero, coeff_C_mul,
        coeff_X_pow_self, mul_one, coeff_zero] at h6
      exact pow_ne_zero 2 hc3 (neg_eq_zero.mp h6)
  have hQ'_deg : Q'.natDegree ≤ 2 := by
    have hFH_deg : (curvePoly45 ℚ - H ^ 2).natDegree ≤ 6 := by
      rw [hF_exp, hH_eq]; compute_degree!
    have hmul := natDegree_mul hA_mon.ne_zero hQ'_ne; rw [← hQ', hA_deg] at hmul; omega
  set q₂ := Q'.coeff 2; set q₁ := Q'.coeff 1; set q₀ := Q'.coeff 0
  have hQ'_eq : Q' = C q₂ * X ^ 2 + C q₁ * X + C q₀ := by
    ext n; rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [q₂, q₁, q₀, coeff_X_pow, coeff_X, coeff_C]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega,
        show n ≠ 0 by omega]
  have hrel : H ^ 2 - curvePoly45 ℚ = A * (-Q') := by linear_combination -hQ'
  have hexp : H ^ 2 - curvePoly45 ℚ - A * (-Q') =
      C (c₃ ^ 2 + q₂) * X ^ 6 + C (2 * c₃ * c₂ - 5 + q₁ - E₁ * q₂) * X ^ 5 +
      C (c₂ ^ 2 + 2 * c₃ * c₁ + q₀ - E₁ * q₁ + E₂ * q₂) * X ^ 4 +
      C (2 * c₃ * c₀ + 2 * c₂ * c₁ + 25 - E₁ * q₀ + E₂ * q₁ - E₃ * q₂) * X ^ 3 +
      C (c₁ ^ 2 + 2 * c₂ * c₀ + E₂ * q₀ - E₃ * q₁ + E₄ * q₂) * X ^ 2 +
      C (2 * c₁ * c₀ - 20 - E₃ * q₀ + E₄ * q₁) * X + C (c₀ ^ 2 - 25 + E₄ * q₀) := by
    rw [hH_eq, hF_exp, hA_eq, hQ'_eq]; simp only [map_add, map_sub, map_mul, map_pow,
      map_ofNat]; ring
  have h0 : _ = (0 : (ℚ)[X]) := sub_eq_zero.mpr hrel; rw [hexp] at h0
  have hc6 : c₃ ^ 2 + q₂ = 0 := by
    have h := congrArg (coeff · 6) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hc5 : 2 * c₃ * c₂ - 5 + q₁ - E₁ * q₂ = 0 := by
    have h := congrArg (coeff · 5) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hc4 : c₂ ^ 2 + 2 * c₃ * c₁ + q₀ - E₁ * q₁ + E₂ * q₂ = 0 := by
    have h := congrArg (coeff · 4) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h; exact h
  have hmQ' : -Q' = C z₁ * X ^ 2 - C z₂ * X + C z₃ := by
    have hq2 : q₂ = -z₁ := by dsimp only [z₁]; linarith only [hc6]
    have hq1 : q₁ = z₂ := by dsimp only [z₂]; linear_combination hc5 + E₁ * hc6
    have hq0 : q₀ = -z₃ := by dsimp only [z₃]; linear_combination hc4 + E₁ * hq1 - E₂ * hc6
    rw [hQ'_eq, hq2, hq1, hq0]; simp only [map_neg]; ring
  have hfac_red4 : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) ^ 2 -
      C (1 : ℚ) ^ 2 * curvePoly45 ℚ = (X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄) *
        (C z₁ * X ^ 2 - C z₂ * X + C z₃) := by
    rw [← hH_eq, ← hA_eq, ← hmQ', map_one, one_pow, one_mul]; exact hrel
  have hred4 := j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ 1 one_ne_zero
  dsimp only at hred4
  obtain ⟨_, a_new, ℓ, μ, ha_mon, ha_le, hℓ_ne, hμ_ne, hH_fac, hz_eq⟩ := hred4 (by
    dsimp only [z₁, z₂, z₃] at hfac_red4; simpa only [one_pow, mul_one] using hfac_red4)
  rw [← hH_eq, ← hA_eq, inv_one, map_one, one_mul] at hH_fac
  rw [← hH_eq, inv_one, map_one, one_mul] at hz_eq
  have hF_sub : curvePoly45 ℚ - H ^ 2 = A * (C (-ℓ) * a_new) := by
    rw [map_neg]; linear_combination -hH_fac
  have ha_new_eq : a_new = polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A) := by
    have hquot : (curvePoly45 ℚ - H ^ 2) / A = C (-ℓ) * a_new := mul_left_cancel₀ hA_mon.ne_zero
      (by rw [EuclideanDomain.mul_div_cancel' hA_mon.ne_zero ⟨C (-ℓ) * a_new, hF_sub⟩, hF_sub])
    rw [hquot]; exact (polyMonic45_C_mul (neg_ne_zero.mpr hℓ_ne) ha_mon).symm
  have ha_pos : a_new.natDegree = 1 ∨ a_new.natDegree = 2 := by
    by_contra h0; have hdeg_rhs : (A * (C (-ℓ) * a_new)).natDegree ≤ 4 := by
      have h1 : (C (-ℓ) * a_new).natDegree = 0 := by
        rw [natDegree_C_mul (neg_ne_zero.mpr hℓ_ne)]; omega
      rw [natDegree_mul hA_mon.ne_zero (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hℓ_ne))
        ha_mon.ne_zero), hA_deg, h1]
    by_cases hc3 : c₃ = 0
    · have h5 := congrArg (coeff · 5) hF_sub.symm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (A * (C (-ℓ) * a_new)).natDegree < 5),
        coeff_sub, hH_eq, hc3, map_zero, zero_mul, zero_add] at h5
      have hsq : ((C c₂ * X ^ 2 + C c₁ * X + C c₀) ^ 2).natDegree < 5 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt hsq, sub_zero, hF_exp] at h5
      simp [coeff_X_pow, coeff_X] at h5
    · have h6 := congrArg (coeff · 6) hF_sub.symm
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (A * (C (-ℓ) * a_new)).natDegree < 6),
        coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [hF_exp]; compute_degree!), zero_sub,
        hH_eq] at h6
      set r_l := C c₂ * X ^ 2 + C c₁ * X + C c₀
      have hrem : (2 * C c₃ * X ^ 3 * r_l + r_l ^ 2).natDegree < 6 := by
        dsimp only [r_l]; compute_degree!
      have hsq : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) ^ 2 =
          C (c₃ ^ 2) * X ^ 6 + (2 * C c₃ * X ^ 3 * r_l + r_l ^ 2) := by
        dsimp [r_l]; rw [C_pow]; ring
      rw [hsq, coeff_add, coeff_eq_zero_of_natDegree_lt hrem, add_zero, coeff_C_mul,
        coeff_X_pow_self, mul_one] at h6
      exact pow_ne_zero 2 hc3 (neg_eq_zero.mp h6.symm)
  refine ⟨a_new, μ, ha_new_eq, hμ_ne, fun t => ?_⟩
  have hS : (![1, 1, 1, 5] : Fin 4 → ℚ) t * rkummerRat45 a_new ((-H) %ₘ a_new) t =
      kummerVec45 (a_new, (-H) %ₘ a_new) t := by
    rcases ha_pos with hd | hd <;> fin_cases t <;>
      (simp [rkummerRat45, kummerVec45, hd]; try ring)
  have hzt := hz_eq t
  rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS
    change z₁ = _ at hzt; change _ = z₁; rw [← hS, ← hzt]
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS
    change 5 * (1 : ℚ) ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2 = _ at hzt; change _ = z₂
    rw [← hS, ← hzt]; dsimp only [z₂]; ring
  · change (1 : ℚ) * _ = _ at hS; rw [one_mul] at hS
    change c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * (5 * (1 : ℚ) ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2) -
      E₂ * c₃ ^ 2 = _ at hzt; change _ = z₃
    rw [← hS, ← hzt]; dsimp only [z₃, z₂]; ring
  · change (5 : ℚ) * _ = _ at hS
    change (E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2) ^ 2 / (5 * (1 : ℚ) ^ 2) +
      (-E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * (1 : ℚ) ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * (1 : ℚ) ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃) = _ at hzt
    change _ = z₄
    rw [← hS, mul_left_comm, ← hzt]; dsimp only [z₄, W, rest]; field_simp

end

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Explicit CRT and degree-4 Kummer formula for coprime degree-2 reduced Mumford divisors. -/
theorem kummer45_coprime_deg2_crt_and_deg4 (D E : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hE : IsMumfordRed45 E.1 E.2)
    (hdegD : D.1.natDegree = 2) (hdegE : E.1.natDegree = 2)
    (hcop : IsCoprime D.1 E.1) :
    let s₁ : ℚ := -D.1.coeff 1
    let s₂ : ℚ := D.1.coeff 0
    let b₁ : ℚ := D.2.coeff 1
    let b₀ : ℚ := D.2.coeff 0
    let t₁ : ℚ := -E.1.coeff 1
    let t₂ : ℚ := E.1.coeff 0
    let d₁ : ℚ := E.2.coeff 1
    let d₀ : ℚ := E.2.coeff 0
    let R : ℚ := (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2
    R ≠ 0 ∧
    2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) - s₁ * b₁ ^ 2 ∧
    b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2 ∧
    2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ + 4) - t₁ * d₁ ^ 2 ∧
    d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2 ∧
    ∃ rp rm : ℚ, rp ≠ 0 ∧ rm ≠ 0 ∧
      (∀ i : Fin 4, kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 i =
        rp * kummerVec45 (cantorAdd45 D E) i) ∧
      (∀ i : Fin 4, kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) i =
        rm * kummerVec45 (cantorAdd45 D (cantorNeg45 E)) i) :=
  by
  open Polynomial in
  have hU4_scale : ∀ (R A₂ A₃ C₁ C₂ C₃ : ℚ), R ≠ 0 →
      (C₃ ^ 2 = R ^ 2 * (C₃ / R) ^ 2) ∧
      (A₃ * C₃ ^ 2 - 2 * C₂ * C₃ + 5 * R ^ 2 =
        R ^ 2 * (5 - 2 * (C₃ / R) * (C₂ / R) - (-A₃) * (C₃ / R) ^ 2)) ∧
      ((A₃ ^ 2 - A₂) * C₃ ^ 2 - 2 * A₃ * C₂ * C₃ + 5 * A₃ * R ^ 2 + 2 * C₁ * C₃ + C₂ ^ 2 =
        R ^ 2 * ((C₂ / R) ^ 2 + 2 * (C₃ / R) * (C₁ / R) -
          (-A₃) * (5 - 2 * (C₃ / R) * (C₂ / R) - (-A₃) * (C₃ / R) ^ 2) - A₂ * (C₃ / R) ^ 2)) ∧
      ((A₂ * C₃ ^ 2 - A₃ * C₂ * C₃ - C₁ * C₃ + C₂ ^ 2) ^ 2 / R ^ 2 +
          5 * (A₂ * A₃ * C₃ ^ 2 - 4 * A₂ * C₂ * C₃ + 5 * A₂ * R ^ 2 +
            A₃ * C₂ ^ 2 + 5 * A₃ * C₃ ^ 2 + 2 * C₁ * C₂ - 10 * C₂ * C₃ + 25 * R ^ 2) =
        R ^ 2 * (((-A₃) * (C₂ / R) * (C₃ / R) + A₂ * (C₃ / R) ^ 2 - (C₁ / R) * (C₃ / R) +
          (C₂ / R) ^ 2) ^ 2 +
          5 * (-(-A₃) * A₂ * (C₃ / R) ^ 2 - (-A₃) * (C₂ / R) ^ 2 - 5 * (-A₃) * (C₃ / R) ^ 2 +
            5 * A₂ - 4 * A₂ * (C₂ / R) * (C₃ / R) + 25 + 2 * (C₁ / R) * (C₂ / R) -
            10 * (C₂ / R) * (C₃ / R)))) := fun R A₂ A₃ C₁ C₂ C₃ hR =>
    ⟨by field_simp [hR], by field_simp [hR]; ring, by field_simp [hR]; ring,
      by field_simp [hR]; ring⟩
  dsimp only
  set s₁ := -D.1.coeff 1; set s₂ := D.1.coeff 0; set b₁ := D.2.coeff 1; set b₀ := D.2.coeff 0
  set t₁ := -E.1.coeff 1; set t₂ := E.1.coeff 0; set d₁ := E.2.coeff 1; set d₀ := E.2.coeff 0
  set al₁ := t₁ - s₁; set al₀ := s₂ - t₂; set R := al₁ ^ 2 * s₂ + al₁ * al₀ * s₁ + al₀ ^ 2
  rcases crt_unpack_deg2_aux D.1 D.2 hD hdegD with ⟨hD1_eq, hD2_eq, hD_eq1, hD_eq2⟩
  rcases crt_unpack_deg2_aux E.1 E.2 hE hdegE with ⟨hE1_eq, hE2_eq, hE_eq1, hE_eq2⟩
  change D.1 = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ at hD1_eq
  change D.2 = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ at hD2_eq
  change E.1 = Polynomial.X ^ 2 - Polynomial.C t₁ * Polynomial.X + Polynomial.C t₂ at hE1_eq
  change E.2 = Polynomial.C d₁ * Polynomial.X + Polynomial.C d₀ at hE2_eq
  let U₂ := Polynomial.C al₁ * Polynomial.X - Polynomial.C (al₀ + al₁ * s₁)
  let U₁ := Polynomial.C (-al₁) * Polynomial.X + Polynomial.C (al₀ + al₁ * t₁)
  have hbez_R : U₁ * D.1 + U₂ * E.1 = Polynomial.C R := by
    rw [hD1_eq, hE1_eq]; dsimp only [U₁, U₂, R, al₁, al₀]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg]; ring
  have hR_ne : R ≠ 0 := fun hR0 => by
    rw [hR0, map_zero] at hbez_R
    have hdvd_U2 : D.1 ∣ -U₂ := hcop.dvd_of_dvd_mul_left ⟨U₁, by linear_combination -hbez_R⟩
    have hdeg_U2 : (-U₂).degree < D.1.degree := by
      rw [Polynomial.degree_eq_natDegree hD.1.ne_zero, hdegD, Polynomial.degree_neg]
      dsimp only [U₂]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt ((Polynomial.degree_mul_le _ _).trans_lt
        (by calc (Polynomial.C al₁).degree + Polynomial.X.degree ≤ 0 + 1 :=
              add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
            _ < 2 := by decide)) (Polynomial.degree_C_le.trans_lt (by decide)))
    have hU2_zero := neg_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_U2 hdeg_U2)
    have hal1 : al₁ = 0 := by simpa [U₂] using congrArg (·.coeff 1) hU2_zero
    have hal0 : al₀ = 0 := by simpa [U₂, hal1] using congrArg (·.coeff 0) hU2_zero
    have hDE_eq : D.1 = E.1 := by
      rw [hD1_eq, hE1_eq, show t₁ = s₁ by dsimp [al₁] at hal1; linarith,
        show t₂ = s₂ by dsimp [al₀] at hal0; linarith]
    rw [hDE_eq] at hcop
    have := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_self.mp hcop); omega
  have hR_inv : Polynomial.C R⁻¹ * Polynomial.C R = (1 : Polynomial ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
  have hR_inv' : Polynomial.C R * Polynomial.C R⁻¹ = (1 : Polynomial ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ hR_ne, map_one]
  have hcantor_eps : ∀ eps : ℚ, eps ^ 2 = 1 → ∃ r : ℚ, r ≠ 0 ∧ ∀ i : Fin 4,
      kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps i =
        r * kummerVec45 (cantorAdd45 D (E.1, Polynomial.C eps * E.2)) i := fun eps heps => by
    set E' := (E.1, Polynomial.C eps * E.2)
    set p₁ := al₁ * b₀ - al₀ * b₁; set p₀ := -al₁ * s₂ * b₁ - (al₀ + al₁ * s₁) * b₀
    set q₁ := -al₁ * d₀ + al₀ * d₁; set q₀ := al₁ * t₂ * d₁ + (al₀ + al₁ * t₁) * d₀
    set A₃ := -(s₁ + t₁); set A₂ := s₂ + t₂ + s₁ * t₁
    set C₃ := p₁ + eps * q₁; set C₂ := (p₀ - t₁ * p₁) + eps * (q₀ - s₁ * q₁)
    set C₁ := (t₂ * p₁ - t₁ * p₀) + eps * (s₂ * q₁ - s₁ * q₀); set C₀ := t₂ * p₀ + eps * s₂ * q₀
    set A := D.1 * E.1; have hA_mon : A.Monic := hD.1.mul hE.1
    have hA_deg : A.natDegree = 4 := by
      rw [Polynomial.natDegree_mul hD.1.ne_zero hE.1.ne_zero, hdegD, hdegE]
    have hA_expand : A = Polynomial.X ^ 4 + Polynomial.C A₃ * Polynomial.X ^ 3 +
        Polynomial.C A₂ * Polynomial.X ^ 2 + Polynomial.C (-(s₁ * t₂ + s₂ * t₁)) * Polynomial.X +
        Polynomial.C (s₂ * t₂) := by
      dsimp only [A, A₃, A₂]; rw [hD1_eq, hE1_eq]; simp only [map_add, map_mul, map_neg]; ring
    have hA_c3 : -A.coeff 3 = -A₃ := by rw [hA_expand]; simp [Polynomial.coeff_X_pow]
    have hA_c2 : A.coeff 2 = A₂ := by rw [hA_expand]; simp [Polynomial.coeff_X_pow]
    set P_lin := Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
    set Q_lin := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    set H := Polynomial.C R⁻¹ * (E.1 * P_lin + Polynomial.C eps * D.1 * Q_lin)
    have hH_expand : H = Polynomial.C (C₃ / R) * Polynomial.X ^ 3 +
        Polynomial.C (C₂ / R) * Polynomial.X ^ 2 + Polynomial.C (C₁ / R) * Polynomial.X +
        Polynomial.C (C₀ / R) := by
      dsimp only [H, P_lin, Q_lin, C₃, C₂, C₁, C₀]; rw [hD1_eq, hE1_eq]
      simp only [div_eq_inv_mul, map_add, map_sub, map_mul]; ring
    have hH_deg : H.natDegree ≤ 3 := by rw [hH_expand]; compute_degree!
    have hH_c3 : H.coeff 3 = C₃ / R := by rw [hH_expand]; simp [Polynomial.coeff_X_pow]
    have hH_c2 : H.coeff 2 = C₂ / R := by rw [hH_expand]; simp [Polynomial.coeff_X_pow]
    have hH_c1 : H.coeff 1 = C₁ / R := by
      rw [hH_expand]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hp_rem : P_lin - U₂ * D.2 = Polynomial.C (-al₁ * b₁) * D.1 := by
      rw [hD1_eq, hD2_eq]; dsimp only [P_lin, U₂, p₁, p₀, al₁, al₀]
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    have hq_rem : Q_lin - U₁ * E.2 = Polynomial.C (al₁ * d₁) * E.1 := by
      rw [hE1_eq, hE2_eq]; dsimp only [Q_lin, U₁, q₁, q₀, al₁, al₀]
      simp only [map_add, map_sub, map_mul, map_neg]; ring
    have hD1_dvd_H : D.1 ∣ H - D.2 := ⟨Polynomial.C R⁻¹ *
      (Polynomial.C eps * Q_lin - U₁ * D.2 + Polynomial.C (-al₁ * b₁) * E.1), by
      have h1 : Polynomial.C R * (H - D.2) = D.1 * (Polynomial.C eps * Q_lin - U₁ * D.2 +
          Polynomial.C (-al₁ * b₁) * E.1) := by
        dsimp only [H]; rw [mul_sub, ← mul_assoc, hR_inv', one_mul]
        linear_combination D.2 * hbez_R + E.1 * hp_rem
      calc H - D.2 = (Polynomial.C R⁻¹ * Polynomial.C R) * (H - D.2) := by rw [hR_inv, one_mul]
        _ = Polynomial.C R⁻¹ * (Polynomial.C R * (H - D.2)) := mul_assoc _ _ _
        _ = _ := by rw [h1]; ring⟩
    have hE1_dvd_H : E.1 ∣ H - E'.2 := ⟨Polynomial.C R⁻¹ *
      (P_lin - Polynomial.C eps * U₂ * E.2 + Polynomial.C eps * Polynomial.C (al₁ * d₁) * D.1), by
      have h1 : Polynomial.C R * (H - E'.2) = E.1 * (P_lin - Polynomial.C eps * U₂ * E.2 +
          Polynomial.C eps * Polynomial.C (al₁ * d₁) * D.1) := by
        dsimp only [H, E']; rw [mul_sub, ← mul_assoc, hR_inv', one_mul]
        linear_combination (Polynomial.C eps * E.2) * hbez_R + (Polynomial.C eps * D.1) * hq_rem
      calc H - E'.2 = (Polynomial.C R⁻¹ * Polynomial.C R) * (H - E'.2) := by rw [hR_inv, one_mul]
        _ = Polynomial.C R⁻¹ * (Polynomial.C R * (H - E'.2)) := mul_assoc _ _ _
        _ = _ := by rw [h1]; ring⟩
    have hE'_dvd_F : E.1 ∣ curvePoly45 ℚ - E'.2 ^ 2 := by
      rw [show E'.2 ^ 2 = E.2 ^ 2 by dsimp [E']; rw [mul_pow, ← map_pow, heps, map_one, one_mul]]
      exact hE.2.2.2
    have hA_dvd_FH : A ∣ curvePoly45 ℚ - H ^ 2 := hcop.mul_dvd
      (by rw [show curvePoly45 ℚ - H ^ 2 = (curvePoly45 ℚ - D.2 ^ 2) - (H - D.2) * (H + D.2) by
        ring]; exact dvd_sub hD.2.2.2 (dvd_mul_of_dvd_left hD1_dvd_H _))
      (by rw [show curvePoly45 ℚ - H ^ 2 = (curvePoly45 ℚ - E'.2 ^ 2) - (H - E'.2) * (H + E'.2) by
        ring]; exact dvd_sub hE'_dvd_F (dvd_mul_of_dvd_left hE1_dvd_H _))
    have hE'_red : IsMumfordRed45 E'.1 E'.2 :=
      ⟨hE.1, hE.2.1, lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _))) hE.2.2.1, hE'_dvd_F⟩
    have hH_deg_lt : H.degree < A.degree := by
      rw [Polynomial.degree_eq_natDegree hA_mon.ne_zero, hA_deg]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega :
        H.natDegree < 4))
    have hcantor_eq : cantorAdd45 D E' =
        (polyMonic45 ((curvePoly45 ℚ - H ^ 2) / A), (-H) %ₘ polyMonic45 ((curvePoly45 ℚ -
          H ^ 2) / A)) := by
      have hS := cantor_spec45 hD hE'_red
      have hdd := (hcop.isUnit_of_dvd' hS.2.1 hS.2.2.1).mul (hcop.isUnit_of_dvd' hS.2.1 hS.2.2.1)
      have hdiv_assoc : Associated (A / (cantor_d45 D E' * cantor_d45 D E')) A := ⟨hdd.unit, by
        rw [mul_comm, IsUnit.unit_spec,
          EuclideanDomain.mul_div_cancel' hdd.ne_zero (mul_dvd_mul hS.2.1 hS.2.2.1)]⟩
      have ha3_eq : cantor_a3_45 D E' = A := by
        rw [cantor_a3_45, polyMonic45_eq_of_assoc (fun h0 => by
          rcases hdiv_assoc with ⟨u, hu⟩; rw [h0, zero_mul] at hu; exact hA_mon.ne_zero hu.symm)
          hdiv_assoc, polyMonic45_of_monic hA_mon]
      have hb3_eq : cantor_b3_45 D E' = H := by
        have h1d : D.1 / cantor_d45 D E' ∣ H - D.2 := dvd_trans ⟨cantor_d45 D E', by
          rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hS.1 hS.2.1).symm⟩ hD1_dvd_H
        have h2d : E'.1 / cantor_d45 D E' ∣ H - E'.2 := dvd_trans ⟨cantor_d45 D E', by
          rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hS.1 hS.2.2.1).symm⟩ hE1_dvd_H
        have huniq := cantor_b3_unique45 hD hE'_red H h1d h2d (ha3_eq ▸ hA_dvd_FH)
        rw [ha3_eq, modByMonic_eq_self_45 hA_mon hH_deg_lt] at huniq; exact huniq.symm
      rw [cantorAdd45_eq, ha3_eq, hb3_eq, if_neg (by omega : ¬ A.natDegree ≤ 2)]
    rcases crt_deg4_extract_aux A H hA_mon hA_deg hH_deg hA_dvd_FH with
      ⟨a_new, α, ha_new_eq, hα_ne, hvec⟩
    refine ⟨R ^ 2 * α, mul_ne_zero (pow_ne_zero 2 hR_ne) hα_ne, fun i => ?_⟩
    rw [hcantor_eq, ← ha_new_eq, mul_assoc, hvec i]
    dsimp only [kummer45CoprimeU4]; rw [hA_c3, hA_c2, hH_c3, hH_c2, hH_c1]
    rcases hU4_scale R A₂ A₃ C₁ C₂ C₃ hR_ne with ⟨hu0, hu1, hu2, hu3⟩
    fin_cases i <;> first | exact hu0 | exact hu1 | exact hu2 | exact hu3
  rcases hcantor_eps 1 (by norm_num) with ⟨rp, hrp, hvec_p⟩
  rcases hcantor_eps (-1) (by norm_num) with ⟨rm, hrm, hvec_m⟩
  rw [show (E.1, Polynomial.C (1 : ℚ) * E.2) = E by cases E; simp] at hvec_p
  rw [show (E.1, Polynomial.C (-1 : ℚ) * E.2) = cantorNeg45 E by
    cases E; simp [cantorNeg45]] at hvec_m
  exact ⟨hR_ne, hD_eq1, hD_eq2, hE_eq1, hE_eq2, rp, rm, hrp, hrm, hvec_p, hvec_m⟩

end SingmastersConjecture
