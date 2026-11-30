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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs
public import SingmastersConjecture.FourFive.HPolyDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_shared_root_deg2_case1_alg (r₁ r₂ y₁ y₂ : ℚ) (hr : r₁ ≠ r₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hF₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval r₁) (hF₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval r₂) :
    let a := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    let b₁ := Polynomial.C ((y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    let b₂ := Polynomial.C ((-y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    let H₁ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) *
      (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
    let H₂ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) *
      (Polynomial.X - Polynomial.C r₂) + Polynomial.C y₂
    let d₁ := rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2]
    let d₂ := rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2]
    (∀ i : Fin 4, d₁ i = 4 * (polyF45 ℚ).eval r₁ * rkummerRat45 ((Polynomial.X -
      Polynomial.C r₁) ^ 2) H₁ i) ∧
    (∀ i : Fin 4, d₂ i = 4 * (polyF45 ℚ).eval r₂ * rkummerRat45 ((Polynomial.X -
      Polynomial.C r₂) ^ 2) H₂ i) ∧
    (4 * (polyF45 ℚ).eval r₁ ≠ 0 ∧ 4 * (polyF45 ℚ).eval r₂ ≠ 0) ∧
    (∀ i j : Fin 4,
      d₁ i * d₂ j + d₁ j * d₂ i =
        2 * (r₁ - r₂) ^ 4 * rkummerBiquad45 i j (rkummerRat45 a b₁) (rkummerRat45 a b₂)) :=
by
  have hEvalf : ∀ r : ℚ, (polyF45 ℚ).eval r = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := by
    intro r
    simp only [polyF45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hEvalF : ∀ r : ℚ, (curvePoly45 ℚ).eval r = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) := by
    intro r
    simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat, hEvalf]
  have hDerivF : ∀ r : ℚ,
      (curvePoly45 ℚ).derivative.eval r = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
    intro r
    have hpoly : curvePoly45 ℚ =
        Polynomial.C (5 : ℚ) * Polynomial.X ^ 5 - Polynomial.C (25 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (20 : ℚ) * Polynomial.X + Polynomial.C (25 : ℚ) := by
      simp only [curvePoly45, polyF45, map_ofNat]
      ring
    rw [hpoly]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_one, add_zero]
    ring
  have hdbl : ∀ (r y : ℚ), y ≠ 0 → y ^ 2 = (curvePoly45 ℚ).eval r →
      let H := Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y)) *
        (Polynomial.X - Polynomial.C r) + Polynomial.C y
      4 * (polyF45 ℚ).eval r ≠ 0 ∧
      (∀ i : Fin 4,
        rkummerDeltaR45 ![0, 1, r, r ^ 2] i =
          4 * (polyF45 ℚ).eval r * rkummerRat45 ((Polynomial.X - Polynomial.C r) ^ 2) H i) ∧
      rkummerDeltaR45 ![0, 1, r, r ^ 2] =
        ![4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          8 * r * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          4 * r ^ 2 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16] := by
    intro r y hy hF
    dsimp only
    have hfr_eq : (polyF45 ℚ).eval r = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := hEvalf r
    have hysq : y ^ 2 = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) := by rw [hF, hEvalF]
    have hfr_ne : r ^ 5 - 5 * r ^ 3 + 4 * r + 5 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hysq
      exact pow_ne_zero 2 hy hysq
    have h4fr_ne : 4 * (polyF45 ℚ).eval r ≠ 0 := by
      rw [hfr_eq]
      exact mul_ne_zero (by norm_num) hfr_ne
    set a_r : Polynomial ℚ := (Polynomial.X - Polynomial.C r) ^ 2
    have ha_deg : a_r.natDegree = 2 := by
      simp only [a_r, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have ha_exp : a_r = Polynomial.X ^ 2 - Polynomial.C (2 * r) * Polynomial.X +
        Polynomial.C (r ^ 2) := by
      simp only [a_r, map_mul, map_ofNat, map_pow]
      ring
    have ha_c1 : a_r.coeff 1 = -(2 * r) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha_c0 : a_r.coeff 0 = r ^ 2 := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    set H := Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y)) *
      (Polynomial.X - Polynomial.C r) + Polynomial.C y
    have hH_c1 : H.coeff 1 = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y) := by
      simp only [H, hDerivF, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hvec0 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 0 = a₀ := fun _ _ _ _ => rfl
    have hvec1 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 1 = a₁ := fun _ _ _ _ => rfl
    have hvec2 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 2 = a₂ := fun _ _ _ _ => rfl
    have hvec3 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 3 = a₃ := fun _ _ _ _ => rfl
    have hdelta_eq : rkummerDeltaR45 ![0, 1, r, r ^ 2] =
        ![4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          8 * r * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          4 * r ^ 2 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5),
          r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16] := by
      ext i
      fin_cases i
      · change rkummerDelta1R45 ![0, 1, r, r ^ 2] = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5)
        simp only [rkummerDelta1R45, hvec0, hvec1, hvec2, hvec3]; ring
      · change rkummerDelta2R45 ![0, 1, r, r ^ 2] = 8 * r * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5)
        simp only [rkummerDelta2R45, hvec0, hvec1, hvec2, hvec3]; ring
      · change rkummerDelta3R45 ![0, 1, r, r ^ 2] = 4 * r ^ 2 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5)
        simp only [rkummerDelta3R45, hvec0, hvec1, hvec2, hvec3]; ring
      · change rkummerDelta4R45 ![0, 1, r, r ^ 2] =
          r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16
        simp only [rkummerDelta4R45, hvec0, hvec1, hvec2, hvec3]; ring
    refine ⟨h4fr_ne, ?_, hdelta_eq⟩
    intro i
    rw [hdelta_eq, hfr_eq]
    have hd0 : a_r.natDegree ≠ 0 := by omega
    have hd1 : a_r.natDegree ≠ 1 := by omega
    have hrat_eq : rkummerRat45 a_r H =
        ![1, 2 * r, r ^ 2,
          (1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2 -
            2 * r * ((2 * r) ^ 2 - r ^ 2 - 5)] := by
      rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos ha_deg, ha_c1, ha_c0, hH_c1, neg_neg]
    rw [hrat_eq]
    fin_cases i
    · change 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) * 1; ring
    · change 8 * r * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r +
        5) * (2 * r); ring
    · change 4 * r ^ 2 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r +
        5) * r ^ 2; ring
    · change r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16 =
        4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) *
          ((1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2 -
            2 * r * ((2 * r) ^ 2 - r ^ 2 - 5))
      have h2y : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
      have hsq_term : 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) *
          ((1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2) =
          (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 := by
        have h1 : (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2 =
            25 * (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 / (4 * y ^ 2) := by
          field_simp [hy]; ring
        rw [h1, hysq]
        set fr : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
        have hfr' : fr ≠ 0 := hfr_ne
        field_simp [hfr']
        ring
      calc r ^ 8 + 10 * r ^ 6 - 31 * r ^ 4 - 120 * r ^ 3 + 40 * r ^ 2 + 200 * r + 16
          = (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 -
              4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) * (2 * r * ((2 * r) ^ 2 - r ^ 2 - 5)) := by ring
        _ = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) *
              ((1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2) -
            4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) * (2 * r * ((2 * r) ^ 2 - r ^ 2 - 5)) := by
              rw [hsq_term]
        _ = 4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) *
              ((1 / 5 : ℚ) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) / (2 * y)) ^ 2 -
                2 * r * ((2 * r) ^ 2 - r ^ 2 - 5)) := by ring
  have hdbl1 := hdbl r₁ y₁ hy₁ hF₁
  have hdbl2 := hdbl r₂ y₂ hy₂ hF₂
  refine ⟨hdbl1.2.1, hdbl2.2.1, ⟨hdbl1.1, hdbl2.1⟩, ?_⟩
  set a := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
  set m₁ : ℚ := (y₂ - y₁) / (r₂ - r₁)
  set m₂ : ℚ := (-y₂ - y₁) / (r₂ - r₁)
  set b₁ := Polynomial.C m₁ * (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
  set b₂ := Polynomial.C m₂ * (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
  have ha_deg : a.natDegree = 2 := by
    simp only [a,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂),
      Polynomial.natDegree_X_sub_C]
  have ha_exp : a = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X +
      Polynomial.C (r₁ * r₂) := by
    simp only [a, map_add, map_mul]
    ring
  have ha_c1 : a.coeff 1 = -(r₁ + r₂) := by
    rw [ha_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have ha_c0 : a.coeff 0 = r₁ * r₂ := by
    rw [ha_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hb1_c1 : b₁.coeff 1 = m₁ := by
    simp only [b₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hb2_c1 : b₂.coeff 1 = m₂ := by
    simp only [b₂, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  set s₁ : ℚ := r₁ + r₂
  set s₂ : ℚ := r₁ * r₂
  set P : ℚ := s₁ * (s₁ ^ 2 - s₂ - 5)
  set x₄ : ℚ := (1 / 5 : ℚ) * m₁ ^ 2 - P
  set y₄ : ℚ := (1 / 5 : ℚ) * m₂ ^ 2 - P
  have ha_d0 : a.natDegree ≠ 0 := by omega
  have ha_d1 : a.natDegree ≠ 1 := by omega
  have hX_eq : rkummerRat45 a b₁ = ![1, s₁, s₂, x₄] := by
    rw [rkummerRat45, if_neg ha_d0, if_neg ha_d1, if_pos ha_deg, ha_c1, ha_c0, hb1_c1, neg_neg]
  have hY_eq : rkummerRat45 a b₂ = ![1, s₁, s₂, y₄] := by
    rw [rkummerRat45, if_neg ha_d0, if_neg ha_d1, if_pos ha_deg, ha_c1, ha_c0, hb2_c1, neg_neg]
  set Δ : ℚ := r₁ - r₂
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hr
  have hΔ' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  set f₁ : ℚ := r₁ ^ 5 - 5 * r₁ ^ 3 + 4 * r₁ + 5
  set f₂ : ℚ := r₂ ^ 5 - 5 * r₂ ^ 3 + 4 * r₂ + 5
  have hy1_sq : y₁ ^ 2 = 5 * f₁ := by rw [hF₁, hEvalF]
  have hy2_sq : y₂ ^ 2 = 5 * f₂ := by rw [hF₂, hEvalF]
  set p : ℚ := x₄ + y₄
  set w : ℚ := x₄ * y₄
  set U_num : ℚ := s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 10
  set P_num : ℚ := 2 * U_num
  set Q_f : ℚ := r₁ ^ 4 + r₁ ^ 3 * r₂ + r₁ ^ 2 * (r₂ ^ 2 - 5) + r₁ * (r₂ ^ 3 - 5 * r₂) +
    r₂ ^ 4 - 5 * r₂ ^ 2 + 4
  set W_num : ℚ := -20 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ + 20 * s₁ * s₂ + 100 * s₁ +
    s₂ ^ 4 + 10 * s₂ ^ 3 + 33 * s₂ ^ 2 + 40 * s₂ + 16
  have hΔ2 : Δ ^ 2 = s₁ ^ 2 - 4 * s₂ := by simp only [Δ, s₁, s₂]; ring
  have hm_sum : Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2) = 10 * (f₁ + f₂) := by
    have h1 : Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2) = 2 * (y₁ ^ 2 + y₂ ^ 2) := by
      simp only [m₁, m₂, Δ]
      field_simp [hΔ']
      ring
    rw [h1, hy1_sq, hy2_sq]; ring
  have hf_sum : f₁ + f₂ = s₁ ^ 5 - 5 * s₁ ^ 3 * s₂ + 5 * s₁ * s₂ ^ 2 - 5 * s₁ ^ 3 +
      15 * s₁ * s₂ + 4 * s₁ + 10 := by
    simp only [f₁, f₂, s₁, s₂]; ring
  have hQf_sym : Q_f = s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4 := by
    simp only [Q_f, s₁, s₂]; ring
  have hp : Δ ^ 2 * p = P_num := by
    have h1 : Δ ^ 2 * p = (1 / 5 : ℚ) * (Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) - 2 * Δ ^ 2 * P :=
      (fun (D' a' b' P' : ℚ) => show D' ^ 2 * (((1 / 5 : ℚ) * a' ^ 2 - P') +
        ((1 / 5 : ℚ) * b' ^ 2 - P')) =
        (1 / 5 : ℚ) * (D' ^ 2 * (a' ^ 2 + b' ^ 2)) - 2 * D' ^ 2 * P' by ring) Δ m₁ m₂ P
    rw [h1, hm_sum, hf_sum, hΔ2]
    have haux : ∀ t₁ t₂ : ℚ,
        (1 / 5 : ℚ) * (10 * (t₁ ^ 5 - 5 * t₁ ^ 3 * t₂ + 5 * t₁ * t₂ ^ 2 - 5 * t₁ ^ 3 +
          15 * t₁ * t₂ + 4 * t₁ + 10)) -
        2 * (t₁ ^ 2 - 4 * t₂) * (t₁ * (t₁ ^ 2 - t₂ - 5)) =
        2 * (t₁ * t₂ ^ 2 - 5 * t₁ * t₂ + 4 * t₁ + 10) := by intro t₁ t₂; ring
    exact haux s₁ s₂
  have hm_prod : Δ * (m₁ * m₂) = 5 * Q_f := by
    have hfdiff : f₁ - f₂ = Δ * Q_f := by simp only [f₁, f₂, Δ, Q_f]; ring
    have hnum : (y₂ - y₁) * (-y₂ - y₁) = 5 * (Δ * Q_f) := by
      calc (y₂ - y₁) * (-y₂ - y₁) = y₁ ^ 2 - y₂ ^ 2 := by ring
        _ = 5 * (f₁ - f₂) := by rw [hy1_sq, hy2_sq]; ring
        _ = 5 * (Δ * Q_f) := by rw [hfdiff]
    have h1 : m₁ * m₂ = 5 * (Δ * Q_f) / (r₂ - r₁) ^ 2 := by
      simp only [m₁, m₂]
      rw [div_mul_div_comm, hnum, sq]
    rw [h1]
    have hsq_eq : (r₂ - r₁) ^ 2 = Δ ^ 2 := by simp only [Δ]; ring
    rw [hsq_eq]
    field_simp [hΔ]
  have hw : Δ ^ 2 * w = W_num := by
    have hsq_prod : Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) = Q_f ^ 2 := by
      have h1 : Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) =
          ((1 / 5 : ℚ) * (Δ * (m₁ * m₂))) ^ 2 :=
        (fun (D' a' b' : ℚ) => show D' ^ 2 * (((1 / 5 : ℚ) * a' ^ 2) * ((1 / 5 : ℚ) * b' ^ 2)) =
          ((1 / 5 : ℚ) * (D' * (a' * b'))) ^ 2 by ring) Δ m₁ m₂
      rw [h1, hm_prod]
      exact (fun (q' : ℚ) => show ((1 / 5 : ℚ) * (5 * q')) ^ 2 = q' ^ 2 by ring) Q_f
    have h1 : Δ ^ 2 * w =
        Δ ^ 2 * (((1 / 5 : ℚ) * m₁ ^ 2) * ((1 / 5 : ℚ) * m₂ ^ 2)) -
        P * (1 / 5 : ℚ) * (Δ ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) + Δ ^ 2 * P ^ 2 :=
      (fun (D' a' b' P' : ℚ) => show D' ^ 2 * (((1 / 5 : ℚ) * a' ^ 2 -
        P') * ((1 / 5 : ℚ) * b' ^ 2 - P')) =
        D' ^ 2 * (((1 / 5 : ℚ) * a' ^ 2) * ((1 / 5 : ℚ) * b' ^ 2)) -
        P' * (1 / 5 : ℚ) * (D' ^ 2 * (a' ^ 2 + b' ^ 2)) + D' ^ 2 * P' ^ 2 by ring) Δ m₁ m₂ P
    rw [h1, hsq_prod, hm_sum, hQf_sym, hf_sum, hΔ2]
    have haux : ∀ t₁ t₂ : ℚ,
        (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ + 4) ^ 2 -
        (t₁ * (t₁ ^ 2 - t₂ - 5)) * (1 / 5 : ℚ) *
          (10 * (t₁ ^ 5 - 5 * t₁ ^ 3 * t₂ + 5 * t₁ * t₂ ^ 2 - 5 * t₁ ^ 3 + 15 * t₁ * t₂ + 4 * t₁ +
            10)) +
        (t₁ ^ 2 - 4 * t₂) * (t₁ * (t₁ ^ 2 - t₂ - 5)) ^ 2 =
        -20 * t₁ ^ 3 - 16 * t₁ ^ 2 * t₂ + 20 * t₁ * t₂ + 100 * t₁ +
          t₂ ^ 4 + 10 * t₂ ^ 3 + 33 * t₂ ^ 2 + 40 * t₂ + 16 := by intro t₁ t₂; ring
    exact haux s₁ s₂
  have hlift_core : ∀ (D' p' w' D2' Pn Wn B A00 A10 A01 A20 A11 A02 : ℚ),
      D' ^ 2 = D2' → D' ^ 2 * p' = Pn → D' ^ 2 * w' = Wn →
      B = A00 + A10 * p' + A01 * w' + A20 * p' ^ 2 + A11 * p' * w' + A02 * w' ^ 2 →
      D' ^ 4 * B =
        D2' ^ 2 * A00 + D2' * A10 * Pn + D2' * A01 * Wn +
        A20 * Pn ^ 2 + A11 * Pn * Wn + A02 * Wn ^ 2 := by
    intro D' p' w' D2' Pn Wn B A00 A10 A01 A20 A11 A02 h1 h2 h3 hB
    rw [hB, ← h1, ← h2, ← h3]; ring
  have hlift : ∀ (B A00 A10 A01 A20 A11 A02 : ℚ),
      B = A00 + A10 * p + A01 * w + A20 * p ^ 2 + A11 * p * w + A02 * w ^ 2 →
      Δ ^ 4 * B =
        (s₁ ^ 2 - 4 * s₂) ^ 2 * A00 + (s₁ ^ 2 - 4 * s₂) * A10 * P_num +
        (s₁ ^ 2 - 4 * s₂) * A01 * W_num + A20 * P_num ^ 2 +
        A11 * P_num * W_num + A02 * W_num ^ 2 :=
    fun B A00 A10 A01 A20 A11 A02 hB =>
      hlift_core Δ p w (s₁ ^ 2 - 4 * s₂) P_num W_num B A00 A10 A01 A20 A11 A02 hΔ2 hp hw hB
  set d₁ := rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2]
  set d₂ := rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2]
  have hd1_0 : d₁ 0 = 4 * f₁ := by rw [hdbl1.2.2]; rfl
  have hd1_1 : d₁ 1 = 8 * r₁ * f₁ := by rw [hdbl1.2.2]; rfl
  have hd1_2 : d₁ 2 = 4 * r₁ ^ 2 * f₁ := by rw [hdbl1.2.2]; rfl
  have hd1_3 : d₁ 3 = r₁ ^ 8 + 10 * r₁ ^ 6 - 31 * r₁ ^ 4 - 120 * r₁ ^ 3 + 40 * r₁ ^ 2 + 200 * r₁ +
      16 := by
    rw [hdbl1.2.2]; rfl
  have hd2_0 : d₂ 0 = 4 * f₂ := by rw [hdbl2.2.2]; rfl
  have hd2_1 : d₂ 1 = 8 * r₂ * f₂ := by rw [hdbl2.2.2]; rfl
  have hd2_2 : d₂ 2 = 4 * r₂ ^ 2 * f₂ := by rw [hdbl2.2.2]; rfl
  have hd2_3 : d₂ 3 = r₂ ^ 8 + 10 * r₂ ^ 6 - 31 * r₂ ^ 4 - 120 * r₂ ^ 3 + 40 * r₂ ^ 2 + 200 * r₂ +
      16 := by
    rw [hdbl2.2.2]; rfl
  have hvec0 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 0 = a₀ := fun _ _ _ _ => rfl
  have hvec1 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 1 = a₁ := fun _ _ _ _ => rfl
  have hvec2 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 2 = a₂ := fun _ _ _ _ => rfl
  have hvec3 : ∀ (a₀ a₁ a₂ a₃ : ℚ), ![a₀, a₁, a₂, a₃] 3 = a₃ := fun _ _ _ _ => rfl
  have hB11_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB11_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        0 + 0 * (u + v) + (-4) * (u * v) + 1 * (u + v) ^ 2 + 0 * (u + v) * (u * v) +
          0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB11_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB12_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB12_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        0 + 0 * (u + v) + (-4 * t₁) * (u * v) + t₁ * (u + v) ^ 2 + 0 * (u + v) * (u * v) +
          0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB12_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB13_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB13_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        -(-20 * t₁ ^ 3 - 16 * t₁ ^ 2 * t₂ + 20 * t₁ * t₂ + 100 * t₁ +
            t₂ ^ 4 + 10 * t₂ ^ 3 + 33 * t₂ ^ 2 + 40 * t₂ + 16) +
        (t₁ * t₂ ^ 2 - 5 * t₁ * t₂ + 4 * t₁ + 10) * (u + v) +
        (-t₁ ^ 2) * (u * v) + t₂ * (u + v) ^ 2 + 0 * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB13_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB14_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB14_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        (10 * t₁ ^ 4 + 8 * t₁ ^ 3 * t₂ - 40 * t₁ ^ 2 * t₂ + 100 * t₁ ^ 2 - 10 * t₁ * t₂ ^ 3 -
          16 * t₁ * t₂ ^ 2 + 40 * t₁ * t₂ + 64 * t₁ + 40 * t₂ ^ 2 + 200 * t₂ + 250) +
        (-4 * t₁ ^ 2 - 40 * t₁ + 2 * t₂ ^ 3 + 5 * t₂ ^ 2 - 8 * t₂ - 20) * (u + v) +
        (-2 * t₁ * t₂) * (u * v) + 0 * (u + v) ^ 2 + 1 * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB14_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB22_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB22_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        2 * (-20 * t₁ ^ 3 - 16 * t₁ ^ 2 * t₂ + 20 * t₁ * t₂ + 100 * t₁ +
          t₂ ^ 4 + 10 * t₂ ^ 3 + 33 * t₂ ^ 2 + 40 * t₂ + 16) +
        (-2 * (t₁ * t₂ ^ 2 - 5 * t₁ * t₂ + 4 * t₁ + 10)) * (u + v) +
        (-2 * t₁ ^ 2 - 8 * t₂) * (u * v) + t₁ ^ 2 * (u + v) ^ 2 +
        0 * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB22_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB23_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB23_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        0 + 0 * (u + v) + (-4 * t₁ * t₂) * (u * v) + (t₁ * t₂) * (u + v) ^ 2 +
        0 * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB23_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB24_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB24_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        (20 * t₁ ^ 3 * t₂ - 100 * t₁ ^ 3 + 8 * t₁ ^ 2 * t₂ ^ 2 - 40 * t₁ ^ 2 * t₂ + 32 * t₁ ^ 2 +
          80 * t₁ * t₂ ^ 2 + 400 * t₁ * t₂ + 660 * t₁ + 5 * t₂ ^ 4 + 32 * t₂ ^ 3 + 75 * t₂ ^ 2 +
          128 * t₂ + 280) +
        (4 * t₁ ^ 3 + 10 * t₁ ^ 2 - 10 * t₁ * t₂ ^ 2 - 9 * t₁ * t₂ - 40 * t₁ - 20 * t₂ -
          100) * (u + v) +
        (-5 * t₁ ^ 2 + 2 * t₂ ^ 2 - 10 * t₂ + 8) * (u * v) + 0 * (u + v) ^ 2 +
        t₁ * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB24_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB33_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB33_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        0 + 0 * (u + v) + (-4 * t₂ ^ 2) * (u * v) + t₂ ^ 2 * (u + v) ^ 2 +
        0 * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB33_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB34_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB34_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        (32 * t₁ ^ 3 + 30 * t₁ ^ 2 * t₂ ^ 2 + 300 * t₁ ^ 2 * t₂ - 80 * t₁ ^ 2 + 16 * t₁ * t₂ ^ 3 +
          40 * t₁ * t₂ ^ 2 - 64 * t₁ * t₂ - 560 * t₁ - 40 * t₂ ^ 3 - 300 * t₂ ^ 2 - 660 * t₂ -
            400) +
        (-10 * t₁ ^ 3 - 4 * t₁ ^ 2 * t₂ - 30 * t₁ * t₂ + 150 * t₁ - 5 * t₂ ^ 3 - 8 * t₂ ^ 2 +
          20 * t₂ + 32) * (u + v) +
        (-8 * t₁ - 30) * (u * v) + 0 * (u + v) ^ 2 + t₂ * (u + v) * (u * v) + 0 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB34_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  have hB44_id : ∀ (t₁ t₂ u v : ℚ),
      rkummerB44_45 ![1, t₁, t₂, u] ![1, t₁, t₂, v] =
        (16 * t₁ ^ 4 + 200 * t₁ ^ 3 * t₂ + 40 * t₁ ^ 2 * t₂ ^ 2 + 560 * t₁ ^ 2 - 40 * t₁ * t₂ ^ 3 +
          200 * t₁ * t₂ ^ 2 + 1320 * t₁ * t₂ + 1600 * t₁ + 17 * t₂ ^ 4 + 80 * t₂ ^ 3 +
            192 * t₂ ^ 2 +
          1120 * t₂ + 2272) +
        (-40 * t₁ ^ 2 * t₂ - 100 * t₁ ^ 2 - 24 * t₁ * t₂ ^ 2 - 40 * t₁ * t₂ - 96 * t₁ -
          20 * t₂ ^ 2 - 200 * t₂ - 500) * (u + v) +
        (40 * t₁ + 10 * t₂ ^ 2 + 40) * (u * v) + 0 * (u + v) ^ 2 +
        0 * (u + v) * (u * v) + 1 * (u * v) ^ 2 := by
    intro t₁ t₂ u v
    simp only [rkummerB44_45, rkummerSymPair45, rkummerDiagPair45, hvec0, hvec1, hvec2, hvec3]; ring
  let ev1 : HPoly1 → ℚ → ℚ := fun p y => p.foldr (fun (c : ℤ) (acc : ℚ) => (c : ℚ) + y * acc) 0
  let ev2 : HPoly2 → ℚ → ℚ → ℚ := fun p x y => p.foldr (fun q acc => ev1 q y + x * acc) 0
  have hev1_add : ∀ (p q : HPoly1) (y : ℚ), ev1 (hAdd1 p q) y = ev1 p y + ev1 q y := by
    intro p
    induction p with
    | nil => intro q y; simp [hAdd1, ev1]
    | cons a as ih =>
      intro q y
      cases q with
      | nil => simp [hAdd1, ev1]
      | cons b bs =>
        simp only [hAdd1, ev1, List.foldr_cons, Int.cast_add]
        have h := ih bs y
        simp only [ev1] at h
        rw [h]; ring
  have hev1_scale : ∀ (c : ℤ) (p : HPoly1) (y : ℚ), ev1 (hScale1 c p) y = (c : ℚ) * ev1 p y := by
    intro c p y
    induction p with
    | nil => simp [hScale1, ev1]
    | cons a as ih =>
      simp only [hScale1, List.map_cons, ev1, List.foldr_cons, Int.cast_mul]
      simp only [hScale1, ev1] at ih
      rw [ih]; ring
  have hev1_mul : ∀ (p q : HPoly1) (y : ℚ), ev1 (hMul1 p q) y = ev1 p y * ev1 q y := by
    intro p
    induction p with
    | nil => intro q y; simp [hMul1, ev1]
    | cons a as ih =>
      intro q y
      cases q with
      | nil => cases as <;> simp [hMul1, ev1]
      | cons b bs =>
        cases as with
        | nil =>
          simp only [hMul1, hev1_scale]
          simp only [ev1, List.foldr_cons, List.foldr_nil]; ring
        | cons a' as' =>
          simp only [hMul1, hev1_add, hev1_scale]
          have hshift : ev1 (0 :: hMul1 (a' :: as') (b :: bs)) y =
              y * ev1 (hMul1 (a' :: as') (b :: bs)) y := by
            simp only [ev1, List.foldr_cons, Int.cast_zero, zero_add]
          rw [hshift, ih (b :: bs) y]
          simp only [ev1, List.foldr_cons]; ring
  have hev2_add : ∀ (p q : HPoly2) (x y : ℚ), ev2 (hAdd2 p q) x y = ev2 p x y + ev2 q x y := by
    intro p
    induction p with
    | nil => intro q x y; simp [hAdd2, layerAdd, ev2]
    | cons a as ih =>
      intro q x y
      cases q with
      | nil => simp [hAdd2, layerAdd, ev2]
      | cons b bs =>
        simp only [hAdd2, layerAdd, ev2, List.foldr_cons, hev1_add]
        have h := ih bs x y
        simp only [hAdd2, ev2] at h
        rw [h]; ring
  have hev2_scale : ∀ (c : ℤ) (p : HPoly2) (x y : ℚ), ev2 (hScale2 c p) x y =
      (c : ℚ) * ev2 p x y := by
    intro c p x y
    induction p with
    | nil => simp [hScale2, layerScale, ev2]
    | cons a as ih =>
      simp only [hScale2, layerScale, List.map_cons, ev2, List.foldr_cons, hev1_scale]
      simp only [hScale2, layerScale, ev2] at ih
      rw [ih]; ring
  have hev2_map_mul : ∀ (a : HPoly1) (q : HPoly2) (x y : ℚ),
      ev2 (q.map (hMul1 a)) x y = ev1 a y * ev2 q x y := by
    intro a q x y
    induction q with
    | nil => simp [ev2]
    | cons b bs ih =>
      simp only [List.map_cons, ev2, List.foldr_cons, hev1_mul]
      simp only [ev2] at ih
      rw [ih]; ring
  have hev2_mul : ∀ (p q : HPoly2) (x y : ℚ), ev2 (hMul2 p q) x y = ev2 p x y * ev2 q x y := by
    intro p
    induction p with
    | nil => intro q x y; simp [hMul2, layerMul, ev2]
    | cons a as ih =>
      intro q x y
      cases q with
      | nil => cases as <;> simp [hMul2, layerMul, ev2]
      | cons b bs =>
        cases as with
        | nil =>
          simp only [hMul2, layerMul, hev2_map_mul]
          simp only [ev2, List.foldr_cons, List.foldr_nil]; ring
        | cons a' as' =>
          change ev2 (hAdd2 ((b :: bs).map (hMul1 a)) ([] :: hMul2 (a' :: as') (b :: bs))) x y = _
          rw [hev2_add, hev2_map_mul]
          have hshift : ev2 ([] :: hMul2 (a' :: as') (b :: bs)) x y =
              x * ev2 (hMul2 (a' :: as') (b :: bs)) x y := by
            simp only [ev2, ev1, List.foldr_cons, List.foldr_nil, zero_add]
          rw [hshift, ih (b :: bs) x y]
          simp only [ev2, List.foldr_cons]; ring
  have hev1_zero : ∀ (p : HPoly1) (y : ℚ), p.all (· == 0) = true → ev1 p y = 0 := by
    intro p y hp
    induction p with
    | nil => rfl
    | cons a as ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
      simp only [ev1, List.foldr_cons, hp.1, Int.cast_zero, zero_add]
      have h := ih hp.2
      simp only [ev1] at h
      rw [h, mul_zero]
  have hev2_zero : ∀ (p : HPoly2) (x y : ℚ), p.all (fun q => q.all (· == 0)) = true →
      ev2 p x y = 0 := by
    intro p x y hp
    induction p with
    | nil => rfl
    | cons a as ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [ev2, List.foldr_cons, hev1_zero a y hp.1, zero_add]
      have h := ih hp.2
      simp only [ev2] at h
      rw [h, mul_zero]
  have hev2_eq : ∀ (p q : HPoly2) (x y : ℚ),
      (hAdd2 p (hScale2 (-1) q)).all (fun c => c.all (· == 0)) = true → ev2 p x y = ev2 q x y := by
    intro p q x y hchk
    have h0 := hev2_zero _ x y hchk
    rw [hev2_add, hev2_scale] at h0
    simp only [Int.cast_neg, Int.cast_one] at h0
    linarith
  let p1 : HPoly2 := [[1]]
  let pR1 : HPoly2 := [[], [1]]
  let pR2 : HPoly2 := [[0, 1]]
  let pS1 : HPoly2 := [[0, 1], [1]]
  let pS2 : HPoly2 := [[], [0, 1]]
  let pS1_2 : HPoly2 := [[0,0,1],[0,2],[1]]
  let pS1_3 : HPoly2 := [[0,0,0,1],[0,0,3],[0,3],[1]]
  let pS1_4 : HPoly2 := [[0,0,0,0,1],[0,0,0,4],[0,0,6],[0,4],[1]]
  let pS2_2 : HPoly2 := [[],[],[0,0,1]]
  let pS2_3 : HPoly2 := [[],[],[],[0,0,0,1]]
  let pS2_4 : HPoly2 := [[],[],[],[],[0,0,0,0,1]]
  let pD1_0 : HPoly2 := [[20],[16],[],[-20],[],[4]]
  let pD1_1 : HPoly2 := [[],[40],[32],[],[-40],[],[8]]
  let pD1_2 : HPoly2 := [[],[],[20],[16],[],[-20],[],[4]]
  let pD1_3 : HPoly2 := [[16],[200],[40],[-120],[-31],[],[10],[],[1]]
  let pD2_0 : HPoly2 := [[20,16,0,-20,0,4]]
  let pD2_1 : HPoly2 := [[0,40,32,0,-40,0,8]]
  let pD2_2 : HPoly2 := [[0,0,20,16,0,-20,0,4]]
  let pD2_3 : HPoly2 := [[16,200,40,-120,-31,0,10,0,1]]
  let pD2 : HPoly2 := [[0,0,1],[0,-2],[1]]
  let pD4 : HPoly2 := [[0,0,0,0,1],[0,0,0,-4],[0,0,6],[0,-4],[1]]
  let pU : HPoly2 := [[10,4],[4,0,-5],[0,-5,0,1],[0,0,1]]
  let pP : HPoly2 := [[20,8],[8,0,-10],[0,-10,0,2],[0,0,2]]
  let pW : HPoly2 := [[16,100,0,-20],[100,40,-40,-16],[0,-40,1],[-20,-16,0,10],[0,0,0,0,1]]
  have hev_p1 : ev2 p1 r₁ r₂ = 1 := by simp [p1, ev2, ev1]
  have hev_pS1 : ev2 pS1 r₁ r₂ = s₁ := by simp [pS1, ev2, ev1, s₁]; ring
  have hev_pS2 : ev2 pS2 r₁ r₂ = s₂ := by simp [pS2, ev2, ev1, s₂]
  have hev_S1_2 : ev2 pS1_2 r₁ r₂ = s₁ ^ 2 := by
    have h := hev2_eq pS1_2 (hMul2 pS1 pS1) r₁ r₂ rfl
    rw [h, hev2_mul, hev_pS1]; ring
  have hev_S1_3 : ev2 pS1_3 r₁ r₂ = s₁ ^ 3 := by
    have h := hev2_eq pS1_3 (hMul2 pS1_2 pS1) r₁ r₂ rfl
    rw [h, hev2_mul, hev_S1_2, hev_pS1]; ring
  have hev_S1_4 : ev2 pS1_4 r₁ r₂ = s₁ ^ 4 := by
    have h := hev2_eq pS1_4 (hMul2 pS1_2 pS1_2) r₁ r₂ rfl
    rw [h, hev2_mul, hev_S1_2]; ring
  have hev_S2_2 : ev2 pS2_2 r₁ r₂ = s₂ ^ 2 := by
    have h := hev2_eq pS2_2 (hMul2 pS2 pS2) r₁ r₂ rfl
    rw [h, hev2_mul, hev_pS2]; ring
  have hev_S2_3 : ev2 pS2_3 r₁ r₂ = s₂ ^ 3 := by
    have h := hev2_eq pS2_3 (hMul2 pS2_2 pS2) r₁ r₂ rfl
    rw [h, hev2_mul, hev_S2_2, hev_pS2]; ring
  have hev_S2_4 : ev2 pS2_4 r₁ r₂ = s₂ ^ 4 := by
    have h := hev2_eq pS2_4 (hMul2 pS2_2 pS2_2) r₁ r₂ rfl
    rw [h, hev2_mul, hev_S2_2]; ring
  have hev_D1_0 : ev2 pD1_0 r₁ r₂ = d₁ 0 := by rw [hd1_0]; simp [pD1_0, ev2, ev1, f₁]; ring
  have hev_D1_1 : ev2 pD1_1 r₁ r₂ = d₁ 1 := by rw [hd1_1]; simp [pD1_1, ev2, ev1, f₁]; ring
  have hev_D1_2 : ev2 pD1_2 r₁ r₂ = d₁ 2 := by rw [hd1_2]; simp [pD1_2, ev2, ev1, f₁]; ring
  have hev_D1_3 : ev2 pD1_3 r₁ r₂ = d₁ 3 := by rw [hd1_3]; simp [pD1_3, ev2, ev1]; ring
  have hev_D2_0 : ev2 pD2_0 r₁ r₂ = d₂ 0 := by rw [hd2_0]; simp [pD2_0, ev2, ev1, f₂]; ring
  have hev_D2_1 : ev2 pD2_1 r₁ r₂ = d₂ 1 := by rw [hd2_1]; simp [pD2_1, ev2, ev1, f₂]; ring
  have hev_D2_2 : ev2 pD2_2 r₁ r₂ = d₂ 2 := by rw [hd2_2]; simp [pD2_2, ev2, ev1, f₂]; ring
  have hev_D2_3 : ev2 pD2_3 r₁ r₂ = d₂ 3 := by rw [hd2_3]; simp [pD2_3, ev2, ev1]; ring
  have hev_D2 : ev2 pD2 r₁ r₂ = s₁ ^ 2 - 4 * s₂ := by
    have h := hev2_eq pD2 (hAdd2 pS1_2 (hScale2 (-4) pS2)) r₁ r₂ rfl
    rw [h, hev2_add, hev2_scale, hev_S1_2, hev_pS2]; norm_num; ring
  have hev_D4 : ev2 pD4 r₁ r₂ = (s₁ ^ 2 - 4 * s₂) ^ 2 := by
    have h := hev2_eq pD4 (hMul2 pD2 pD2) r₁ r₂ rfl
    rw [h, hev2_mul, hev_D2]; ring
  have hev_U : ev2 pU r₁ r₂ = U_num := by
    simp only [pU, U_num, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
        Int.cast_ofNat, Int.cast_zero]; ring
  have hev_P : ev2 pP r₁ r₂ = P_num := by
    have h := hev2_eq pP (hScale2 2 pU) r₁ r₂ rfl
    rw [h, hev2_scale, hev_U]; simp only [P_num]; norm_num
  have hev_W : ev2 pW r₁ r₂ = W_num := by
    simp only [pW, W_num, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
        Int.cast_ofNat, Int.cast_zero]; ring
  let pD2P : HPoly2 :=
      [[0,0,20,8],[0,-40,-8,0,-10],[20,-8,0,10,0,2],[8,0,10,0,-2],[0,-10,0,-2],[0,0,2]]
  let pD2W : HPoly2 :=
      [[0,0,16,100,0,-20],[0,-32,-100,40,0,-16],[16,-100,-80,20,33],[100,40,20,-34,0,10],
        [0,0,33,0,-20,0,1],[-20,-16,0,10,0,-2],[0,0,0,0,1]]
  let pPP : HPoly2 :=
      [[400,320,64],[320,128,-400,-160],[64,-400,-320,80,132],[0,-160,80,264,0,-40],
        [0,0,132,0,-80,0,4],[0,0,0,-40,0,8],[0,0,0,0,4]]
  let pPW : HPoly2 :=
      [[320,2128,800,-400,-160],[2128,2400,-640,-1800,-128,200],[800,-640,-2620,-488,800,160,-40],
        [-400,-1800,-488,1400,310,-120,-32],[-160,-128,800,310,-140,-122],[0,200,160,-120,-122,0,
          10],
        [0,0,-40,-32,0,10,0,2],[0,0,0,0,0,0,2]]
  let pWW : HPoly2 :=
      [[256,3200,10000,-640,-4000,0,400],[3200,21280,6720,-12512,-4800,1600,640],
        [10000,6720,-14368,-6200,1920,1240,256],[-640,-12512,-6200,4400,3840,-32,-400],
        [-4000,-4800,1920,3840,1345,-600,-320,-40],[0,1600,1240,-32,-600,100,-80,-32],
        [400,640,256,-400,-320,-80,102],[0,0,0,0,-40,-32,0,20],[0,0,0,0,0,0,0,0,1]]
  have hev_D2P : ev2 pD2P r₁ r₂ = (s₁ ^ 2 - 4 * s₂) * P_num := by
    rw [hev2_eq pD2P (hMul2 pD2 pP) r₁ r₂ rfl, hev2_mul, hev_D2, hev_P]
  have hev_D2W : ev2 pD2W r₁ r₂ = (s₁ ^ 2 - 4 * s₂) * W_num := by
    rw [hev2_eq pD2W (hMul2 pD2 pW) r₁ r₂ rfl, hev2_mul, hev_D2, hev_W]
  have hev_PP : ev2 pPP r₁ r₂ = P_num ^ 2 := by
    rw [hev2_eq pPP (hMul2 pP pP) r₁ r₂ rfl, hev2_mul, hev_P, sq]
  have hev_PW : ev2 pPW r₁ r₂ = P_num * W_num := by
    rw [hev2_eq pPW (hMul2 pP pW) r₁ r₂ rfl, hev2_mul, hev_P, hev_W]
  have hev_WW : ev2 pWW r₁ r₂ = W_num ^ 2 := by
    rw [hev2_eq pWW (hMul2 pW pW) r₁ r₂ rfl, hev2_mul, hev_W, sq]
  let mkRHS (a00 a10 a01 a20 a11 a02 : HPoly2) : HPoly2 :=
    hScale2 2
      (hAdd2 (hAdd2 (hMul2 a00 pD4) (hMul2 a10 pD2P))
        (hAdd2 (hAdd2 (hMul2 a01 pD2W) (hMul2 a20 pPP))
          (hAdd2 (hMul2 a11 pPW) (hMul2 a02 pWW))))
  have hev_mkRHS : ∀ a00 a10 a01 a20 a11 a02 : HPoly2,
      ev2 (mkRHS a00 a10 a01 a20 a11 a02) r₁ r₂ =
        2 * ((s₁ ^ 2 - 4 * s₂) ^ 2 * ev2 a00 r₁ r₂ +
          (s₁ ^ 2 - 4 * s₂) * ev2 a10 r₁ r₂ * P_num +
          (s₁ ^ 2 - 4 * s₂) * ev2 a01 r₁ r₂ * W_num +
          ev2 a20 r₁ r₂ * P_num ^ 2 +
          ev2 a11 r₁ r₂ * P_num * W_num +
          ev2 a02 r₁ r₂ * W_num ^ 2) := by
    intro a00 a10 a01 a20 a11 a02
    simp only [mkRHS, hev2_scale, hev2_add, hev2_mul, hev_D4, hev_D2P, hev_D2W, hev_PP, hev_PW,
        hev_WW,
      Int.cast_ofNat]
    exact (fun (d4 d2 pn wn x0 x1 x2 x3 x4 x5 : ℚ) =>
      show (2 : ℚ) * (x0 * d4 + x1 * (d2 * pn) + (x2 * (d2 * wn) + x3 * pn ^ 2 + (x4 * (pn * wn) +
          x5 * wn ^ 2))) =
        2 * (d4 * x0 + d2 * x1 * pn + d2 * x2 * wn + x3 * pn ^ 2 + x4 * pn * wn +
          x5 * wn ^ 2) by ring)
      ((s₁ ^ 2 - 4 * s₂) ^ 2) (s₁ ^ 2 - 4 * s₂) P_num W_num
      (ev2 a00 r₁ r₂) (ev2 a10 r₁ r₂) (ev2 a01 r₁ r₂) (ev2 a20 r₁ r₂) (ev2 a11 r₁ r₂) (ev2 a02 r₁
        r₂)
  have hev_zeroP : ev2 ([] : HPoly2) r₁ r₂ = 0 := rfl
  have h00 : d₁ 0 * d₂ 0 + d₁ 0 * d₂ 0 = 2 * Δ ^ 4 * rkummerB11_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB11_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_0 pD2_0) (hMul2 pD1_0 pD2_0))
      (mkRHS [] [] (hScale2 (-4) p1) p1 [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev_D1_0, hev_D2_0, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_scale, hev_p1, Int.cast_neg, Int.cast_ofNat, mul_one] at hchk
    exact hchk
  have h01 : d₁ 0 * d₂ 1 + d₁ 1 * d₂ 0 = 2 * Δ ^ 4 * rkummerB12_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB12_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_0 pD2_1) (hMul2 pD1_1 pD2_0))
      (mkRHS [] [] (hScale2 (-4) pS1) pS1 [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_0, hev_D1_1, hev_D2_0, hev_D2_1, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_scale, hev_pS1, Int.cast_neg, Int.cast_ofNat] at hchk
    exact hchk
  have h02 : d₁ 0 * d₂ 2 + d₁ 2 * d₂ 0 = 2 * Δ ^ 4 * rkummerB13_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB13_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_0 pD2_2) (hMul2 pD1_2 pD2_0))
      (mkRHS (hScale2 (-1) pW) pU (hScale2 (-1) pS1_2) pS2 [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_0, hev_D1_2, hev_D2_0, hev_D2_2, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_scale, hev_W, hev_U, hev_S1_2, hev_pS2, Int.cast_neg, Int.cast_one,
      neg_one_mul] at hchk
    exact hchk
  have h03 : d₁ 0 * d₂ 3 + d₁ 3 * d₂ 0 = 2 * Δ ^ 4 * rkummerB14_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB14_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    let a00 : HPoly2 := [[250,64,100,0,10],[64,400,40,0,8],[100,40,20,8],[0,0,8,0,-10],[10,8,0,-10]]
    let a10 : HPoly2 := [[-20,-40,-4],[-40,-16],[-4,0,5],[0,0,0,2]]
    let a01 : HPoly2 := [[],[0,0,-2],[0,-2]]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_0 pD2_3) (hMul2 pD1_3 pD2_0))
      (mkRHS a00 a10 a01 [] p1 []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_0, hev_D1_3, hev_D2_0, hev_D2_3, hev_mkRHS] at hchk
    have ha00 : ev2 a00 r₁ r₂ =
        10 * s₁ ^ 4 + 8 * s₁ ^ 3 * s₂ - 40 * s₁ ^ 2 * s₂ + 100 * s₁ ^ 2 - 10 * s₁ * s₂ ^ 3 -
        16 * s₁ * s₂ ^ 2 + 40 * s₁ * s₂ + 64 * s₁ + 40 * s₂ ^ 2 + 200 * s₂ + 250 := by
      simp only [a00, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha10 : ev2 a10 r₁ r₂ = -4 * s₁ ^ 2 - 40 * s₁ + 2 * s₂ ^ 3 + 5 * s₂ ^ 2 - 8 * s₂ - 20 := by
      simp only [a10, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha01 : ev2 a01 r₁ r₂ = -2 * s₁ * s₂ := by
      simp only [a01, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    rw [ha00, ha10, ha01, hev_zeroP, hev_p1] at hchk
    exact hchk
  have h11 : d₁ 1 * d₂ 1 + d₁ 1 * d₂ 1 = 2 * Δ ^ 4 * rkummerB22_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB22_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_1 pD2_1) (hMul2 pD1_1 pD2_1))
      (mkRHS (hScale2 2 pW) (hScale2 (-2) pU) (hAdd2 (hScale2 (-2) pS1_2) (hScale2 (-8) pS2)) pS1_2
        [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev_D1_1, hev_D2_1, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_add, hev2_scale, hev_W, hev_U, hev_S1_2, hev_pS2, Int.cast_neg,
      Int.cast_ofNat] at hchk
    have hsub : -(2 : ℚ) * s₁ ^ 2 + -(8 : ℚ) * s₂ = -2 * s₁ ^ 2 - 8 * s₂ := by ring
    rw [hsub] at hchk
    exact hchk
  have h12 : d₁ 1 * d₂ 2 + d₁ 2 * d₂ 1 = 2 * Δ ^ 4 * rkummerB23_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB23_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_1 pD2_2) (hMul2 pD1_2 pD2_1))
      (mkRHS [] [] (hScale2 (-4) (hMul2 pS1 pS2)) (hMul2 pS1 pS2) [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_1, hev_D1_2, hev_D2_1, hev_D2_2, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_scale, hev2_mul, hev_pS1, hev_pS2, Int.cast_neg,
        Int.cast_ofNat] at hchk
    have hassoc : -(4 : ℚ) * (s₁ * s₂) = -4 * s₁ * s₂ := by ring
    rw [hassoc] at hchk
    exact hchk
  have h13 : d₁ 1 * d₂ 3 + d₁ 3 * d₂ 1 = 2 * Δ ^ 4 * rkummerB24_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB24_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    let a00 : HPoly2 :=
        [[280,660,32,-100],[660,192,100,-40,20],[32,100,-5,140,8],[-100,-40,140,48],[0,20,8,0,5]]
    let a10 : HPoly2 := [[-100,-40,10,4],[-40,0,3],[10,3,0,-10],[4,0,-10]]
    let a01 : HPoly2 := [[8,0,-5],[0,-20],[-5,0,2]]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_1 pD2_3) (hMul2 pD1_3 pD2_1))
      (mkRHS a00 a10 a01 [] pS1 []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_1, hev_D1_3, hev_D2_1, hev_D2_3, hev_mkRHS] at hchk
    have ha00 : ev2 a00 r₁ r₂ =
        20 * s₁ ^ 3 * s₂ - 100 * s₁ ^ 3 + 8 * s₁ ^ 2 * s₂ ^ 2 - 40 * s₁ ^ 2 * s₂ + 32 * s₁ ^ 2 +
        80 * s₁ * s₂ ^ 2 + 400 * s₁ * s₂ + 660 * s₁ + 5 * s₂ ^ 4 + 32 * s₂ ^ 3 + 75 * s₂ ^ 2 +
        128 * s₂ + 280 := by
      simp only [a00, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha10 : ev2 a10 r₁ r₂ =
        4 * s₁ ^ 3 + 10 * s₁ ^ 2 - 10 * s₁ * s₂ ^ 2 - 9 * s₁ * s₂ - 40 * s₁ - 20 * s₂ - 100 := by
      simp only [a10, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha01 : ev2 a01 r₁ r₂ = -5 * s₁ ^ 2 + 2 * s₂ ^ 2 - 10 * s₂ + 8 := by
      simp only [a01, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    rw [ha00, ha10, ha01, hev_zeroP, hev_pS1] at hchk
    exact hchk
  have h22 : d₁ 2 * d₂ 2 + d₁ 2 * d₂ 2 = 2 * Δ ^ 4 * rkummerB33_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB33_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_2 pD2_2) (hMul2 pD1_2 pD2_2))
      (mkRHS [] [] (hScale2 (-4) pS2_2) pS2_2 [] []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev_D1_2, hev_D2_2, hev_mkRHS] at hchk
    simp only [hev_zeroP, hev2_scale, hev_S2_2, Int.cast_neg, Int.cast_ofNat] at hchk
    exact hchk
  have h23 : d₁ 2 * d₂ 3 + d₁ 3 * d₂ 2 = 2 * Δ ^ 4 * rkummerB34_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB34_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    let a00 : HPoly2 :=
        [[-400,-560,-80,32],[-560,-820,32,300],[-80,32,300,40,30],[32,300,40,20,16],[0,0,30,16]]
    let a10 : HPoly2 := [[32,150,0,-10],[150,20,-60,-4],[0,-60,-16],[-10,-4,0,-5]]
    let a01 : HPoly2 := [[-30,-8],[-8]]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_2 pD2_3) (hMul2 pD1_3 pD2_2))
      (mkRHS a00 a10 a01 [] pS2 []) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev2_mul, hev_D1_2, hev_D1_3, hev_D2_2, hev_D2_3, hev_mkRHS] at hchk
    have ha00 : ev2 a00 r₁ r₂ =
        32 * s₁ ^ 3 + 30 * s₁ ^ 2 * s₂ ^ 2 + 300 * s₁ ^ 2 * s₂ - 80 * s₁ ^ 2 + 16 * s₁ * s₂ ^ 3 +
        40 * s₁ * s₂ ^ 2 - 64 * s₁ * s₂ - 560 * s₁ - 40 * s₂ ^ 3 - 300 * s₂ ^ 2 - 660 * s₂ - 400 :=
          by
      simp only [a00, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha10 : ev2 a10 r₁ r₂ =
        -10 * s₁ ^ 3 - 4 * s₁ ^ 2 * s₂ - 30 * s₁ * s₂ + 150 * s₁ - 5 * s₂ ^ 3 - 8 * s₂ ^ 2 +
        20 * s₂ + 32 := by
      simp only [a10, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha01 : ev2 a01 r₁ r₂ = -8 * s₁ - 30 := by
      simp only [a01, ev2, ev1, s₁, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat]; ring
    rw [ha00, ha10, ha01, hev_zeroP, hev_pS2] at hchk
    exact hchk
  have h33 : d₁ 3 * d₂ 3 + d₁ 3 * d₂ 3 = 2 * Δ ^ 4 * rkummerB44_45 ![1, s₁, s₂, x₄] ![1, s₁, s₂,
      y₄] := by
    have hB := hlift _ _ _ _ _ _ _ (hB44_id s₁ s₂ x₄ y₄)
    rw [mul_assoc, hB]
    let a00 : HPoly2 :=
        [[2272,1600,560,0,16],[1600,2240,1320,64,200],[560,1320,288,800,40],[0,64,800,160,-40],
          [16,200,40,-40,17]]
    let a10 : HPoly2 := [[-500,-96,-100],[-96,-400,-40,-40],[-100,-40,-100,-24],[0,-40,-24]]
    let a01 : HPoly2 := [[40,40],[40],[0,0,10]]
    have hchk := hev2_eq (hAdd2 (hMul2 pD1_3 pD2_3) (hMul2 pD1_3 pD2_3))
      (mkRHS a00 a10 a01 [] [] p1) r₁ r₂ rfl
    rw [hev2_add, hev2_mul, hev_D1_3, hev_D2_3, hev_mkRHS] at hchk
    have ha00 : ev2 a00 r₁ r₂ =
        16 * s₁ ^ 4 + 200 * s₁ ^ 3 * s₂ + 40 * s₁ ^ 2 * s₂ ^ 2 + 560 * s₁ ^ 2 - 40 * s₁ * s₂ ^ 3 +
        200 * s₁ * s₂ ^ 2 + 1320 * s₁ * s₂ + 1600 * s₁ + 17 * s₂ ^ 4 + 80 * s₂ ^ 3 + 192 * s₂ ^ 2 +
        1120 * s₂ + 2272 := by
      simp only [a00, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha10 : ev2 a10 r₁ r₂ =
        -40 * s₁ ^ 2 * s₂ - 100 * s₁ ^ 2 - 24 * s₁ * s₂ ^ 2 - 40 * s₁ * s₂ - 96 * s₁ -
        20 * s₂ ^ 2 - 200 * s₂ - 500 := by
      simp only [a10, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil, Int.cast_neg,
          Int.cast_ofNat, Int.cast_zero]; ring
    have ha01 : ev2 a01 r₁ r₂ = 40 * s₁ + 10 * s₂ ^ 2 + 40 := by
      simp only [a01, ev2, ev1, s₁, s₂, List.foldr_cons, List.foldr_nil,
          Int.cast_ofNat, Int.cast_zero]; ring
    rw [ha00, ha10, ha01, hev_zeroP, hev_p1] at hchk
    exact hchk
  intro i j
  rw [hX_eq, hY_eq]
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · rw [add_comm]; exact h01
  · exact h11
  · exact h12
  · exact h13
  · rw [add_comm]; exact h02
  · rw [add_comm]; exact h12
  · exact h22
  · exact h23
  · rw [add_comm]; exact h03
  · rw [add_comm]; exact h13
  · rw [add_comm]; exact h23
  · exact h33

end SingmastersConjecture
