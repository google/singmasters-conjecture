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

public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Common

@[expose] public section

namespace SingmastersConjecture

open Polynomial

set_option maxHeartbeats 2000000 in
-- Degree-18 polynomial identities for double-root biquadratic law.
theorem j45_biquad_deg2_deg1_shared_double_algebra (a₁ b₁ : Polynomial ℚ)
    (hred1 : IsReducedMumford45 a₁ b₁) (hdeg1 : a₁.natDegree = 2)
    (v y₂ : ℚ) (hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v) (hy2_ne : y₂ ≠ 0)
    (ha1 : a₁ = (Polynomial.X - Polynomial.C v) ^ 2)
    (hb1_v : b₁.eval v = y₂) :
    let F_v := (curvePoly45 ℚ).eval v
    let F_v' := (curvePoly45 ℚ).derivative.eval v
    let F_v'' := (curvePoly45 ℚ).derivative.derivative.eval v
    let d_den := 8 * y₂ ^ 3
    let H_num :=
      Polynomial.C (8 * F_v ^ 2) +
      Polynomial.C (4 * F_v * F_v') * (Polynomial.X - Polynomial.C v) +
      Polynomial.C (2 * F_v * F_v'' - F_v' ^ 2) * (Polynomial.X - Polynomial.C v) ^ 2
    let c₂ := H_num.coeff 2
    let c₁ := H_num.coeff 1
    let c₀ := H_num.coeff 0
    let E₁ := 3 * v
    let E₂ := 3 * v ^ 2
    let E₃ := v ^ 3
    let z : Fin 4 → ℚ :=
      ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
        -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
        5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
    let w : Fin 4 → ℚ := ![0, 1, v, v ^ 2]
    b₁ = Polynomial.C y₂ + Polynomial.C (F_v' / (2 * y₂)) * (Polynomial.X - Polynomial.C v) ∧
    (d_den ≠ 0 ∧
     a₁ * (Polynomial.X - Polynomial.C v) =
       Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
         Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃) ∧
    H_num = Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ ∧
    (a₁ ∣ H_num - Polynomial.C d_den * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_num - Polynomial.C d_den * Polynomial.C y₂ ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) ∧
    ((Polynomial.X - Polynomial.C v) ∣ b₁ - Polynomial.C y₂ ∧
     b₁ %ₘ (Polynomial.X - Polynomial.C v) = Polynomial.C y₂) ∧
    (∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (400 * F_v ^ 2) *
          rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) := by
  intro F_v F_v' F_v'' d_den H_num c₂ c₁ c₀ E₁ E₂ E₃ z w
  set T : Polynomial ℚ := X - C v; set F2 : ℚ := 50 * v ^ 3 - 75 * v
  have hFv_val : F_v = 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5) := curvePoly45_eval v
  have hFvp_val : F_v' = 25 * v ^ 4 - 75 * v ^ 2 + 20 := curvePoly45_deriv_eval v
  have hFvpp_val : F_v'' = 2 * F2 := by
    rw [show F_v'' = 100 * v ^ 3 - 150 * v from curvePoly45_deriv2_eval v]; dsimp only [F2]; ring
  have hFv_y2 : F_v = y₂ ^ 2 := hy2.symm
  have hFv_ne : F_v ≠ 0 := hFv_y2 ▸ pow_ne_zero 2 hy2_ne
  have hd_sq : d_den ^ 2 = 64 * F_v ^ 3 := by
    dsimp only [d_den]; linear_combination 64 * (y₂ ^ 4 + y₂ ^ 2 * F_v + F_v ^ 2) * hy2
  have hd_y2 : d_den * y₂ = 8 * F_v ^ 2 := by
    dsimp only [d_den]; linear_combination 8 * (y₂ ^ 2 + F_v) * hy2
  set s := F_v' / (2 * y₂); set H : Polynomial ℚ := C y₂ + C s * T
  have hb1 : b₁ = H := by
    have hFH : a₁ ∣ curvePoly45 ℚ - H ^ 2 := by
      have hH_sq : H ^ 2 = C F_v + C F_v' * T + C (s ^ 2) * T ^ 2 := by
        dsimp only [H]; rw [hFv_y2, show F_v' = 2 * y₂ * s by dsimp only [s]; field_simp [hy2_ne]]
        simp only [C_mul, C_pow, map_ofNat]; ring
      refine ⟨C (F2 - s ^ 2) + C (50 * v ^ 2 - 25) * T + C (25 * v) * T ^ 2 + 5 * T ^ 3, ?_⟩
      rw [curvePoly45_taylor v, hH_sq, ha1]; dsimp only [T, F2, F_v, F_v']; simp only [C_sub]; ring
    have hprod : a₁ ∣ (H - b₁) * (H + b₁) := by
      have h := dvd_sub hred1.2.2.2 hFH
      rwa [show curvePoly45 ℚ - b₁ ^ 2 - (curvePoly45 ℚ - H ^ 2) = (H - b₁) * (H + b₁) by
        ring] at h
    have hcop_T : IsCoprime T (H + b₁) := by
      rcases dvd_iff_isRoot.mpr (show (H + b₁ - C (2 * y₂)).IsRoot v by
        simp [IsRoot.def, H, T, hb1_v]; ring) with ⟨R, hR⟩
      refine ⟨-C (2 * y₂)⁻¹ * R, C (2 * y₂)⁻¹, ?_⟩
      rw [show (-C (2 * y₂)⁻¹ * R) * T + C (2 * y₂)⁻¹ * (H + b₁) = C (2 * y₂)⁻¹ * C (2 * y₂) by
          rw [eq_add_of_sub_eq' hR]; ring,
        ← C_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hy2_ne), map_one]
    have ha1_deg : a₁.degree = (2 : ℕ) := by rw [degree_eq_natDegree hred1.1.ne_zero, hdeg1]
    exact (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt
      ((ha1 ▸ hcop_T.pow_left).dvd_of_dvd_mul_right hprod)
      (lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt (by rw [ha1_deg]; dsimp only [H, T]; compute_degree!) hred1.2.2.1)))).symm
  let C₂ := 2 * F_v * F_v'' - F_v' ^ 2; let C₁ := 4 * F_v * F_v' - 2 * v * C₂
  let C₀ := 8 * F_v ^ 2 - 4 * v * F_v * F_v' + v ^ 2 * C₂
  have hHnum_exp : H_num = C C₂ * X ^ 2 + C C₁ * X + C C₀ := by
    dsimp only [H_num, T, C₂, C₁, C₀]; simp only [C_add, C_sub, C_mul, C_pow, map_ofNat]; ring
  obtain ⟨hc2, hc1, hc0⟩ : c₂ = C₂ ∧ c₁ = C₁ ∧ c₀ = C₀ := by
    change H_num.coeff 2 = _ ∧ H_num.coeff 1 = _ ∧ H_num.coeff 0 = _
    rw [hHnum_exp]; exact poly_quad_coeffs C₂ C₁ C₀
  refine ⟨hb1, ⟨mul_ne_zero (by norm_num) (pow_ne_zero 3 hy2_ne), by
      rw [ha1]; dsimp only [T, E₁, E₂, E₃]; simp only [C_mul, C_pow, map_ofNat]; ring⟩,
    by rw [hc2, hc1, hc0]; exact hHnum_exp,
    ⟨⟨C c₂, by
        rw [hb1, ha1, hc2]; dsimp only [H_num, H, C₂, T]
        rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, hd_y2,
          show d_den * s = 4 * F_v * F_v' by
            dsimp only [d_den, s]; field_simp [hy2_ne]; rw [hFv_y2]; ring]; ring⟩,
      by rw [dvd_iff_isRoot, IsRoot.def]; simp only [H_num, eval_sub, eval_add, eval_mul, eval_pow,
          eval_C, eval_X, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, hd_y2],
      ⟨C (64 * F_v ^ 3) * (C (50 * v ^ 2 - 25) + C (25 * v) * T + 5 * T ^ 2) -
          C (8 * F_v * F_v' * c₂) - C (c₂ ^ 2) * T, by
        rw [hd_sq, curvePoly45_taylor v, ha1, hc2]; dsimp only [H_num, C₂, T]; rw [hFvpp_val]
        dsimp only [F2, F_v, F_v']; simp only [C_sub, C_mul, C_pow, map_ofNat]; ring⟩⟩,
    ⟨by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hb1_v, sub_self],
      by dsimp only [T]; rw [modByMonic_X_sub_C_eq_C_eval, hb1_v]⟩, ?_⟩
  set x₄ := (1 / 5 : ℚ) * s ^ 2 - (2 * v) * ((2 * v) ^ 2 - v ^ 2 - 5)
  have hrat : rkummerRat45 a₁ b₁ = ![1, 2 * v, v ^ 2, x₄] := by
    rw [show a₁ = X ^ 2 - C (2 * v) * X + C (v ^ 2) by
        rw [ha1]; simp only [C_mul, C_pow, map_ofNat]; ring,
      show b₁ = C s * X + C (y₂ - v * s) by
        rw [hb1]; dsimp only [H, T]; simp only [C_sub, C_mul]; ring, rkummerRat45_quad]
  rw [hrat]
  let c2_5 := 15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 + 200 * v ^ 3 - 120 * v ^ 2 - 300 * v - 16
  let c1_5 := -10 * v ^ 9 + 60 * v ^ 7 + 6 * v ^ 5 - 300 * v ^ 4 - 80 * v ^ 3 + 300 * v ^ 2 +
      96 * v + 80
  let k4_5 := v ^ 8 + 10 * v ^ 6 - 31 * v ^ 4 - 120 * v ^ 3 + 40 * v ^ 2 + 200 * v + 16
  let Xv : Fin 4 → ℚ := ![1, 2 * v, v ^ 2, x₄]
  have hx4 : 20 * F_v * x₄ = 25 * k4_5 := by
    rw [show 20 * F_v * x₄ = F_v' ^ 2 - 40 * v * (3 * v ^ 2 - 5) * F_v by
      dsimp only [x₄, s]; rw [hFv_y2]; field_simp [hy2_ne]; ring, hFv_val, hFvp_val]
    dsimp only [k4_5]; ring
  have hx4_eq : x₄ = 5 * k4_5 / (4 * F_v) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hFv_ne)]; linarith [hx4]
  have hC2_5 : C₂ = 25 * c2_5 := by
    dsimp only [C₂, c2_5]; rw [hFv_val, hFvp_val, hFvpp_val]; dsimp only [F2]; ring
  have hC1_5 : C₁ = 25 * c1_5 := by
    dsimp only [C₁]; rw [hC2_5, hFv_val, hFvp_val]; dsimp only [c2_5, c1_5]; ring
  have hK0 : rkummerQuarticR45 Xv = 0 := by
    have h : 25 * rkummerQuarticR45 Xv = 25 * k4_5 - 20 * F_v * x₄ := by
      rw [hFv_val]; dsimp only [rkummerQuarticR45, Xv, k4_5]; simp; ring
    rw [hx4, sub_self] at h; linarith
  have hB0 : rkummerB11_45 Xv w = 0 ∧ 5 * rkummerB12_45 Xv w = 2 * F_v ∧
      rkummerB13_45 Xv w = v * rkummerB12_45 Xv w ∧
      rkummerB14_45 Xv w = v ^ 2 * rkummerB12_45 Xv w := by
    rw [hFv_val]
    dsimp only [rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
      rkummerSymPair45, rkummerDiagPair45, Xv, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hrel : rkummerB33_45 Xv w = v * (2 * rkummerB23_45 Xv w - v * rkummerB22_45 Xv w) ∧
      2 * rkummerB34_45 Xv w = v * (2 * rkummerB24_45 Xv w - v ^ 2 * rkummerB22_45 Xv w) +
        v ^ 2 * (2 * rkummerB23_45 Xv w - v * rkummerB22_45 Xv w) ∧
      rkummerB44_45 Xv w = v ^ 2 * (2 * rkummerB24_45 Xv w - v ^ 2 * rkummerB22_45 Xv w) := by
    dsimp only [rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
      rkummerB44_45, rkummerSymPair45, rkummerDiagPair45, Xv, w]
    dsimp only [rkummerQuarticR45, Xv] at hK0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hK0 ⊢
    exact ⟨by linear_combination hK0, by linear_combination 4 * v * hK0,
      by linear_combination 4 * v ^ 2 * hK0⟩
  have hz0 : z 0 = 800 * F_v ^ 2 * rkummerB12_45 Xv w := by
    change 5 * d_den ^ 2 = _; rw [hd_sq]; linear_combination -160 * F_v ^ 2 * hB0.2.1
  have hz1 : z 1 = 400 * F_v ^ 2 * rkummerB22_45 Xv w := by
    dsimp only [z, E₁, rkummerB22_45, rkummerSymPair45, rkummerDiagPair45, Xv, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx4_eq]; field_simp [hFv_ne]; rw [hc2, hC2_5, hd_sq, hFv_val]; dsimp only [c2_5, k4_5]; ring
  have hz12 : v * z 1 + z 2 = 800 * F_v ^ 2 * rkummerB23_45 Xv w := by
    dsimp only [z, E₁, E₂, rkummerB23_45, rkummerSymPair45, rkummerDiagPair45, Xv, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx4_eq]; field_simp [hFv_ne]
    rw [hc2, hc1, hC2_5, hC1_5, hd_sq, hFv_val]; dsimp only [c2_5, c1_5, k4_5]; ring
  have hz13 : v ^ 2 * z 1 + z 3 = 800 * F_v ^ 2 * rkummerB24_45 Xv w := by
    dsimp only [z, E₁, E₂, rkummerB24_45, rkummerSymPair45, rkummerDiagPair45, Xv, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hx4_eq]; field_simp [hFv_ne]
    rw [hc2, hc1, hC2_5, hC1_5, hd_sq, hFv_val]; dsimp only [c2_5, c1_5, k4_5]; ring
  have h10 : ∀ i j : Fin 4, i ≤ j →
      z i * w j + z j * w i = 2 * (400 * F_v ^ 2) * rkummerBiquad45 i j Xv w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      dsimp only [rkummerBiquad45, w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination -800 * F_v ^ 2 * hB0.1
    · linear_combination hz0
    · linear_combination v * hz0 - 800 * F_v ^ 2 * hB0.2.2.1
    · linear_combination v ^ 2 * hz0 - 800 * F_v ^ 2 * hB0.2.2.2
    · linear_combination 2 * hz1
    · linear_combination hz12
    · linear_combination hz13
    · linear_combination 2 * v * hz12 - 2 * v ^ 2 * hz1 - 800 * F_v ^ 2 * hrel.1
    · linear_combination v ^ 2 * hz12 + v * hz13 - 2 * v ^ 3 * hz1 - 400 * F_v ^ 2 * hrel.2.1
    · linear_combination 2 * v ^ 2 * hz13 - 2 * v ^ 4 * hz1 - 800 * F_v ^ 2 * hrel.2.2
  exact biquad45_symm_zw h10

end SingmastersConjecture
