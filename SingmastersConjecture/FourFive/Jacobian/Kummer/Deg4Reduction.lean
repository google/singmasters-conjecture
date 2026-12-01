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

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Degree-4 Cantor reduction to reduced Mumford pair and projective Kummer vector.
theorem j45_kummer_of_deg4_reduction (E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D : ℚ) (hD : D ≠ 0) :
    let A : Polynomial ℚ :=
      Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
        Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄
    let H_num : Polynomial ℚ :=
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let z₄ : ℚ := W ^ 2 / (5 * D ^ 2) + rest
    let z : Fin 4 → ℚ := ![z₁, z₂, z₃, z₄]
    H_num ^ 2 - Polynomial.C D ^ 2 * curvePoly45 ℚ =
      A * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃) →
    z ≠ 0 ∧
    ∃ (a_red : Polynomial ℚ) (ℓ μ : ℚ),
      a_red.Monic ∧ a_red.natDegree ≤ 2 ∧ ℓ ≠ 0 ∧ μ ≠ 0 ∧
      (Polynomial.C D⁻¹ * H_num) ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) ∧
      ∀ i : Fin 4,
        z i = μ * rkummerRat45 a_red (-(Polynomial.C D⁻¹ * H_num) %ₘ a_red) i := by
  intro A H_num z₁ z₂ z₃ W rest z₄ z h_eq
  set H : Polynomial ℚ := Polynomial.C D⁻¹ * H_num
  have hC_Dinv : Polynomial.C (D⁻¹ ^ 2) * Polynomial.C D ^ 2 = (1 : Polynomial ℚ) := by
    rw [← map_pow, ← map_mul, show D⁻¹ ^ 2 * D ^ 2 = 1 by field_simp [hD], map_one]
  have h_rescaled : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C (D⁻¹ ^ 2) *
      (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃)) := by
    have hmul := congrArg (Polynomial.C (D⁻¹ ^ 2) * ·) h_eq
    have hlhs : Polynomial.C (D⁻¹ ^ 2) * (H_num ^ 2 - Polynomial.C D ^ 2 * curvePoly45 ℚ) =
        H ^ 2 - curvePoly45 ℚ := by
      dsimp only [H]; rw [mul_pow, ← map_pow (Polynomial.C (R := ℚ)) D⁻¹]
      linear_combination -curvePoly45 ℚ * hC_Dinv
    rw [hlhs, mul_left_comm] at hmul; exact hmul
  by_cases hc₃ : c₃ = 0
  · have hz₁ : z₁ = 0 := by simp [z₁, hc₃]
    have hz₂ : z₂ = 5 * D ^ 2 := by simp [z₂, hc₃]
    have hz₂_ne : z₂ ≠ 0 := hz₂ ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 hD)
    refine ⟨Function.ne_iff.mpr ⟨1, by simpa [z] using hz₂_ne⟩,
      Polynomial.X - Polynomial.C (z₃ / z₂),
      -5, z₂, Polynomial.monic_X_sub_C _, by rw [Polynomial.natDegree_X_sub_C]; omega,
      by norm_num, hz₂_ne, ?_, ?_⟩
    · rw [h_rescaled]; congr 1; symm
      have hc1 : (-5 : ℚ) = -(D⁻¹ ^ 2 * z₂) := by rw [hz₂]; field_simp [hD]
      have hc0 : (5 : ℚ) * (z₃ / z₂) = D⁻¹ ^ 2 * z₃ := by rw [hz₂]; field_simp [hD]
      rw [hz₁, map_zero, zero_mul, zero_sub]
      calc Polynomial.C (-5) * (Polynomial.X - Polynomial.C (z₃ / z₂))
          = Polynomial.C (-5) * Polynomial.X + Polynomial.C (5 * (z₃ / z₂)) := by
              simp only [map_neg, map_mul]; ring
        _ = Polynomial.C (-(D⁻¹ ^ 2 * z₂)) * Polynomial.X + Polynomial.C (D⁻¹ ^ 2 * z₃) := by
              rw [hc1, hc0]
        _ = _ := by simp only [map_neg, map_mul]; ring
    · have hlhs_exp : H_num ^ 2 - Polynomial.C D ^ 2 * curvePoly45 ℚ =
          Polynomial.C (-5 * D ^ 2) * Polynomial.X ^ 5 + Polynomial.C (c₂ ^ 2) * Polynomial.X ^ 4 +
          Polynomial.C (2 * c₁ * c₂ + 25 * D ^ 2) * Polynomial.X ^ 3 +
          Polynomial.C (c₁ ^ 2 + 2 * c₀ * c₂) * Polynomial.X ^ 2 +
          Polynomial.C (2 * c₀ * c₁ - 20 * D ^ 2) * Polynomial.X +
          Polynomial.C (c₀ ^ 2 - 25 * D ^ 2) := by
        simp only [H_num, hc₃, map_zero, zero_mul, zero_add, curvePoly45, polyF45, map_add, map_sub,
          map_mul, map_neg, map_pow, map_ofNat]; ring
      have hrhs_exp : A * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
          Polynomial.C z₃) = Polynomial.C (-z₂) * Polynomial.X ^ 5 +
          Polynomial.C (z₃ + E₁ * z₂) * Polynomial.X ^ 4 +
          Polynomial.C (-E₁ * z₃ - E₂ * z₂) * Polynomial.X ^ 3 +
          Polynomial.C (E₂ * z₃ + E₃ * z₂) * Polynomial.X ^ 2 +
          Polynomial.C (-E₃ * z₃ - E₄ * z₂) * Polynomial.X + Polynomial.C (E₄ * z₃) := by
        dsimp only [A]; rw [hz₁]
        simp only [map_zero, zero_mul, zero_sub, map_add, map_sub, map_mul, map_neg]; ring
      have hc3 := congrArg (fun p : Polynomial ℚ => p.coeff 3)
        (hlhs_exp.symm.trans (h_eq.trans hrhs_exp))
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc3
      norm_num at hc3
      have h_x3 : -5 * D ^ 2 * E₁ ^ 2 + 5 * D ^ 2 * E₂ + 25 * D ^ 2 + E₁ * c₂ ^ 2 + 2 * c₁ * c₂ =
          0 := by
        rw [hz₂, show z₃ = c₂ ^ 2 - 5 * E₁ * D ^ 2 by dsimp only [z₃]; rw [hc₃, hz₂]; ring] at hc3
        linarith only [hc3]
      intro i
      have hrk : rkummerRat45 (Polynomial.X - Polynomial.C (z₃ / z₂))
          ((-H) %ₘ (Polynomial.X - Polynomial.C (z₃ / z₂))) = ![0, 1, z₃ / z₂, (z₃ / z₂) ^ 2] := by
        simp [rkummerRat45]
      change z i = z₂ * rkummerRat45 _ _ i; rw [hrk]
      fin_cases i
      · simp [z, hz₁]
      · simp [z]
      · simp [z]; field_simp [hz₂_ne]
      · change z₄ = z₂ * (z₃ / z₂) ^ 2
        dsimp only [z₄, z₂, z₃, W, rest]; rw [hc₃]; field_simp [hD]
        linear_combination (25 * D ^ 4) * h_x3
  · have hz₁_ne : z₁ ≠ 0 := pow_ne_zero 2 hc₃
    let s₁' : ℚ := z₂ / z₁; let s₂' : ℚ := z₃ / z₁; let ℓ : ℚ := z₁ / D ^ 2
    let a_red : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂'
    have hdeg_lin : ∀ a b : ℚ,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree < ((2 : ℕ) : WithBot ℕ) :=
      fun a b => (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
        simp [Polynomial.coeff_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]
    have ha_monic : a_red.Monic := by
      rw [show a_red = Polynomial.X ^ 2 + (Polynomial.C (-s₁') * Polynomial.X + Polynomial.C s₂') by
        dsimp only [a_red]; rw [map_neg]; ring]
      exact Polynomial.monic_X_pow_add (hdeg_lin (-s₁') s₂')
    have ha_deg_le : a_red.natDegree ≤ 2 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
        simp [a_red, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
          show N ≠ 2 by omega, show (1 : ℕ) ≠ N by omega, show N ≠ 0 by omega]
    have ha_deg2 : a_red.natDegree = 2 :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ha_deg_le (by simp [a_red])
    refine ⟨Function.ne_iff.mpr ⟨0, by simpa [z] using hz₁_ne⟩, a_red, ℓ, z₁, ha_monic, ha_deg_le,
      div_ne_zero hz₁_ne (pow_ne_zero 2 hD), hz₁_ne, ?_, ?_⟩
    · rw [h_rescaled]; congr 1; symm
      have hl1 : ℓ = D⁻¹ ^ 2 * z₁ := by dsimp only [ℓ]; field_simp [hD]
      have hl2 : -(ℓ * s₁') = -(D⁻¹ ^ 2 * z₂) := by dsimp only [ℓ, s₁']; field_simp [hD, hz₁_ne]
      have hl3 : ℓ * s₂' = D⁻¹ ^ 2 * z₃ := by dsimp only [ℓ, s₂']; field_simp [hD, hz₁_ne]
      calc Polynomial.C ℓ * a_red
          = Polynomial.C ℓ * Polynomial.X ^ 2 + Polynomial.C (-(ℓ * s₁')) * Polynomial.X +
              Polynomial.C (ℓ * s₂') := by dsimp only [a_red]; simp only [map_neg, map_mul]; ring
        _ = Polynomial.C (D⁻¹ ^ 2 * z₁) * Polynomial.X ^ 2 +
              Polynomial.C (-(D⁻¹ ^ 2 * z₂)) * Polynomial.X + Polynomial.C (D⁻¹ ^ 2 * z₃) := by
              rw [hl2, hl3, hl1]
        _ = _ := by simp only [map_neg, map_mul]; ring
    · let q_H : Polynomial ℚ :=
        Polynomial.C (-(D⁻¹ * c₃)) * Polynomial.X + Polynomial.C (-(D⁻¹ * (c₃ * s₁' + c₂)))
      let r_H : Polynomial ℚ := Polynomial.C (-(D⁻¹ * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁))) *
        Polynomial.X + Polynomial.C (-(D⁻¹ * (c₀ - c₃ * s₁' * s₂' - c₂ * s₂')))
      have hdiv_id : -H = a_red * q_H + r_H := by
        dsimp only [H, H_num, a_red, q_H, r_H]
        simp only [map_neg, map_add, map_sub, map_mul, map_pow]; ring
      have hmod_eq : (-H) %ₘ a_red = r_H := by
        have hsum : (-H) %ₘ a_red + a_red * ((-H) /ₘ a_red) = a_red * q_H + r_H :=
          (Polynomial.modByMonic_add_div (-H) a_red).trans hdiv_id
        have hdvd : a_red ∣ (-H) %ₘ a_red - r_H := ⟨q_H - (-H) /ₘ a_red, by linear_combination hsum⟩
        refine sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd ?_)
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (Polynomial.degree_modByMonic_lt (-H) ha_monic) ?_)
        rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, ha_deg2]; exact hdeg_lin _ _
      have hrk : rkummerRat45 a_red r_H = ![1, s₁', s₂',
          (1 / 5 : ℚ) * (-(D⁻¹ * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁))) ^ 2 -
            s₁' * (s₁' ^ 2 - s₂' - 5)] := by
        have hr1 : r_H.coeff 1 = -(D⁻¹ * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁)) := by
          dsimp only [r_H]
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
        have ha1 : -a_red.coeff 1 = s₁' := by simp [a_red]
        have ha0 : a_red.coeff 0 = s₂' := by simp [a_red]
        simp [rkummerRat45, ha_deg2, ha1, ha0, hr1]
      intro i; rw [hmod_eq, hrk]
      fin_cases i
      · simp [z]
      · simp [z, s₁']; field_simp [hz₁_ne]
      · simp [z, s₂']; field_simp [hz₁_ne]
      · change z₄ = z₁ * ((1 / 5 : ℚ) * (-(D⁻¹ * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁))) ^ 2 -
          s₁' * (s₁' ^ 2 - s₂' - 5))
        have hW_rel : c₃ ^ 3 * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁) =
            c₃ ^ 2 * W + 5 * D ^ 2 * (5 * D ^ 2 - E₁ * c₃ ^ 2 - 3 * c₂ * c₃) := by
          dsimp only [s₁', s₂', z₁, z₂, z₃, W]; field_simp [hc₃]; ring
        have hb1_sq : (-(D⁻¹ * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁))) ^ 2 =
            (c₃ ^ 2 * W + 5 * D ^ 2 * (5 * D ^ 2 - E₁ * c₃ ^ 2 - 3 * c₂ * c₃)) ^ 2 /
              (D ^ 2 * c₃ ^ 6) := by
          have hsq : c₃ ^ 6 * (c₃ * (s₁' ^ 2 - s₂') + c₂ * s₁' + c₁) ^ 2 =
              (c₃ ^ 2 * W + 5 * D ^ 2 * (5 * D ^ 2 - E₁ * c₃ ^ 2 - 3 * c₂ * c₃)) ^ 2 := by
            rw [← hW_rel]; ring
          field_simp [hc₃, hD]; linarith only [hsq]
        rw [hb1_sq]; dsimp only [s₁', s₂', z₁, z₂, z₃, z₄, W, rest]; field_simp [hc₃, hD]; ring

end SingmastersConjecture
