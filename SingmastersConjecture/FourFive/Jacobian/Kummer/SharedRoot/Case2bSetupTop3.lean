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

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_shared_root_deg2_case2b_setup_top3 (r h₁ h₂ yr y₁ y₂ : ℚ)
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hdiff : h₁ ≠ h₂) (hyr : yr ≠ 0)
    (hFr : yr ^ 2 = (curvePoly45 ℚ).eval r)
    (hF₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval (r + h₁))
    (hF₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval (r + h₂)) :
    (2 * yr * (h₁ - h₂) ≠ 0) ∧
    ((curvePoly45 ℚ).eval r = j45Sr2Fr r) ∧
    (j45Sr2X r h₁ (j45Sr2X4 r h₁ yr y₁) =
      rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₁)))
        (Polynomial.C ((y₁ - yr) / h₁) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)) ∧
    (j45Sr2X r h₂ (j45Sr2X4 r h₂ yr y₂) =
      rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₂)))
        (Polynomial.C ((y₂ - yr) / h₂) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)) ∧
    (j45Sr2Acl r h₁ h₂ =
      Polynomial.X ^ 4 - Polynomial.C (2 * r + (r + h₁) + (r + h₂)) * Polynomial.X ^ 3 +
        Polynomial.C (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
          h₂)) * Polynomial.X ^ 2 -
        Polynomial.C (r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂)) * Polynomial.X +
        Polynomial.C (r ^ 2 * (r + h₁) * (r + h₂))) ∧
    (j45Sr2Hcl r h₁ h₂ yr y₁ y₂ =
      Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 1) * Polynomial.X +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 0)) ∧
    ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 3 =
      j45Sr2C3 r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) ∧
     (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 2 =
       j45Sr2C2 r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) ∧
     (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 1 =
       j45Sr2C1 r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) ∧
     j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 =
       j45Sr2ZVecC r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) 0 ∧
     j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 =
       j45Sr2ZVecC r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) 1 ∧
     j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 =
       j45Sr2ZVecC r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) 2 ∧
     20 * j45Sr2Fr r * j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 3 =
       j45Sr2ZVecC r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) 3) ∧
    (j45Sr2Hcl r h₁ h₂ yr y₁ y₂ ^ 2 - Polynomial.C (2 * yr * (h₁ - h₂)) ^ 2 * curvePoly45 ℚ =
      j45Sr2Acl r h₁ h₂ *
        (Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0) * Polynomial.X ^ 2 -
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1) * Polynomial.X +
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2))) ∧
    ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₁)) ∣
       j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
         Polynomial.C (2 * yr * (h₁ - h₂)) *
           (Polynomial.C ((y₁ - yr) / h₁) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) ∧
     (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₂)) ∣
       j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
         Polynomial.C (2 * yr * (h₁ - h₂)) *
           (Polynomial.C ((y₂ - yr) / h₂) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)) ∧
    (j45Sr2WVec r h₁ h₂ y₁ y₂ = j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂)) ∧
    (rkummerQuarticR45 (j45Sr2X r h₁ (j45Sr2X4 r h₁ yr y₁)) = 0 →
     rkummerQuarticR45 (j45Sr2X r h₂ (j45Sr2X4 r h₂ yr y₂)) = 0 →
      ∀ i j : Fin 4, i.val ≤ 2 → j.val ≤ 2 →
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ i *
          j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) j +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ j *
          j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ yr y₁) (j45Sr2X4 r h₂ yr y₂) i =
          2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
            rkummerBiquad45 i j (j45Sr2X r h₁ (j45Sr2X4 r h₁ yr y₁)) (j45Sr2X r h₂ (j45Sr2X4 r h₂ yr
              y₂))) :=
by
  have hdiff_ne : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hdiff
  have hDcl_ne : 2 * yr * (h₁ - h₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hyr) hdiff_ne
  have hF_eval : ∀ t : ℚ, (curvePoly45 ℚ).eval t = j45Sr2Fr t := fun t => by
    simp [curvePoly45, polyF45, j45Sr2Fr]
  have hFr_eval : (curvePoly45 ℚ).eval r = j45Sr2Fr r := hF_eval r
  have hFr_eq : yr ^ 2 = j45Sr2Fr r := hFr.trans hFr_eval
  have hFr_ne : j45Sr2Fr r ≠ 0 := by rw [← hFr_eq]; exact pow_ne_zero 2 hyr
  have hF_deriv_poly : (curvePoly45 ℚ).derivative =
      Polynomial.C 5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
    simp [curvePoly45, polyF45, map_ofNat]
    ring
  have hFpr_eval : (curvePoly45 ℚ).derivative.eval r = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
    rw [hF_deriv_poly]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow]
  have hG1_tay : ∀ t : ℚ, j45Sr2Fr (r + t) - j45Sr2Fr r = t * j45Sr2G1 r t := fun t => by
    dsimp only [j45Sr2Fr, j45Sr2G1]; ring
  have hG2_tay : ∀ t : ℚ, j45Sr2G1 r t - 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) = t * j45Sr2G2 r t :=
    fun t => by dsimp only [j45Sr2G1, j45Sr2G2]; ring
  have hX_rat : ∀ (h y : ℚ),
      j45Sr2X r h (j45Sr2X4 r h yr y) =
        rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h)))
          (Polynomial.C ((y - yr) / h) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) := by
    intro h y
    set a : Polynomial ℚ := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h))
    set b : Polynomial ℚ :=
      Polynomial.C ((y - yr) / h) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr
    have ha_deg : a.natDegree = 2 := by
      dsimp only [a]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero (r +
          h)),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha_exp : a = Polynomial.X ^ 2 - Polynomial.C (2 * r + h) * Polynomial.X +
        Polynomial.C (r * (r + h)) := by
      dsimp only [a]; simp only [map_add, map_mul, map_ofNat]; ring
    have hb_exp : b = Polynomial.C ((y - yr) / h) * Polynomial.X +
        Polynomial.C (yr - (y - yr) / h * r) := by
      dsimp only [b]; simp only [map_sub, map_mul]; ring
    have ha1 : a.coeff 1 = -(2 * r + h) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha0 : a.coeff 0 = r * (r + h) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hb1 : b.coeff 1 = (y - yr) / h := by
      rw [hb_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
      norm_num
    have hd0 : a.natDegree ≠ 0 := by omega
    have hd1 : a.natDegree ≠ 1 := by omega
    have hneg : -(-(2 * r + h)) = 2 * r + h := by ring
    have h3 : (1 / 5 : ℚ) * ((y - yr) / h) ^ 2 - (2 * r + h) * ((2 * r + h) ^ 2 - r * (r + h) - 5) =
        j45Sr2X4 r h yr y := by
      dsimp only [j45Sr2X4]; ring
    rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos ha_deg, ha1, ha0, hb1, hneg]
    dsimp only [j45Sr2X]
    rw [h3]
  have hX1 : j45Sr2X r h₁ (j45Sr2X4 r h₁ yr y₁) =
      rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₁)))
        (Polynomial.C ((y₁ - yr) / h₁) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) :=
    hX_rat h₁ y₁
  have hX2 : j45Sr2X r h₂ (j45Sr2X4 r h₂ yr y₂) =
      rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₂)))
        (Polynomial.C ((y₂ - yr) / h₂) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) :=
    hX_rat h₂ y₂
  have hAcl_exp : j45Sr2Acl r h₁ h₂ =
      Polynomial.X ^ 4 - Polynomial.C (2 * r + (r + h₁) + (r + h₂)) * Polynomial.X ^ 3 +
        Polynomial.C (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r +
          h₂)) * Polynomial.X ^ 2 -
        Polynomial.C (r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂)) * Polynomial.X +
        Polynomial.C (r ^ 2 * (r + h₁) * (r + h₂)) := by
    dsimp only [j45Sr2Acl]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  set x₄ : ℚ := j45Sr2X4 r h₁ yr y₁
  set y₄ : ℚ := j45Sr2X4 r h₂ yr y₂
  set b₁ : ℚ := (y₁ - yr) / h₁
  set d₁ : ℚ := (y₂ - yr) / h₂
  set b1sq : ℚ := 5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5))
  set d1sq : ℚ := 5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5))
  have hb1sq : b1sq = b₁ ^ 2 := by dsimp only [b1sq, x₄, j45Sr2X4, b₁]; ring
  have hd1sq : d1sq = d₁ ^ 2 := by dsimp only [d1sq, y₄, j45Sr2X4, d₁]; ring
  have hy1_lin : y₁ = yr + b₁ * h₁ := by dsimp only [b₁]; field_simp [hh₁]; ring
  have hy2_lin : y₂ = yr + d₁ * h₂ := by dsimp only [d₁]; field_simp [hh₂]; ring
  have h2yrb1 : 2 * yr * b₁ = j45Sr2G1 r h₁ - b1sq * h₁ := by
    have hmul' : h₁ * (2 * yr * b₁ - (j45Sr2G1 r h₁ - b1sq * h₁)) = 0 := by
      have h1 : y₁ ^ 2 - yr ^ 2 = h₁ * j45Sr2G1 r h₁ := by
        rw [hF₁, hF_eval, hFr_eq]; exact hG1_tay h₁
      have h2 : y₁ ^ 2 - yr ^ 2 = h₁ * (2 * yr * b₁ + b₁ ^ 2 * h₁) := by
        rw [hy1_lin]; ring
      rw [hb1sq]
      linear_combination h2.symm.trans h1
    rcases mul_eq_zero.mp hmul' with h0 | h0
    · exact absurd h0 hh₁
    · linarith only [h0]
  have h2yrd1 : 2 * yr * d₁ = j45Sr2G1 r h₂ - d1sq * h₂ := by
    have hmul' : h₂ * (2 * yr * d₁ - (j45Sr2G1 r h₂ - d1sq * h₂)) = 0 := by
      have h1 : y₂ ^ 2 - yr ^ 2 = h₂ * j45Sr2G1 r h₂ := by
        rw [hF₂, hF_eval, hFr_eq]; exact hG1_tay h₂
      have h2 : y₂ ^ 2 - yr ^ 2 = h₂ * (2 * yr * d₁ + d₁ ^ 2 * h₂) := by
        rw [hy2_lin]; ring
      rw [hd1sq]
      linear_combination h2.symm.trans h1
    rcases mul_eq_zero.mp hmul' with h0 | h0
    · exact absurd h0 hh₂
    · linarith only [h0]
  set c0_exp : ℚ :=
    -5 * h₁ * r ^ 2 * y₄ + 20 * h₁ * r + 50 * h₁ + 5 * h₂ * r ^ 2 * x₄ -
      20 * h₂ * r - 50 * h₂ + 5 * r ^ 3 * x₄ - 5 * r ^ 3 * y₄
  have hHcl_exp : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ =
      Polynomial.C (j45Sr2C3 r h₁ h₂ x₄ y₄) * Polynomial.X ^ 3 +
      Polynomial.C (j45Sr2C2 r h₁ h₂ x₄ y₄) * Polynomial.X ^ 2 +
      Polynomial.C (j45Sr2C1 r h₁ h₂ x₄ y₄) * Polynomial.X +
      Polynomial.C c0_exp := by
    dsimp only [j45Sr2Hcl]
    rw [hFpr_eval]
    dsimp only [j45Sr2Fr, j45Sr2G2, j45Sr2C3, j45Sr2C2, j45Sr2C1, c0_exp]
    change Polynomial.C ((h₁ - h₂) * 2 * (5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5))) +
      Polynomial.C ((h₁ - h₂) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4))) * (Polynomial.X -
        Polynomial.C r) +
      (Polynomial.X - Polynomial.C r) ^ 2 *
        (Polynomial.C (5 * (h₁ ^ 3 + 5 * r * h₁ ^ 2 + (10 * r ^ 2 - 5) * h₁ +
          (10 * r ^ 3 - 15 * r)) -
            5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5))) *
          (Polynomial.X - Polynomial.C (r + h₂)) -
         Polynomial.C (5 * (h₂ ^ 3 + 5 * r * h₂ ^ 2 + (10 * r ^ 2 - 5) * h₂ +
           (10 * r ^ 3 - 15 * r)) -
            5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5))) *
          (Polynomial.X - Polynomial.C (r + h₁))) = _
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hc3 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 3 = j45Sr2C3 r h₁ h₂ x₄ y₄ := by
    rw [hHcl_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc2 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 2 = j45Sr2C2 r h₁ h₂ x₄ y₄ := by
    rw [hHcl_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 1 = j45Sr2C1 r h₁ h₂ x₄ y₄ := by
    rw [hHcl_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc0 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 0 = c0_exp := by
    rw [hHcl_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hHcl_form : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ =
      Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 1) * Polynomial.X +
        Polynomial.C ((j45Sr2Hcl r h₁ h₂ yr y₁ y₂).coeff 0) := by
    rw [hc3, hc2, hc1, hc0]
    exact hHcl_exp
  have hDcl_sq : (2 * yr * (h₁ - h₂)) ^ 2 = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 := by
    linear_combination 4 * (h₁ - h₂) ^ 2 * hFr_eq
  have hz0 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 := by
    dsimp only [j45Sr2ZE1, j45Sr2ZVecC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc3]
  have hz1 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 := by
    dsimp only [j45Sr2ZE1, j45Sr2ZVecC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc3, hc2, hDcl_sq]
  have hz2 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 2 := by
    dsimp only [j45Sr2ZE1, j45Sr2ZVecC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc3, hc2, hc1, hDcl_sq]
  have hz3 : 20 * j45Sr2Fr r * j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 3 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 := by
    dsimp only [j45Sr2ZE1, j45Sr2ZVecC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc3, hc2, hc1, hDcl_sq]
    have hW : (2 * r + (r + h₁) + (r + h₂)) * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ +
        (r ^ 2 + 2 * r * (r + h₁ + (r + h₂)) + (r + h₁) * (r + h₂)) * j45Sr2C3 r h₁ h₂ x₄ y₄ ^ 2 -
        j45Sr2C1 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ + j45Sr2C2 r h₁ h₂ x₄ y₄ ^ 2 =
        (h₁ - h₂) * j45Sr2Wu r h₁ h₂ x₄ y₄ := by
      dsimp only [j45Sr2C3, j45Sr2C2, j45Sr2C1, j45Sr2Wu]; ring
    rw [hW]
    have hden : 5 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2
        hdiff_ne))
    field_simp [hden]
    ring
  have hcop_lin : ∀ a b : ℚ, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X -
      Polynomial.C b) := by
    intro a b hab
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hcc : Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hba, map_one]
    calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          (-Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
        = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
      _ = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by rw [map_sub]
      _ = 1 := hcc
  have hHcl_r : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval r = 2 * yr * (h₁ - h₂) * yr := by
    dsimp only [j45Sr2Hcl]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
    rw [← hFr_eq]; ring
  have hHcl_u1 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₁) = 2 * yr * (h₁ - h₂) * y₁ := by
    have h1 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₁) =
        (h₁ - h₂) * (2 * j45Sr2Fr r + h₁ * (j45Sr2G1 r h₁ - b1sq * h₁)) := by
      dsimp only [j45Sr2Hcl]
      rw [hFpr_eval]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hG2 := hG2_tay h₁
      dsimp only [b1sq, x₄]
      linear_combination -(h₁ - h₂) * h₁ * hG2
    rw [h1, ← h2yrb1, ← hFr_eq, hy1_lin]; ring
  have hHcl_u2 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₂) = 2 * yr * (h₁ - h₂) * y₂ := by
    have h1 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₂) =
        (h₁ - h₂) * (2 * j45Sr2Fr r + h₂ * (j45Sr2G1 r h₂ - d1sq * h₂)) := by
      dsimp only [j45Sr2Hcl]
      rw [hFpr_eval]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hG2 := hG2_tay h₂
      dsimp only [d1sq, y₄]
      linear_combination -(h₁ - h₂) * h₂ * hG2
    rw [h1, ← h2yrd1, ← hFr_eq, hy2_lin]; ring
  have hdvd_9a : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₁)) ∣
      j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
        Polynomial.C (2 * yr * (h₁ - h₂)) *
          (Polynomial.C ((y₁ - yr) / h₁) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) := by
    set P₁ : Polynomial ℚ :=
      j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
        Polynomial.C (2 * yr * (h₁ - h₂)) *
          (Polynomial.C ((y₁ - yr) / h₁) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)
    have hr : Polynomial.X - Polynomial.C r ∣ P₁ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [P₁]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add, hHcl_r]
    have hu1 : Polynomial.X - Polynomial.C (r + h₁) ∣ P₁ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [P₁]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hHcl_u1]
      have hval : (y₁ - yr) / h₁ * (r + h₁ - r) + yr = y₁ := by field_simp [hh₁]; ring
      rw [hval, sub_self]
    exact (hcop_lin r (r + h₁) (by intro h; apply hh₁; linarith)).mul_dvd hr hu1
  have hdvd_9b : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₂)) ∣
      j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
        Polynomial.C (2 * yr * (h₁ - h₂)) *
          (Polynomial.C ((y₂ - yr) / h₂) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr) := by
    set P₂ : Polynomial ℚ :=
      j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
        Polynomial.C (2 * yr * (h₁ - h₂)) *
          (Polynomial.C ((y₂ - yr) / h₂) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr)
    have hr : Polynomial.X - Polynomial.C r ∣ P₂ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [P₂]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add, hHcl_r]
    have hu2 : Polynomial.X - Polynomial.C (r + h₂) ∣ P₂ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [P₂]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hHcl_u2]
      have hval : (y₂ - yr) / h₂ * (r + h₂ - r) + yr = y₂ := by field_simp [hh₂]; ring
      rw [hval, sub_self]
    exact (hcop_lin r (r + h₂) (by intro h; apply hh₂; linarith)).mul_dvd hr hu2
  have hconj8 : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ ^ 2 -
      Polynomial.C (2 * yr * (h₁ - h₂)) ^ 2 * curvePoly45 ℚ =
      j45Sr2Acl r h₁ h₂ *
        (Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0) * Polynomial.X ^ 2 -
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1) * Polynomial.X +
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2)) := by
    set LHS : Polynomial ℚ :=
      j45Sr2Hcl r h₁ h₂ yr y₁ y₂ ^ 2 - Polynomial.C (2 * yr * (h₁ - h₂)) ^ 2 * curvePoly45 ℚ
    set RHS : Polynomial ℚ :=
      j45Sr2Acl r h₁ h₂ *
        (Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0) * Polynomial.X ^ 2 -
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1) * Polynomial.X +
         Polynomial.C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2))
    have hD_C : Polynomial.C (2 * yr * (h₁ - h₂)) ^ 2 =
        Polynomial.C (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) := by
      rw [← map_pow, hDcl_sq]
    have hdvd_r2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ LHS := by
      set T : Polynomial ℚ := Polynomial.X - Polynomial.C r
      let Q_F : Polynomial ℚ :=
        Polynomial.C (50 * r ^ 3 - 75 * r) + Polynomial.C (50 * r ^ 2 - 25) * T +
          Polynomial.C (25 * r) * T ^ 2 + Polynomial.C 5 * T ^ 3
      have hFtay : curvePoly45 ℚ = Polynomial.C (j45Sr2Fr r) +
          Polynomial.C ((curvePoly45 ℚ).derivative.eval r) * T + T ^ 2 * Q_F := by
        rw [hFpr_eval]
        dsimp only [T, Q_F, j45Sr2Fr, curvePoly45, polyF45]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      let M : Polynomial ℚ :=
        Polynomial.C (j45Sr2G2 r h₁ - b1sq) * (Polynomial.X - Polynomial.C (r + h₂)) -
        Polynomial.C (j45Sr2G2 r h₂ - d1sq) * (Polynomial.X - Polynomial.C (r + h₁))
      have hH_T : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ =
          Polynomial.C ((h₁ - h₂) * 2 * j45Sr2Fr r) +
          Polynomial.C ((h₁ - h₂) * (curvePoly45 ℚ).derivative.eval r) * T + T ^ 2 * M := by
        rfl
      refine ⟨Polynomial.C ((h₁ - h₂) ^ 2 * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4)) ^ 2) +
        2 * (Polynomial.C ((h₁ - h₂) * 2 * j45Sr2Fr r) +
          Polynomial.C ((h₁ - h₂) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4))) * T) * M +
        T ^ 2 * M ^ 2 - Polynomial.C (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * Q_F, ?_⟩
      dsimp only [LHS]
      rw [hH_T, hD_C, hFpr_eval, hFtay, hFpr_eval]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hdvd_u1 : Polynomial.X - Polynomial.C (r + h₁) ∣ LHS := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [LHS]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, hHcl_u1, ← hF₁]
      ring
    have hdvd_u2 : Polynomial.X - Polynomial.C (r + h₂) ∣ LHS := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      dsimp only [LHS]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, hHcl_u2, ← hF₂]
      ring
    have hc_r1 : IsCoprime ((Polynomial.X - Polynomial.C r) ^ 2) (Polynomial.X - Polynomial.C (r +
        h₁)) :=
      (hcop_lin r (r + h₁) (by intro h; apply hh₁; linarith)).pow_left
    have hc_r2 : IsCoprime ((Polynomial.X - Polynomial.C r) ^ 2) (Polynomial.X - Polynomial.C (r +
        h₂)) :=
      (hcop_lin r (r + h₂) (by intro h; apply hh₂; linarith)).pow_left
    have hc_12 : IsCoprime (Polynomial.X - Polynomial.C (r + h₁)) (Polynomial.X - Polynomial.C (r +
        h₂)) :=
      hcop_lin (r + h₁) (r + h₂) (by intro h; apply hdiff; linarith)
    have hdvd_LHS : j45Sr2Acl r h₁ h₂ ∣ LHS := by
      dsimp only [j45Sr2Acl]
      exact (hc_r2.mul_left hc_12).mul_dvd (hc_r1.mul_dvd hdvd_r2 hdvd_u1) hdvd_u2
    have hdvd_diff : j45Sr2Acl r h₁ h₂ ∣ LHS - RHS := dvd_sub hdvd_LHS (dvd_mul_right _ _)
    have hAcl_monic : (j45Sr2Acl r h₁ h₂).Monic := by
      dsimp only [j45Sr2Acl]
      exact (((Polynomial.monic_X_sub_C r).pow 2).mul (Polynomial.monic_X_sub_C (r + h₁))).mul
        (Polynomial.monic_X_sub_C (r + h₂))
    have hAcl_deg : (j45Sr2Acl r h₁ h₂).degree = (4 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hAcl_monic.ne_zero]
      dsimp only [j45Sr2Acl]
      have hne1 : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
      have hne2 : Polynomial.X - Polynomial.C (r + h₁) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hne3 : Polynomial.X - Polynomial.C (r + h₂) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.natDegree_mul (mul_ne_zero hne1 hne2) hne3,
        Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hdiff_deg : (LHS - RHS).degree < (j45Sr2Acl r h₁ h₂).degree := by
      rw [hAcl_deg]
      refine (Polynomial.degree_lt_iff_coeff_zero (LHS - RHS) 4).mpr (fun m hm => ?_)
      have hLHS_exp : LHS =
          Polynomial.C (j45Sr2C3 r h₁ h₂ x₄ y₄ ^ 2) * Polynomial.X ^ 6 +
          Polynomial.C (2 * j45Sr2C3 r h₁ h₂ x₄ y₄ * j45Sr2C2 r h₁ h₂ x₄ y₄ -
            5 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2)) * Polynomial.X ^ 5 +
          Polynomial.C (j45Sr2C2 r h₁ h₂ x₄ y₄ ^ 2 + 2 * j45Sr2C3 r h₁ h₂ x₄ y₄ *
            j45Sr2C1 r h₁ h₂ x₄ y₄) *
            Polynomial.X ^ 4 +
          Polynomial.C (2 * j45Sr2C3 r h₁ h₂ x₄ y₄ * c0_exp + 2 * j45Sr2C2 r h₁ h₂ x₄ y₄ *
            j45Sr2C1 r h₁ h₂ x₄ y₄ +
            25 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2)) * Polynomial.X ^ 3 +
          Polynomial.C (j45Sr2C1 r h₁ h₂ x₄ y₄ ^ 2 + 2 * j45Sr2C2 r h₁ h₂ x₄ y₄ * c0_exp) *
            Polynomial.X ^ 2 +
          Polynomial.C (2 * j45Sr2C1 r h₁ h₂ x₄ y₄ * c0_exp - 20 * (4 * j45Sr2Fr r * (h₁ -
            h₂) ^ 2)) *
            Polynomial.X +
          Polynomial.C (c0_exp ^ 2 - 25 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2)) := by
        dsimp only [LHS]
        rw [hHcl_exp, hD_C]
        dsimp only [curvePoly45, polyF45]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      set E₁ : ℚ := 2 * r + (r + h₁) + (r + h₂)
      set E₂ : ℚ := r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r + h₂)
      set E₃ : ℚ := r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂)
      set E₄ : ℚ := r ^ 2 * (r + h₁) * (r + h₂)
      set Z0 : ℚ := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0
      set Z1 : ℚ := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1
      set Z2 : ℚ := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2
      have hRHS_exp : RHS =
          Polynomial.C Z0 * Polynomial.X ^ 6 +
          Polynomial.C (-Z1 - E₁ * Z0) * Polynomial.X ^ 5 +
          Polynomial.C (Z2 + E₁ * Z1 + E₂ * Z0) * Polynomial.X ^ 4 +
          Polynomial.C (-E₁ * Z2 - E₂ * Z1 - E₃ * Z0) * Polynomial.X ^ 3 +
          Polynomial.C (E₂ * Z2 + E₃ * Z1 + E₄ * Z0) * Polynomial.X ^ 2 +
          Polynomial.C (-E₃ * Z2 - E₄ * Z1) * Polynomial.X +
          Polynomial.C (E₄ * Z2) := by
        dsimp only [RHS]
        rw [hAcl_exp]
        dsimp only [E₁, E₂, E₃, E₄, Z0, Z1, Z2]
        simp only [map_add, map_sub, map_mul, map_neg]
        ring
      have hsub_coeff : (LHS - RHS).coeff m = LHS.coeff m - RHS.coeff m :=
          Polynomial.coeff_sub _ _ _
      rw [hsub_coeff, hLHS_exp, hRHS_exp]
      rcases lt_or_ge m 7 with hm7 | hm7
      · interval_cases m
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
          rw [hz0, hz1, hz2]; dsimp only [j45Sr2ZVecC, E₁, E₂, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; ring
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
          rw [hz0, hz1]; dsimp only [j45Sr2ZVecC, E₁, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X, Polynomial.coeff_C]
          norm_num
          rw [hz0]; dsimp only [j45Sr2ZVecC, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C,
          show m ≠ 6 by omega, show m ≠ 5 by omega, show m ≠ 4 by omega,
          show m ≠ 3 by omega, show m ≠ 2 by omega, show 1 ≠ m by omega, show m ≠ 0 by omega,
          ↓reduceIte, mul_zero, add_zero, sub_self]
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_diff hdiff_deg)
  have hWVec : j45Sr2WVec r h₁ h₂ y₁ y₂ = j45Sr2WPoly r h₁ h₂ x₄ y₄ := by
    set u₁ : ℚ := r + h₁
    set u₂ : ℚ := r + h₂
    set a_d : Polynomial ℚ := (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)
    set H_d : Polynomial ℚ :=
      Polynomial.C ((-y₂ - y₁) / (u₂ - u₁)) * (Polynomial.X - Polynomial.C u₁) + Polynomial.C y₁
    have ha_deg : a_d.natDegree = 2 := by
      dsimp only [a_d]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha_exp : a_d = Polynomial.X ^ 2 - Polynomial.C (u₁ + u₂) * Polynomial.X +
        Polynomial.C (u₁ * u₂) := by
      dsimp only [a_d]; simp only [map_add, map_mul]; ring
    have hH_exp : H_d = Polynomial.C ((-y₂ - y₁) / (u₂ - u₁)) * Polynomial.X +
        Polynomial.C (y₁ - (-y₂ - y₁) / (u₂ - u₁) * u₁) := by
      dsimp only [H_d]; simp only [map_sub, map_mul]; ring
    have ha1 : a_d.coeff 1 = -(u₁ + u₂) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha0 : a_d.coeff 0 = u₁ * u₂ := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hH1 : H_d.coeff 1 = (-y₂ - y₁) / (u₂ - u₁) := by
      rw [hH_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
      norm_num
    have hd0 : a_d.natDegree ≠ 0 := by omega
    have hd1 : a_d.natDegree ≠ 1 := by omega
    have hrat_d : rkummerRat45 a_d H_d =
        ![1, u₁ + u₂, u₁ * u₂,
          (1 / 5 : ℚ) * ((-y₂ - y₁) / (u₂ - u₁)) ^ 2 - (u₁ + u₂) * ((u₁ +
            u₂) ^ 2 - u₁ * u₂ - 5)] := by
      have hneg : -(-(u₁ + u₂)) = u₁ + u₂ := by ring
      rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos ha_deg, ha1, ha0, hH1, hneg]
    have h4y : 4 * j45Sr2Fr r * (y₁ + y₂) ^ 2 =
        4 * j45Sr2Fr r * (4 * j45Sr2Fr r + 2 * (j45Sr2G1 r h₁ - b1sq * h₁) * h₁ +
          2 * (j45Sr2G1 r h₂ - d1sq * h₂) * h₂ + b1sq * h₁ ^ 2 + d1sq * h₂ ^ 2) +
        2 * ((j45Sr2G1 r h₁ - b1sq * h₁) * (j45Sr2G1 r h₂ - d1sq * h₂)) * h₁ * h₂ := by
      rw [← h2yrb1, ← h2yrd1, hb1sq, hd1sq, ← hFr_eq, hy1_lin, hy2_lin]
      ring
    have hu21 : u₂ - u₁ ≠ 0 := by dsimp only [u₁, u₂]; intro h; apply hdiff; linarith
    have hsq_clear : 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * ((1 / 5 : ℚ) * ((-y₂ - y₁) / (u₂ - u₁)) ^ 2) =
        (4 * j45Sr2Fr r * (y₁ + y₂) ^ 2) / 5 := by
      have hu21' : u₂ - u₁ = -(h₁ - h₂) := by dsimp only [u₁, u₂]; ring
      rw [hu21']
      field_simp [hdiff_ne]
      ring
    ext i
    change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * rkummerRat45 a_d H_d i = j45Sr2WPoly r h₁ h₂ x₄ y₄ i
    rw [hrat_d]
    fin_cases i
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * 1 = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2; ring
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * (u₁ + u₂) = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * (u₁ +
        u₂); rfl
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * (u₁ * u₂) = 4 * j45Sr2Fr r * (h₁ -
        h₂) ^ 2 * (u₁ * u₂); rfl
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 *
          ((1 / 5 : ℚ) * ((-y₂ - y₁) / (u₂ - u₁)) ^ 2 - (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5)) =
        (4 * j45Sr2Fr r * (4 * j45Sr2Fr r + 2 * (j45Sr2G1 r h₁ - b1sq * h₁) * h₁ +
          2 * (j45Sr2G1 r h₂ - d1sq * h₂) * h₂ + b1sq * h₁ ^ 2 + d1sq * h₂ ^ 2) +
          2 * ((j45Sr2G1 r h₁ - b1sq * h₁) * (j45Sr2G1 r h₂ - d1sq * h₂)) * h₁ * h₂) / 5 -
        (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5) * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2)
      rw [← h4y, mul_sub, hsq_clear]
      ring
  have htop3 : rkummerQuarticR45 (j45Sr2X r h₁ x₄) = 0 →
      rkummerQuarticR45 (j45Sr2X r h₂ y₄) = 0 →
      ∀ i j : Fin 4, i.val ≤ 2 → j.val ≤ 2 →
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ i * j45Sr2WPoly r h₁ h₂ x₄ y₄ j +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ j * j45Sr2WPoly r h₁ h₂ x₄ y₄ i =
          2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
            rkummerBiquad45 i j (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
    intro hKx hKy
    have hsymm : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
        rkummerBiquad45 i j X Y = rkummerBiquad45 j i X Y := fun i j _ _ => by
      fin_cases i <;> fin_cases j <;> rfl
    set fr : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
    have hKx' : rkummerQuarticR45 ![1, 2 * r + h₁, r * (r + h₁), x₄] = 0 := hKx
    have hKy' : rkummerQuarticR45 ![1, 2 * r + h₂, r * (r + h₂), y₄] = 0 := hKy
    dsimp only [rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hKx' hKy'
    have h00 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 0 0 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz0]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2Fr,
        rkummerBiquad45, rkummerB11_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h01 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 0 1 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz0, hz1]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2Fr,
        rkummerBiquad45, rkummerB12_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h02 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 0 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 0 2 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz0, hz2]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2C1, j45Sr2Fr,
        rkummerBiquad45, rkummerB13_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 500 * fr * (h₁ - h₂) ^ 2 * (hKx' + hKy')
    have h11 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 1 1 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz1]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2Fr,
        rkummerBiquad45, rkummerB22_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -1000 * fr * (h₁ - h₂) ^ 2 * (hKx' + hKy')
    have h12 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 1 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 1 2 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz1, hz2]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2C1, j45Sr2Fr,
        rkummerBiquad45, rkummerB23_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 500 * fr * (h₁ - h₂) ^ 3 * (hKx' - hKy')
    have h22 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 +
        j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 * j45Sr2WPoly r h₁ h₂ x₄ y₄ 2 =
        2 * (100 * j45Sr2Fr r * (h₁ - h₂) ^ 2) *
          rkummerBiquad45 2 2 (j45Sr2X r h₁ x₄) (j45Sr2X r h₂ y₄) := by
      rw [hz2]
      dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2C1, j45Sr2Fr,
        rkummerBiquad45, rkummerB33_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 1000 * fr * (h₁ - h₂) ^ 3 * ((r + h₂) * hKx' - (r + h₁) * hKy')
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp at hi hj <;> dsimp only
    · exact h00
    · exact h01
    · exact h02
    · rw [add_comm, hsymm]; exact h01
    · exact h11
    · exact h12
    · rw [add_comm, hsymm]; exact h02
    · rw [add_comm, hsymm]; exact h12
    · exact h22
  exact ⟨hDcl_ne, hFr_eval, hX1, hX2, hAcl_exp, hHcl_form,
    ⟨hc3, hc2, hc1, hz0, hz1, hz2, hz3⟩, hconj8, ⟨hdvd_9a, hdvd_9b⟩, hWVec, htop3⟩

end SingmastersConjecture
