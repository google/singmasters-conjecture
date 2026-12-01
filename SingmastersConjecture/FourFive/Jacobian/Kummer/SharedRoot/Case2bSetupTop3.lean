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

section Helpers
open Polynomial

private lemma c2b_rkummerRat45_quad (r₁ r₂ m c : ℚ) :
    rkummerRat45 ((X - C r₁) * (X - C r₂)) (C m * (X - C r₁) + C c) =
      ![1, r₁ + r₂, r₁ * r₂, (1 / 5 : ℚ) * m ^ 2 - (r₁ + r₂) * ((r₁ + r₂) ^ 2 - r₁ * r₂ - 5)] := by
  set a : Polynomial ℚ := (X - C r₁) * (X - C r₂); set b : Polynomial ℚ := C m * (X - C r₁) + C c
  have hdeg : a.natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have ha_exp : a = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    simp only [a, map_add, map_mul]; ring
  rw [rkummerRat45, if_neg (by omega), if_neg (by omega), if_pos hdeg,
    show a.coeff 1 = -(r₁ + r₂) by rw [ha_exp]; simp [coeff_X_pow],
    show a.coeff 0 = r₁ * r₂ by rw [ha_exp]; simp [coeff_X_pow, coeff_C],
    show b.coeff 1 = m by simp [b, coeff_X], neg_neg]
private lemma c2b_coprime {a b : ℚ} (hab : a ≠ b) : IsCoprime (X - C a) (X - C b) :=
  ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
    rw [← (by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one] :
      C (b - a)⁻¹ * C (b - a) = (1 : Polynomial ℚ)), map_sub]; ring⟩
private lemma c2b_cubic_coeffs (a₃ a₂ a₁ a₀ : ℚ) :
    let p : Polynomial ℚ := C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
    p.coeff 3 = a₃ ∧ p.coeff 2 = a₂ ∧ p.coeff 1 = a₁ ∧ p.coeff 0 = a₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow, coeff_X, coeff_C]
private lemma c2b_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => by fin_cases i <;> assumption
private lemma c2b_fin3_sym {P : Fin 4 → Fin 4 → Prop} (hs : ∀ i j, P i j → P j i)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h11 : P 1 1) (h12 : P 1 2) (h22 : P 2 2) :
    ∀ i j : Fin 4, i.val ≤ 2 → j.val ≤ 2 → P i j := fun i j hi hj => by
  fin_cases i <;> fin_cases j <;> simp at hi hj <;>
    first | assumption | exact hs _ _ (by assumption)
end Helpers

set_option maxHeartbeats 800000 in
-- 6 bivariate-quartic linear_combination identities in htop3.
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
              y₂))) := by
  open Polynomial in
  have hdiff_ne : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hdiff
  have hDcl_ne : 2 * yr * (h₁ - h₂) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hyr) hdiff_ne
  have hF_eval : ∀ t : ℚ, (curvePoly45 ℚ).eval t = j45Sr2Fr t := fun _ => by
    simp [curvePoly45, polyF45, j45Sr2Fr]
  have hFr_eq : yr ^ 2 = j45Sr2Fr r := hFr.trans (hF_eval r)
  have hFr_ne : j45Sr2Fr r ≠ 0 := hFr_eq ▸ pow_ne_zero 2 hyr
  have hFpr_eval : (curvePoly45 ℚ).derivative.eval r = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
    rw [show (curvePoly45 ℚ).derivative = C 5 * (5 * X ^ 4 - 15 * X ^ 2 + 4) by
      simp [curvePoly45, polyF45, map_ofNat]; ring]; simp
  have hG2_tay : ∀ t : ℚ, j45Sr2G1 r t - 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) = t * j45Sr2G2 r t :=
    fun _ => by dsimp only [j45Sr2G1, j45Sr2G2]; ring
  have hX_rat : ∀ h y, j45Sr2X r h (j45Sr2X4 r h yr y) =
      rkummerRat45 ((X - C r) * (X - C (r + h))) (C ((y - yr) / h) * (X - C r) + C yr) := fun h y =>
    by rw [c2b_rkummerRat45_quad]; ext i; fin_cases i <;> simp [j45Sr2X, j45Sr2X4] <;> ring
  have hAcl_exp : j45Sr2Acl r h₁ h₂ =
      X ^ 4 - C (2 * r + (r + h₁) + (r + h₂)) * X ^ 3 +
        C (r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r + h₂)) * X ^ 2 -
        C (r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂)) * X +
        C (r ^ 2 * (r + h₁) * (r + h₂)) := by
    dsimp only [j45Sr2Acl]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  set x₄ : ℚ := j45Sr2X4 r h₁ yr y₁; set y₄ : ℚ := j45Sr2X4 r h₂ yr y₂
  set b₁ : ℚ := (y₁ - yr) / h₁; set d₁ : ℚ := (y₂ - yr) / h₂
  set b1sq : ℚ := 5 * (x₄ + (r + (r + h₁)) * ((r + (r + h₁)) ^ 2 - r * (r + h₁) - 5))
  set d1sq : ℚ := 5 * (y₄ + (r + (r + h₂)) * ((r + (r + h₂)) ^ 2 - r * (r + h₂) - 5))
  have hb1sq : b1sq = b₁ ^ 2 := by dsimp only [b1sq, x₄, j45Sr2X4, b₁]; ring
  have hd1sq : d1sq = d₁ ^ 2 := by dsimp only [d1sq, y₄, j45Sr2X4, d₁]; ring
  have hy1_lin : y₁ = yr + b₁ * h₁ := by dsimp only [b₁]; field_simp [hh₁]; ring
  have hy2_lin : y₂ = yr + d₁ * h₂ := by dsimp only [d₁]; field_simp [hh₂]; ring
  have hslope : ∀ {h y sl sl2 : ℚ}, h ≠ 0 → y ^ 2 = (curvePoly45 ℚ).eval (r + h) →
      y = yr + sl * h → sl2 = sl ^ 2 → 2 * yr * sl = j45Sr2G1 r h - sl2 * h := by
    intro h y sl sl2 hh hFy hyl hsl2
    have h1 : y ^ 2 - yr ^ 2 = h * j45Sr2G1 r h := by
      rw [hFy, hF_eval, hFr_eq]; dsimp only [j45Sr2Fr, j45Sr2G1]; ring
    have hm : h * (2 * yr * sl - (j45Sr2G1 r h - sl ^ 2 * h)) = 0 := by
      rw [hyl] at h1; linear_combination h1
    rw [hsl2]; linarith [(mul_eq_zero.mp hm).resolve_left hh]
  have h2yrb1 := hslope hh₁ hF₁ hy1_lin hb1sq; have h2yrd1 := hslope hh₂ hF₂ hy2_lin hd1sq
  set c0_exp : ℚ := -5 * h₁ * r ^ 2 * y₄ + 20 * h₁ * r + 50 * h₁ + 5 * h₂ * r ^ 2 * x₄ -
    20 * h₂ * r - 50 * h₂ + 5 * r ^ 3 * x₄ - 5 * r ^ 3 * y₄
  have hHcl_exp : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ =
      C (j45Sr2C3 r h₁ h₂ x₄ y₄) * X ^ 3 + C (j45Sr2C2 r h₁ h₂ x₄ y₄) * X ^ 2 +
      C (j45Sr2C1 r h₁ h₂ x₄ y₄) * X + C c0_exp := by
    dsimp only [j45Sr2Hcl]
    rw [hFpr_eval, show j45Sr2X4 r h₁ yr y₁ = x₄ from rfl, show j45Sr2X4 r h₂ yr y₂ = y₄ from rfl]
    dsimp only [j45Sr2Fr, j45Sr2G2, j45Sr2C3, j45Sr2C2, j45Sr2C1, c0_exp]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  obtain ⟨hc3, hc2, hc1, hc0⟩ := hHcl_exp ▸ c2b_cubic_coeffs (j45Sr2C3 r h₁ h₂ x₄ y₄)
    (j45Sr2C2 r h₁ h₂ x₄ y₄) (j45Sr2C1 r h₁ h₂ x₄ y₄) c0_exp
  have hDcl_sq : (2 * yr * (h₁ - h₂)) ^ 2 = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 := by
    linear_combination 4 * (h₁ - h₂) ^ 2 * hFr_eq
  have hz0 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 0 := by
    simp [j45Sr2ZE1, j45Sr2ZVecC, hc3]
  have hz1 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 1 := by
    simp [j45Sr2ZE1, j45Sr2ZVecC, hc3, hc2, hDcl_sq]
  have hz2 : j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 2 := by
    simp [j45Sr2ZE1, j45Sr2ZVecC, hc3, hc2, hc1, hDcl_sq]
  have hz3 : 20 * j45Sr2Fr r * j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 3 = j45Sr2ZVecC r h₁ h₂ x₄ y₄ 3 := by
    simp only [j45Sr2ZE1, j45Sr2ZVecC, Matrix.cons_val, hc3, hc2, hc1, hDcl_sq]
    rw [show (2 * r + (r + h₁) + (r + h₂)) * j45Sr2C2 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ +
        (r ^ 2 + 2 * r * (r + h₁ + (r + h₂)) + (r + h₁) * (r + h₂)) * j45Sr2C3 r h₁ h₂ x₄ y₄ ^ 2 -
        j45Sr2C1 r h₁ h₂ x₄ y₄ * j45Sr2C3 r h₁ h₂ x₄ y₄ + j45Sr2C2 r h₁ h₂ x₄ y₄ ^ 2 =
        (h₁ - h₂) * j45Sr2Wu r h₁ h₂ x₄ y₄ by
      dsimp only [j45Sr2C3, j45Sr2C2, j45Sr2C1, j45Sr2Wu]; ring]
    have hden : 5 * (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) ≠ 0 := mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 hdiff_ne))
    field_simp [hden]; ring
  have hHcl_r : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval r = 2 * yr * (h₁ - h₂) * yr := by
    simp [j45Sr2Hcl, ← hFr_eq]; ring
  have hHcl_u1 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₁) = 2 * yr * (h₁ - h₂) * y₁ := by
    rw [show (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₁) =
      (h₁ - h₂) * (2 * j45Sr2Fr r + h₁ * (j45Sr2G1 r h₁ - b1sq * h₁)) by
        dsimp only [j45Sr2Hcl]; rw [hFpr_eval]; simp; dsimp only [b1sq, x₄]
        linear_combination -(h₁ - h₂) * h₁ * hG2_tay h₁, ← h2yrb1, ← hFr_eq, hy1_lin]; ring
  have hHcl_u2 : (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₂) = 2 * yr * (h₁ - h₂) * y₂ := by
    rw [show (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h₂) =
      (h₁ - h₂) * (2 * j45Sr2Fr r + h₂ * (j45Sr2G1 r h₂ - d1sq * h₂)) by
        dsimp only [j45Sr2Hcl]; rw [hFpr_eval]; simp; dsimp only [d1sq, y₄]
        linear_combination -(h₁ - h₂) * h₂ * hG2_tay h₂, ← h2yrd1, ← hFr_eq, hy2_lin]; ring
  have hdvd_lin : ∀ {h y : ℚ}, h ≠ 0 →
      (j45Sr2Hcl r h₁ h₂ yr y₁ y₂).eval (r + h) = 2 * yr * (h₁ - h₂) * y →
      (X - C r) * (X - C (r + h)) ∣ j45Sr2Hcl r h₁ h₂ yr y₁ y₂ -
          C (2 * yr * (h₁ - h₂)) * (C ((y - yr) / h) * (X - C r) + C yr) := fun hh hev =>
    (c2b_coprime (by intro h; apply hh; linarith)).mul_dvd
      (dvd_iff_isRoot.mpr (by simp [hHcl_r]))
      (dvd_iff_isRoot.mpr (by
        simp only [IsRoot.def, eval_sub, eval_mul, eval_add, eval_X, eval_C, hev]
        field_simp [hh]; ring))
  have hconj8 : j45Sr2Hcl r h₁ h₂ yr y₁ y₂ ^ 2 - C (2 * yr * (h₁ - h₂)) ^ 2 * curvePoly45 ℚ =
      j45Sr2Acl r h₁ h₂ * (C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0) * X ^ 2 -
        C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1) * X + C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2)) := by
    set LHS := j45Sr2Hcl r h₁ h₂ yr y₁ y₂ ^ 2 - C (2 * yr * (h₁ - h₂)) ^ 2 * curvePoly45 ℚ
    set RHS := j45Sr2Acl r h₁ h₂ * (C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0) * X ^ 2 -
      C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1) * X + C (j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2))
    have hD_C : C (2 * yr * (h₁ - h₂)) ^ 2 = C (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) := by
      rw [← map_pow, hDcl_sq]
    have hdvd_r2 : (X - C r) ^ 2 ∣ LHS := by
      set T : Polynomial ℚ := X - C r
      let Q_F : Polynomial ℚ := C (50 * r ^ 3 - 75 * r) + C (50 * r ^ 2 - 25) * T +
        C (25 * r) * T ^ 2 + C 5 * T ^ 3
      let M : Polynomial ℚ := C (j45Sr2G2 r h₁ - b1sq) * (X - C (r + h₂)) -
        C (j45Sr2G2 r h₂ - d1sq) * (X - C (r + h₁))
      have hFtay : curvePoly45 ℚ = C (j45Sr2Fr r) + C ((curvePoly45 ℚ).derivative.eval r) * T +
          T ^ 2 * Q_F := by
        rw [hFpr_eval]; dsimp only [T, Q_F, j45Sr2Fr, curvePoly45, polyF45]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      refine ⟨C ((h₁ - h₂) ^ 2 * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4)) ^ 2) +
        2 * (C ((h₁ - h₂) * 2 * j45Sr2Fr r) +
          C ((h₁ - h₂) * (5 * (5 * r ^ 4 - 15 * r ^ 2 + 4))) * T) * M +
        T ^ 2 * M ^ 2 - C (4 * j45Sr2Fr r * (h₁ - h₂) ^ 2) * Q_F, ?_⟩
      dsimp only [LHS]
      rw [show j45Sr2Hcl r h₁ h₂ yr y₁ y₂ = C ((h₁ - h₂) * 2 * j45Sr2Fr r) +
          C ((h₁ - h₂) * (curvePoly45 ℚ).derivative.eval r) * T + T ^ 2 * M from rfl,
        hD_C, hFpr_eval, hFtay, hFpr_eval]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    have hdvd_LHS : j45Sr2Acl r h₁ h₂ ∣ LHS :=
      ((c2b_coprime (by intro h; apply hh₂; linarith)).pow_left.mul_left
        (c2b_coprime (by intro h; apply hdiff; linarith))).mul_dvd
        ((c2b_coprime (by intro h; apply hh₁; linarith)).pow_left.mul_dvd hdvd_r2
          (dvd_iff_isRoot.mpr (by simp [LHS, hHcl_u1, ← hF₁]; ring)))
        (dvd_iff_isRoot.mpr (by simp [LHS, hHcl_u2, ← hF₂]; ring))
    have hdiff_deg : (LHS - RHS).degree < (j45Sr2Acl r h₁ h₂).degree := by
      rw [show (j45Sr2Acl r h₁ h₂).degree = (4 : ℕ) by
        dsimp only [j45Sr2Acl]; simp only [degree_mul, degree_pow, degree_X_sub_C]; rfl]
      set c₃ := j45Sr2C3 r h₁ h₂ x₄ y₄; set c₂ := j45Sr2C2 r h₁ h₂ x₄ y₄
      set c₁ := j45Sr2C1 r h₁ h₂ x₄ y₄; set D2 := 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2
      set E₁ := 2 * r + (r + h₁) + (r + h₂)
      set E₂ := r ^ 2 + 2 * r * ((r + h₁) + (r + h₂)) + (r + h₁) * (r + h₂)
      set E₃ := r ^ 2 * ((r + h₁) + (r + h₂)) + 2 * r * (r + h₁) * (r + h₂)
      set E₄ := r ^ 2 * (r + h₁) * (r + h₂)
      set Z0 := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 0; set Z1 := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 1
      set Z2 := j45Sr2ZE1 r h₁ h₂ yr y₁ y₂ 2
      have hZ0 : Z0 = c₃ ^ 2 := hz0; have hZ1 : Z1 = 5 * D2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2 := hz1
      have hZ2 : Z2 = c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * Z1 - E₂ * c₃ ^ 2 := by rw [hz2, hZ1]; rfl
      rw [show LHS - RHS =
          C (2 * c₃ * c0_exp + 2 * c₂ * c₁ + 25 * D2 + E₁ * Z2 + E₂ * Z1 + E₃ * Z0) * X ^ 3 +
          C (c₁ ^ 2 + 2 * c₂ * c0_exp - E₂ * Z2 - E₃ * Z1 - E₄ * Z0) * X ^ 2 +
          C (2 * c₁ * c0_exp - 20 * D2 + E₃ * Z2 + E₄ * Z1) * X +
          C (c0_exp ^ 2 - 25 * D2 - E₄ * Z2) by
        dsimp only [LHS, RHS]; rw [hHcl_exp, hD_C, hAcl_exp]
        change (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c0_exp) ^ 2 -
          C D2 * (5 * (X ^ 5 - 5 * X ^ 3 + 4 * X + 5)) -
          (X ^ 4 - C E₁ * X ^ 3 + C E₂ * X ^ 2 - C E₃ * X + C E₄) *
            (C Z0 * X ^ 2 - C Z1 * X + C Z2) = _
        rw [hZ2, hZ1, hZ0]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring]
      compute_degree!
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_sub hdvd_LHS (dvd_mul_right _ _))
      hdiff_deg)
  have hWVec : j45Sr2WVec r h₁ h₂ y₁ y₂ = j45Sr2WPoly r h₁ h₂ x₄ y₄ := by
    have h4y : 4 * j45Sr2Fr r * (y₁ + y₂) ^ 2 =
        4 * j45Sr2Fr r * (4 * j45Sr2Fr r + 2 * (j45Sr2G1 r h₁ - b1sq * h₁) * h₁ +
          2 * (j45Sr2G1 r h₂ - d1sq * h₂) * h₂ + b1sq * h₁ ^ 2 + d1sq * h₂ ^ 2) +
        2 * ((j45Sr2G1 r h₁ - b1sq * h₁) * (j45Sr2G1 r h₂ - d1sq * h₂)) * h₁ * h₂ := by
      rw [← h2yrb1, ← h2yrd1, hb1sq, hd1sq, ← hFr_eq, hy1_lin, hy2_lin]; ring
    ext i; dsimp only [j45Sr2WVec]; rw [c2b_rkummerRat45_quad]
    revert i; refine c2b_fin4 ?_ rfl rfl ?_
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 * 1 = 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2; ring
    · change 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 *
          ((1 / 5 : ℚ) * ((-y₂ - y₁) / (r + h₂ - (r + h₁))) ^ 2 -
            (r + h₁ + (r + h₂)) * ((r + h₁ + (r + h₂)) ^ 2 - (r + h₁) * (r + h₂) - 5)) = _
      rw [mul_sub, show 4 * j45Sr2Fr r * (h₁ - h₂) ^ 2 *
          ((1 / 5 : ℚ) * ((-y₂ - y₁) / (r + h₂ - (r + h₁))) ^ 2) =
          (4 * j45Sr2Fr r * (y₁ + y₂) ^ 2) / 5 by
        rw [show r + h₂ - (r + h₁) = -(h₁ - h₂) by ring]; field_simp [hdiff_ne]; ring, h4y]
      dsimp only [j45Sr2WPoly, b1sq, d1sq, x₄, y₄]; change _ = _ / 5 - _; ring
  refine ⟨hDcl_ne, hF_eval r, hX_rat h₁ y₁, hX_rat h₂ y₂, hAcl_exp,
    by rw [hc3, hc2, hc1, hc0]; exact hHcl_exp, ⟨hc3, hc2, hc1, hz0, hz1, hz2, hz3⟩,
    hconj8, ⟨hdvd_lin hh₁ hHcl_u1, hdvd_lin hh₂ hHcl_u2⟩, hWVec, fun hKx hKy => ?_⟩
  set fr : ℚ := r ^ 5 - 5 * r ^ 3 + 4 * r + 5
  have hKx' : rkummerQuarticR45 ![1, 2 * r + h₁, r * (r + h₁), x₄] = 0 := hKx
  have hKy' : rkummerQuarticR45 ![1, 2 * r + h₂, r * (r + h₂), y₄] = 0 := hKy
  dsimp only [rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hKx' hKy'
  refine c2b_fin3_sym (fun i j h => by
      rw [add_comm, show ∀ X Y : Fin 4 → ℚ, rkummerBiquad45 j i X Y = rkummerBiquad45 i j X Y from
        fun _ _ => by fin_cases i <;> fin_cases j <;> rfl]; exact h) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [hz0]); (try rw [hz1]); (try rw [hz2])
  all_goals dsimp only [j45Sr2ZVecC, j45Sr2WPoly, j45Sr2X, j45Sr2C3, j45Sr2C2, j45Sr2C1,
    j45Sr2Fr, rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB22_45,
    rkummerB23_45, rkummerB33_45, rkummerSymPair45, rkummerDiagPair45, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · ring
  · linear_combination 500 * fr * (h₁ - h₂) ^ 2 * (hKx' + hKy')
  · linear_combination -1000 * fr * (h₁ - h₂) ^ 2 * (hKx' + hKy')
  · linear_combination 500 * fr * (h₁ - h₂) ^ 3 * (hKx' - hKy')
  · linear_combination 1000 * fr * (h₁ - h₂) ^ 3 * ((r + h₂) * hKx' - (r + h₁) * hKy')

end SingmastersConjecture
