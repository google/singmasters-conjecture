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
-- Ported proof from LEMMA proof graph.
theorem j45_deg2_curve_eqs_and_nb_ne_zero (hirred : Irreducible (polyF45 ℚ))
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b) (hdeg : a.natDegree = 2) :
    let s₁ : ℚ := -a.coeff 1
    let s₂ : ℚ := a.coeff 0
    let b₁ : ℚ := b.coeff 1
    let b₀ : ℚ := b.coeff 0
    let x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
    b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ ∧
    a ^ 2 = Polynomial.X ^ 4 - Polynomial.C (2 * s₁) * Polynomial.X ^ 3 +
      Polynomial.C (s₁ ^ 2 + 2 * s₂) * Polynomial.X ^ 2 -
      Polynomial.C (2 * s₁ * s₂) * Polynomial.X + Polynomial.C (s₂ ^ 2) ∧
    2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2 ∧
    b₀ ^ 2 = -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 ∧
    2 * N_b ≠ 0 ∧
    b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) ∧
    rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 :=
by
  intro s₁ s₂ b₁ b₀ x₄ N_b
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    have ha2 : a.coeff 2 = 1 := by
      rw [← hdeg]
      exact hred.1.coeff_natDegree
    ext n
    rcases lt_or_ge n 3 with hn | hn
    · interval_cases n
      · simp [s₂]
      · simp [s₁]
      · simp [ha2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have ha_deg : a.degree = (2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]
    have hb_lt2 : b.degree < (2 : ℕ) := ha_deg ▸ hred.2.2.1
    have hb_coeff_zero := (Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_lt2
    ext n
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [b₀]
      · simp [b₁]
    · rw [hb_coeff_zero n hn]
      simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have ha2_eq : a ^ 2 = Polynomial.X ^ 4 - Polynomial.C (2 * s₁) * Polynomial.X ^ 3 +
      Polynomial.C (s₁ ^ 2 + 2 * s₂) * Polynomial.X ^ 2 -
      Polynomial.C (2 * s₁ * s₂) * Polynomial.X + Polynomial.C (s₂ ^ 2) := by
    rw [ha_eq]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  set q_poly : Polynomial ℚ :=
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
    Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
    Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
  set R₁ : ℚ := A₁ - s₁ * b₁ ^ 2 - 2 * b₁ * b₀
  set R₀ : ℚ := A₀ + s₂ * b₁ ^ 2 - b₀ ^ 2
  have hF_rem : curvePoly45 ℚ - b ^ 2 - a * q_poly =
      Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
    rw [ha_eq, hb_eq]
    simp only [curvePoly45, polyF45, q_poly, R₁, R₀, A₁, A₀,
      Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hrem_zero : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 := by
    have hdvd : a ∣ Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
      rw [← hF_rem]
      exact dvd_sub hred.2.2.2 (dvd_mul_right a q_poly)
    have hdeg_lt : (Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀).degree < a.degree := by
      have ha_deg : a.degree = (2 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]
      rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
    exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
  have hR1_zero : R₁ = 0 := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem_zero
    simpa using h
  have hR0_zero : R₀ = 0 := by
    have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem_zero
    simpa using h
  have hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2 := by
    dsimp only [R₁, A₁] at hR1_zero
    linarith only [hR1_zero]
  have hR0 : b₀ ^ 2 = -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 := by
    dsimp only [R₀, A₀] at hR0_zero
    linarith only [hR0_zero]
  have hF_eq : curvePoly45 ℚ = b ^ 2 + a * q_poly := by
    have h0 : curvePoly45 ℚ - b ^ 2 - a * q_poly = 0 := hF_rem.trans hrem_zero
    linear_combination h0
  have hNb_ne : N_b ≠ 0 := by
    intro hNb0
    have hf_deg : (polyF45 ℚ).natDegree = 5 := by
      rw [polyF45]
      compute_degree!
    by_cases hb1 : b₁ = 0
    · have hb0_sq : b₀ ^ 2 = 0 := by
        have h : N_b = b₀ ^ 2 := by dsimp only [N_b]; rw [hb1]; ring
        rw [← h, hNb0]
      have hb0 : b₀ = 0 := sq_eq_zero_iff.mp hb0_sq
      have hb_zero : b = 0 := by rw [hb_eq, hb1, hb0]; simp
      have ha_dvd_F : a ∣ curvePoly45 ℚ := by
        simpa [hb_zero] using hred.2.2.2
      rcases ha_dvd_F with ⟨g, hg⟩
      have ha_dvd_f : polyF45 ℚ = a * (Polynomial.C (1 / 5 : ℚ) * g) := by
        have h5 : curvePoly45 ℚ = Polynomial.C 5 * polyF45 ℚ := rfl
        have hmul := congrArg (fun p : Polynomial ℚ => Polynomial.C (1 / 5 : ℚ) * p) hg
        rw [h5] at hmul
        calc polyF45 ℚ = Polynomial.C (1 / 5 : ℚ) * (Polynomial.C 5 * polyF45 ℚ) := by
              rw [← mul_assoc, ← Polynomial.C_mul]
              norm_num
          _ = Polynomial.C (1 / 5 : ℚ) * (a * g) := hmul
          _ = a * (Polynomial.C (1 / 5 : ℚ) * g) := by ring
      rcases hirred.isUnit_or_isUnit ha_dvd_f with hua | hug
      · have := Polynomial.natDegree_eq_zero_of_isUnit hua
        omega
      · have hg0 : Polynomial.C (1 / 5 : ℚ) * g ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at ha_dvd_f
          rw [ha_dvd_f, Polynomial.natDegree_zero] at hf_deg
          omega
        have hdeg_mul := congrArg Polynomial.natDegree ha_dvd_f
        rw [hf_deg, Polynomial.natDegree_mul hred.1.ne_zero hg0, hdeg,
          Polynomial.natDegree_eq_zero_of_isUnit hug] at hdeg_mul
        omega
    · set r : ℚ := -b₀ / b₁
      have hb_eval : b.eval r = 0 := by
        rw [hb_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
        field_simp [hb1]
        ring
      have ha_eval : a.eval r = 0 := by
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        have hnum : (-b₀ / b₁) ^ 2 - s₁ * (-b₀ / b₁) + s₂ = N_b / b₁ ^ 2 := by
          dsimp only [N_b]
          field_simp [hb1]
          ring
        rw [hnum, hNb0, zero_div]
      have hf_eval : (polyF45 ℚ).eval r = 0 := by
        have hev := congrArg (Polynomial.eval r) hF_eq
        simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
          Polynomial.eval_pow, hb_eval, ha_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul, add_zero] at hev
        linarith only [hev]
      rcases Polynomial.dvd_iff_isRoot.mpr hf_eval with ⟨g, hg⟩
      rcases hirred.isUnit_or_isUnit hg with hur | hug
      · have := Polynomial.natDegree_eq_zero_of_isUnit hur
        rw [Polynomial.natDegree_X_sub_C] at this
        omega
      · have hg0 : g ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hg
          rw [hg, Polynomial.natDegree_zero] at hf_deg
          omega
        have hdeg_mul := congrArg Polynomial.natDegree hg
        rw [hf_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hg0,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hug] at hdeg_mul
        omega
  have hDh_ne : 2 * N_b ≠ 0 := mul_ne_zero (by norm_num) hNb_ne
  have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by
    dsimp only [x₄]
    ring
  have hK : rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 := by
    have h25 : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 := by
      have h_id : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] =
          R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
        dsimp only [rkummerQuarticR45, R₁, R₀, A₁, A₀, x₄]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [h_id, hR1_zero, hR0_zero]
      ring
    linarith only [h25]
  exact ⟨ha_eq, hb_eq, ha2_eq, hR1, hR0, hDh_ne, hb1sq, hK⟩

end SingmastersConjecture
