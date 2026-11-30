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
theorem j45_deg2_hnum_structural_div (s₁ s₂ b₁ b₀ : ℚ)
    (hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2)
    (hR0 : b₀ ^ 2 =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2) :
    let a : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂
    let b : Polynomial ℚ := Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    let D_h : ℚ := 2 * N_b
    let c₃ : ℚ :=
      15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
        20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
    let c₂ : ℚ :=
      -b₀ * b₁ ^ 2 - 10 * b₀ * s₁ ^ 3 - 10 * b₀ * s₁ * s₂ - 2 * b₁ ^ 3 * s₁ +
        10 * b₁ * s₁ ^ 4 - 25 * b₁ * s₁ ^ 2 * s₂ - 50 * b₁ * s₁ ^ 2 -
        10 * b₁ * s₂ ^ 2 - 25 * b₁ * s₂
    let c₁ : ℚ :=
      2 * b₀ ^ 2 * b₁ + 3 * b₀ * b₁ ^ 2 * s₁ - 5 * b₀ * s₁ ^ 4 + 35 * b₀ * s₁ ^ 2 * s₂ +
        25 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ ^ 2 - 25 * b₀ * s₂ + b₁ ^ 3 * s₁ ^ 2 +
        3 * b₁ ^ 3 * s₂ - 5 * b₁ * s₁ ^ 5 + 25 * b₁ * s₁ ^ 3 + 30 * b₁ * s₁ * s₂ ^ 2 +
        50 * b₁ * s₁ * s₂
    let c₀ : ℚ :=
      2 * b₀ ^ 3 + 2 * b₀ ^ 2 * b₁ * s₁ + b₀ * b₁ ^ 2 * s₂ + 5 * b₀ * s₁ ^ 3 * s₂ -
        20 * b₀ * s₁ * s₂ ^ 2 - 25 * b₀ * s₁ * s₂ - b₁ ^ 3 * s₁ * s₂ +
        5 * b₁ * s₁ ^ 4 * s₂ - 5 * b₁ * s₁ ^ 2 * s₂ ^ 2 - 25 * b₁ * s₁ ^ 2 * s₂ -
        10 * b₁ * s₂ ^ 3 - 25 * b₁ * s₂ ^ 2
    let H_num : Polynomial ℚ :=
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    (a ∣ H_num - Polynomial.C D_h * b) ∧
    H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
      a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) :=
by
  intro a b N_b D_h c₃ c₂ c₁ c₀ H_num E₁ E₂ z₁ z₂ z₃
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
    dsimp only [a, b, q_poly, R₁, R₀, A₁, A₀]
    simp only [curvePoly45, polyF45,
      Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hR1_zero : R₁ = 0 := by
    dsimp only [R₁, A₁]
    rw [hR1]
    ring
  have hR0_zero : R₀ = 0 := by
    dsimp only [R₀, A₀]
    rw [hR0]
    ring
  have hF_eq : curvePoly45 ℚ = b ^ 2 + a * q_poly := by
    rw [hR1_zero, hR0_zero] at hF_rem
    simp only [map_zero, zero_mul, add_zero] at hF_rem
    linear_combination hF_rem
  set qr₁ : ℚ := 15 * s₁ ^ 2 - 10 * s₂ - 25
  set qr₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁
  set q_div : Polynomial ℚ := Polynomial.C 5 * Polynomial.X + Polynomial.C (10 * s₁)
  set q_rem : Polynomial ℚ := Polynomial.C qr₁ * Polynomial.X + Polynomial.C qr₀
  set L : Polynomial ℚ := -Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ + b₀)
  set w₀ : ℚ := -b₁ * qr₁
  set nh₁ : ℚ :=
    15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
      20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
  set nh₀ : ℚ :=
    -b₀ * b₁ ^ 2 + b₀ * (5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁) - b₁ ^ 3 * s₁ +
      b₁ * (5 * s₁ ^ 4 - 5 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 - 10 * s₂ ^ 2 - 25 * s₂)
  set n_h : Polynomial ℚ := Polynomial.C nh₁ * Polynomial.X + Polynomial.C nh₀
  have hq_poly_eq : q_poly = a * q_div + q_rem := by
    dsimp only [q_poly, a, q_div, q_rem, qr₁, qr₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hLb : L * b = -Polynomial.C (b₁ ^ 2) * a + Polynomial.C N_b := by
    dsimp only [L, b, a, N_b]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hLq : L * q_rem = a * Polynomial.C w₀ + n_h := by
    dsimp only [L, q_rem, a, w₀, n_h, qr₁, qr₀, nh₁, nh₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]
    ring
  have hc3 : c₃ = nh₁ := rfl
  have hc2 : c₂ = nh₀ - s₁ * nh₁ := by
    dsimp only [c₂, nh₀, nh₁]
    ring
  have hc1 : c₁ = D_h * b₁ + s₂ * nh₁ - s₁ * nh₀ := by
    dsimp only [c₁, D_h, N_b, nh₁, nh₀]
    ring
  have hc0 : c₀ = D_h * b₀ + s₂ * nh₀ := by
    dsimp only [c₀, D_h, N_b, nh₀]
    ring
  have hH_abstract : ∀ (D s₁' s₂' b₁' b₀' nh₁' nh₀' : ℚ),
      Polynomial.C nh₁' * Polynomial.X ^ 3 + Polynomial.C (nh₀' - s₁' * nh₁') * Polynomial.X ^ 2 +
        Polynomial.C (D * b₁' + s₂' * nh₁' - s₁' * nh₀') * Polynomial.X +
        Polynomial.C (D * b₀' + s₂' * nh₀') =
      Polynomial.C D * (Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀') +
        (Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂') *
          (Polynomial.C nh₁' * Polynomial.X + Polynomial.C nh₀') := by
    intro D s₁' s₂' b₁' b₀' nh₁' nh₀'
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
    ring
  have hH_eq : H_num = Polynomial.C D_h * b + a * n_h := by
    dsimp only [H_num, a, b, n_h]
    rw [hc3, hc2, hc1, hc0]
    exact hH_abstract D_h s₁ s₂ b₁ b₀ nh₁ nh₀
  have hdiv_Hb : a ∣ H_num - Polynomial.C D_h * b := by
    refine ⟨n_h, ?_⟩
    linear_combination hH_eq
  set Q_quad : Polynomial ℚ :=
    n_h ^ 2 - 2 * Polynomial.C D_h *
      (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀ + Polynomial.C N_b * q_div)
  have hfac_struct : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ = a ^ 2 * Q_quad := by
    have hD_eq : Polynomial.C D_h = 2 * Polynomial.C N_b := by
      dsimp only [D_h]
      simp only [Polynomial.C_mul, map_ofNat]
    have hbn : b * n_h - Polynomial.C N_b * q_rem =
        -a * (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀) := by
      have h0 : L * b * q_rem - b * (L * q_rem) = 0 := by ring
      rw [hLb, hLq] at h0
      linear_combination -h0
    calc H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ
        = (Polynomial.C D_h * b + a * n_h) ^ 2 -
            Polynomial.C D_h ^ 2 * (b ^ 2 + a * (a * q_div + q_rem)) := by
          rw [hH_eq, hF_eq, hq_poly_eq]
      _ = a * (a * n_h ^ 2 + Polynomial.C D_h *
            (2 * (b * n_h) - Polynomial.C D_h * q_rem - Polynomial.C D_h * a * q_div)) := by
          ring
      _ = a * (a * n_h ^ 2 + 2 * Polynomial.C D_h *
            (b * n_h - Polynomial.C N_b * q_rem - Polynomial.C N_b * a * q_div)) := by
          rw [hD_eq]; ring
      _ = a * (a * n_h ^ 2 + 2 * Polynomial.C D_h *
            (-a * (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀) -
              Polynomial.C N_b * a * q_div)) := by
          rw [hbn]
      _ = a ^ 2 * Q_quad := by
          dsimp only [Q_quad]
          ring
  set q₂ : ℚ := nh₁ ^ 2
  set q₁ : ℚ := 2 * nh₁ * nh₀ - 2 * D_h * (b₁ ^ 2 * qr₁ + b₁ * w₀ + 5 * N_b)
  set q₀ : ℚ := nh₀ ^ 2 - 2 * D_h * (b₁ ^ 2 * qr₀ + b₀ * w₀ + 10 * N_b * s₁)
  have hQ_abstract : ∀ (D N nh₁' nh₀' b₁' b₀' qr₁' qr₀' w₀' s₁' : ℚ),
      (Polynomial.C nh₁' * Polynomial.X + Polynomial.C nh₀') ^ 2 -
        2 * Polynomial.C D *
          (Polynomial.C (b₁' ^ 2) * (Polynomial.C qr₁' * Polynomial.X + Polynomial.C qr₀') +
            (Polynomial.C b₁' * Polynomial.X + Polynomial.C b₀') * Polynomial.C w₀' +
            Polynomial.C N * (Polynomial.C 5 * Polynomial.X + Polynomial.C (10 * s₁'))) =
      Polynomial.C (nh₁' ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * nh₁' * nh₀' - 2 * D * (b₁' ^ 2 * qr₁' + b₁' * w₀' + 5 * N)) *
          Polynomial.X +
        Polynomial.C (nh₀' ^ 2 - 2 * D * (b₁' ^ 2 * qr₀' + b₀' * w₀' + 10 * N * s₁')) := by
    intro D N nh₁' nh₀' b₁' b₀' qr₁' qr₀' w₀' s₁'
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hQ_eq : Q_quad =
      Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀ := by
    dsimp only [Q_quad, n_h, q_rem, b, q_div, q₂, q₁, q₀]
    exact hQ_abstract D_h N_b nh₁ nh₀ b₁ b₀ qr₁ qr₀ w₀ s₁
  set E₃ : ℚ := 2 * s₁ * s₂
  set E₄ : ℚ := s₂ ^ 2
  have ha2_eq : a ^ 2 = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
      Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ := by
    dsimp only [a, E₁, E₂, E₃, E₄]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hmatch_abstract :
      ∀ (D E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' q₂' q₁' q₀' : ℚ),
        (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
          Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀') ^ 2 -
        Polynomial.C D ^ 2 * curvePoly45 ℚ =
        (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
          Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
          Polynomial.C E₄') *
        (Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀') →
        let z₁' : ℚ := c₃' ^ 2
        let z₂' : ℚ := 5 * D ^ 2 - 2 * c₃' * c₂' - E₁' * c₃' ^ 2
        let z₃' : ℚ := c₂' ^ 2 + 2 * c₃' * c₁' - E₁' * z₂' - E₂' * c₃' ^ 2
        Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀' =
          Polynomial.C z₁' * Polynomial.X ^ 2 - Polynomial.C z₂' * Polynomial.X +
            Polynomial.C z₃' := by
    intro D E₁' E₂' E₃' E₄' c₃' c₂' c₁' c₀' q₂' q₁' q₀' heq z₁' z₂' z₃'
    have hlhs :
        (Polynomial.C c₃' * Polynomial.X ^ 3 + Polynomial.C c₂' * Polynomial.X ^ 2 +
          Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀') ^ 2 -
        Polynomial.C D ^ 2 * curvePoly45 ℚ =
        Polynomial.C (c₃' ^ 2) * Polynomial.X ^ 6 +
        Polynomial.C (2 * c₃' * c₂' - 5 * D ^ 2) * Polynomial.X ^ 5 +
        Polynomial.C (c₂' ^ 2 + 2 * c₃' * c₁') * Polynomial.X ^ 4 +
        Polynomial.C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (c₁' ^ 2 + 2 * c₂' * c₀') * Polynomial.X ^ 2 +
        Polynomial.C (2 * c₁' * c₀' - 20 * D ^ 2) * Polynomial.X +
        Polynomial.C (c₀' ^ 2 - 25 * D ^ 2) := by
      conv_lhs =>
        simp only [curvePoly45, polyF45,
          Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
          Polynomial.C_pow, map_ofNat]
      conv_rhs =>
        simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
          Polynomial.C_pow, map_ofNat]
      ring
    have hrhs :
        (Polynomial.X ^ 4 - Polynomial.C E₁' * Polynomial.X ^ 3 +
          Polynomial.C E₂' * Polynomial.X ^ 2 - Polynomial.C E₃' * Polynomial.X +
          Polynomial.C E₄') *
        (Polynomial.C q₂' * Polynomial.X ^ 2 + Polynomial.C q₁' * Polynomial.X + Polynomial.C q₀') =
        Polynomial.C q₂' * Polynomial.X ^ 6 +
        Polynomial.C (q₁' - E₁' * q₂') * Polynomial.X ^ 5 +
        Polynomial.C (q₀' - E₁' * q₁' + E₂' * q₂') * Polynomial.X ^ 4 +
        Polynomial.C (-E₁' * q₀' + E₂' * q₁' - E₃' * q₂') * Polynomial.X ^ 3 +
        Polynomial.C (E₂' * q₀' - E₃' * q₁' + E₄' * q₂') * Polynomial.X ^ 2 +
        Polynomial.C (-E₃' * q₀' + E₄' * q₁') * Polynomial.X +
        Polynomial.C (E₄' * q₀') := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]
      ring
    have hpoly_match :
        (Polynomial.C (c₃' ^ 2) * Polynomial.X ^ 6 +
         Polynomial.C (2 * c₃' * c₂' - 5 * D ^ 2) * Polynomial.X ^ 5 +
         Polynomial.C (c₂' ^ 2 + 2 * c₃' * c₁') * Polynomial.X ^ 4 +
         Polynomial.C (2 * c₃' * c₀' + 2 * c₂' * c₁' + 25 * D ^ 2) * Polynomial.X ^ 3 +
         Polynomial.C (c₁' ^ 2 + 2 * c₂' * c₀') * Polynomial.X ^ 2 +
         Polynomial.C (2 * c₁' * c₀' - 20 * D ^ 2) * Polynomial.X +
         Polynomial.C (c₀' ^ 2 - 25 * D ^ 2)) =
        (Polynomial.C q₂' * Polynomial.X ^ 6 +
         Polynomial.C (q₁' - E₁' * q₂') * Polynomial.X ^ 5 +
         Polynomial.C (q₀' - E₁' * q₁' + E₂' * q₂') * Polynomial.X ^ 4 +
         Polynomial.C (-E₁' * q₀' + E₂' * q₁' - E₃' * q₂') * Polynomial.X ^ 3 +
         Polynomial.C (E₂' * q₀' - E₃' * q₁' + E₄' * q₂') * Polynomial.X ^ 2 +
         Polynomial.C (-E₃' * q₀' + E₄' * q₁') * Polynomial.X +
         Polynomial.C (E₄' * q₀')) := by
      rw [← hlhs, ← hrhs]
      exact heq
    have hc6 : c₃' ^ 2 = q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 6) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    have hc5 : 2 * c₃' * c₂' - 5 * D ^ 2 = q₁' - E₁' * q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 5) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    have hc4 : c₂' ^ 2 + 2 * c₃' * c₁' = q₀' - E₁' * q₁' + E₂' * q₂' := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 4) hpoly_match
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      norm_num at h
      exact h
    have hq2_eq : q₂' = z₁' := hc6.symm
    have hq1_eq : q₁' = -z₂' := by
      dsimp only [z₂']
      linear_combination hc5.symm + E₁' * hc6.symm
    have hq0_eq : q₀' = z₃' := by
      dsimp only [z₃']
      linear_combination hc4.symm + E₁' * hq1_eq - E₂' * hc6.symm
    rw [hq2_eq, hq1_eq, hq0_eq, Polynomial.C_neg]
    ring
  have hmatch_z : Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
      Polynomial.C q₀ =
      Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃ := by
    apply hmatch_abstract D_h E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ q₂ q₁ q₀
    dsimp only [H_num] at hfac_struct
    rw [← ha2_eq, ← hQ_eq]
    exact hfac_struct
  have hfac_H : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
      a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) := by
    rw [hfac_struct, hQ_eq, hmatch_z]
  exact ⟨hdiv_Hb, hfac_H⟩

end SingmastersConjecture
