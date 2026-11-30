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
theorem j45_deg2_rest_z4_mod_quartic (s₁ s₂ b₁ b₀ x₄ : ℚ)
    (hR1 : 2 * b₁ * b₀ =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * b₁ ^ 2)
    (hR0 : b₀ ^ 2 =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2)
    (hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)))
    (hK : rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0) :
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
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let W_quot : ℚ :=
      -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
        2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
    4 * rest = 125 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - W_quot ^ 2) :=
by
  intro N_b D_h c₃ c₂ c₁ E₁ E₂ rest W_quot
  set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  set B₂₀ : ℚ := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
  set B₁₁ : ℚ := A₁ - s₁ * B₂₀
  set B₀₂ : ℚ := A₀ + s₂ * B₂₀
  have hb₁₂ : b₁ ^ 2 = B₂₀ := hb1sq
  have hb₁₀ : 2 * b₁ * b₀ = B₁₁ := by
    dsimp only [B₁₁, A₁]
    linear_combination hR1 - s₁ * hb₁₂
  have hb₀₂ : b₀ ^ 2 = B₀₂ := by
    dsimp only [B₀₂, A₀]
    linear_combination hR0 + s₂ * hb₁₂
  set u₃ : ℚ := 3 * s₁ * s₂ + x₄
  set v₃ : ℚ := 3 * s₁ ^ 2 - 2 * s₂ - 5
  set u₂ : ℚ := -3 * s₁ ^ 2 * s₂ - 2 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set v₂ : ℚ := -3 * s₁ ^ 3 - s₁ * s₂ + 5 * s₁ - x₄
  set u₁ : ℚ := 2 * s₁ ^ 3 * s₂ + s₁ ^ 2 * x₄ + 5 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 5 * s₂ * x₄ + 10
  set v₁ : ℚ := 2 * s₁ ^ 4 + 4 * s₁ ^ 2 * s₂ - 10 * s₁ ^ 2 + 3 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set c₃_s : ℚ := u₃ * b₁ + v₃ * b₀
  set c₂_s : ℚ := u₂ * b₁ + v₂ * b₀
  set c₁_s : ℚ := u₁ * b₁ + v₁ * b₀
  set Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
  have hc3_s : c₃ = 5 * c₃_s := by
    have h : c₃ - 5 * c₃_s = b₁ * (b₁ ^ 2 - B₂₀) := by
      dsimp only [c₃, c₃_s, u₃, v₃, B₂₀]; ring
    linear_combination h + b₁ * hb₁₂
  have hc2_s : c₂ = 5 * c₂_s := by
    have h : c₂ - 5 * c₂_s = -(b₀ + 2 * b₁ * s₁) * (b₁ ^ 2 - B₂₀) := by
      dsimp only [c₂, c₂_s, u₂, v₂, B₂₀]; ring
    linear_combination h - (b₀ + 2 * b₁ * s₁) * hb₁₂
  have hc1_s : c₁ = 5 * c₁_s := by
    have h : c₁ - 5 * c₁_s =
        2 * b₁ * (b₀ ^ 2 - B₀₂) + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 3 * b₁ * s₂) * (b₁ ^ 2 - B₂₀) := by
      dsimp only [c₁, c₁_s, u₁, v₁, B₂₀, B₀₂, A₀]; ring
    linear_combination h + 2 * b₁ * hb₀₂ + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 3 * b₁ * s₂) * hb₁₂
  have hDh_s : D_h = 5 * Dh_small := by
    have h : D_h - 5 * Dh_small =
        2 * s₂ * (b₁ ^ 2 - B₂₀) + s₁ * (2 * b₁ * b₀ - B₁₁) + 2 * (b₀ ^ 2 - B₀₂) := by
      dsimp only [D_h, N_b, Dh_small, B₂₀, B₁₁, B₀₂, A₁, A₀]; ring
    linear_combination h + 2 * s₂ * hb₁₂ + s₁ * hb₁₀ + 2 * hb₀₂
  set rest_s : ℚ :=
    -E₁ * E₂ * c₃_s ^ 2 - E₁ * c₂_s ^ 2 - 5 * E₁ * c₃_s ^ 2 + 5 * E₂ * Dh_small ^ 2 -
      4 * E₂ * c₂_s * c₃_s + 25 * Dh_small ^ 2 + 2 * c₁_s * c₂_s - 10 * c₂_s * c₃_s
  have hrest_scale : rest = 25 * rest_s := by
    dsimp only [rest, rest_s]
    rw [hc3_s, hc2_s, hc1_s, hDh_s]
    ring
  have hmul_b : ∀ a₁ a₀ a₁' a₀' : ℚ,
      2 * (a₁ * b₁ + a₀ * b₀) * (a₁' * b₁ + a₀' * b₀) =
        2 * a₁ * a₁' * B₂₀ + (a₁ * a₀' + a₀ * a₁') * B₁₁ + 2 * a₀ * a₀' * B₀₂ := by
    intro a₁ a₀ a₁' a₀'
    linear_combination (2 * a₁ * a₁') * hb₁₂ + (a₁ * a₀' + a₀ * a₁') * hb₁₀ + (2 * a₀ * a₀') * hb₀₂
  set p₃₃ : ℚ := 2 * u₃ * u₃ * B₂₀ + (u₃ * v₃ + v₃ * u₃) * B₁₁ + 2 * v₃ * v₃ * B₀₂
  set p₃₂ : ℚ := 2 * u₃ * u₂ * B₂₀ + (u₃ * v₂ + v₃ * u₂) * B₁₁ + 2 * v₃ * v₂ * B₀₂
  set p₂₂ : ℚ := 2 * u₂ * u₂ * B₂₀ + (u₂ * v₂ + v₂ * u₂) * B₁₁ + 2 * v₂ * v₂ * B₀₂
  set p₂₁ : ℚ := 2 * u₂ * u₁ * B₂₀ + (u₂ * v₁ + v₂ * u₁) * B₁₁ + 2 * v₂ * v₁ * B₀₂
  have hp33 : 2 * c₃_s ^ 2 = p₃₃ := by
    have h := hmul_b u₃ v₃ u₃ v₃
    dsimp only [c₃_s, p₃₃] at h ⊢
    linear_combination h
  have hp32 : 2 * c₃_s * c₂_s = p₃₂ := by
    have h := hmul_b u₃ v₃ u₂ v₂
    dsimp only [c₃_s, c₂_s, p₃₂] at h ⊢
    linear_combination h
  have hp22 : 2 * c₂_s ^ 2 = p₂₂ := by
    have h := hmul_b u₂ v₂ u₂ v₂
    dsimp only [c₂_s, p₂₂] at h ⊢
    linear_combination h
  have hp21 : 2 * c₂_s * c₁_s = p₂₁ := by
    have h := hmul_b u₂ v₂ u₁ v₁
    dsimp only [c₂_s, c₁_s, p₂₁] at h ⊢
    linear_combination h
  set R_elim : ℚ :=
    -E₁ * E₂ * p₃₃ - E₁ * p₂₂ - 5 * E₁ * p₃₃ + 10 * E₂ * Dh_small ^ 2 -
      4 * E₂ * p₃₂ + 50 * Dh_small ^ 2 + 2 * p₂₁ - 10 * p₃₂
  have hrest_elim : 2 * rest_s = R_elim := by
    dsimp only [rest_s, R_elim]
    linear_combination -E₁ * E₂ * hp33 - E₁ * hp22 - 5 * E₁ * hp33 - 4 * E₂ * hp32 +
      2 * hp21 - 10 * hp32
  have hquot :
      2 * R_elim - 5 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - W_quot ^ 2) =
        20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ + 2) *
          rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hR1 hR0 hb1sq hK N_b D_h c₃ c₂ c₁ rest hb₁₂ hb₁₀ hb₀₂ c₃_s c₂_s c₁_s
      hc3_s hc2_s hc1_s hDh_s rest_s hrest_scale hmul_b hp33 hp32 hp22 hp21 hrest_elim b₁ b₀
    simp only [rkummerDelta4R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    dsimp only [R_elim, A₁, A₀, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, p₃₃, p₃₂, p₂₂, p₂₁, E₁, E₂,
      Dh_small, W_quot]
    grind
  have h_final : 2 * R_elim = 5 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - W_quot ^ 2) := by
    linear_combination hquot +
      20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ + 2) * hK
  linear_combination 4 * hrest_scale + 50 * hrest_elim + 25 * h_final

end SingmastersConjecture
