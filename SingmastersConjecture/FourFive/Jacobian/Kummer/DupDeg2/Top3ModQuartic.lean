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
theorem j45_deg2_top3_and_w_mod_quartic (s₁ s₂ b₁ b₀ x₄ : ℚ)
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
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
    let W_quot : ℚ :=
      -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
        2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
    D_h = 5 * Dh_small ∧
    4 * z₁ = 125 * rkummerDelta1R45 ![1, s₁, s₂, x₄] ∧
    4 * z₂ = 125 * rkummerDelta2R45 ![1, s₁, s₂, x₄] ∧
    4 * z₃ = 125 * rkummerDelta3R45 ![1, s₁, s₂, x₄] ∧
    2 * W = 125 * Dh_small * W_quot :=
by
  intro N_b D_h c₃ c₂ c₁ E₁ E₂ z₁ z₂ z₃ W Dh_small W_quot
  set A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  set A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  set B₂₀ : ℚ := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
  set B₁₁ : ℚ := A₁ - s₁ * B₂₀
  set B₀₂ : ℚ := A₀ + s₂ * B₂₀
  have hb20 : b₁ ^ 2 = B₂₀ := hb1sq
  have hb11 : 2 * b₁ * b₀ = B₁₁ := by
    dsimp only [B₁₁, A₁, B₂₀]
    linear_combination hR1 - s₁ * hb1sq
  have hb02 : b₀ ^ 2 = B₀₂ := by
    dsimp only [B₀₂, A₀, B₂₀]
    linear_combination hR0 + s₂ * hb1sq
  set u₃ : ℚ := 3 * s₁ * s₂ + x₄
  set v₃ : ℚ := 3 * s₁ ^ 2 - 2 * s₂ - 5
  set u₂ : ℚ := -3 * s₁ ^ 2 * s₂ - 2 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set v₂ : ℚ := -3 * s₁ ^ 3 - s₁ * s₂ + 5 * s₁ - x₄
  set u₁ : ℚ := 2 * s₁ ^ 3 * s₂ + s₁ ^ 2 * x₄ + 5 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 5 * s₂ * x₄ + 10
  set v₁ : ℚ := 2 * s₁ ^ 4 + 4 * s₁ ^ 2 * s₂ - 10 * s₁ ^ 2 + 3 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set c₃s : ℚ := u₃ * b₁ + v₃ * b₀
  set c₂s : ℚ := u₂ * b₁ + v₂ * b₀
  set c₁s : ℚ := u₁ * b₁ + v₁ * b₀
  have hc3 : c₃ = 5 * c₃s := by
    dsimp only [c₃, c₃s, u₃, v₃]
    linear_combination b₁ * hb1sq
  have hc2 : c₂ = 5 * c₂s := by
    dsimp only [c₂, c₂s, u₂, v₂]
    linear_combination -(b₀ + 2 * b₁ * s₁) * hb1sq
  have hc1 : c₁ = 5 * c₁s := by
    dsimp only [c₁, c₁s, u₁, v₁]
    linear_combination 2 * b₁ * hR0 + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 5 * b₁ * s₂) * hb1sq
  have hDh : D_h = 5 * Dh_small := by
    dsimp only [D_h, N_b, Dh_small]
    linear_combination s₁ * hR1 + 2 * hR0 + (4 * s₂ - s₁ ^ 2) * hb1sq
  have hmul_b : ∀ u_a v_a u_b v_b : ℚ,
      2 * (u_a * b₁ + v_a * b₀) * (u_b * b₁ + v_b * b₀) =
      2 * u_a * u_b * B₂₀ + (u_a * v_b + v_a * u_b) * B₁₁ + 2 * v_a * v_b * B₀₂ := by
    intro u_a v_a u_b v_b
    linear_combination 2 * u_a * u_b * hb20 + (u_a * v_b + v_a * u_b) * hb11 + 2 * v_a * v_b * hb02
  set p₃₃ : ℚ := 2 * u₃ * u₃ * B₂₀ + (u₃ * v₃ + v₃ * u₃) * B₁₁ + 2 * v₃ * v₃ * B₀₂
  set p₃₂ : ℚ := 2 * u₃ * u₂ * B₂₀ + (u₃ * v₂ + v₃ * u₂) * B₁₁ + 2 * v₃ * v₂ * B₀₂
  set p₂₂ : ℚ := 2 * u₂ * u₂ * B₂₀ + (u₂ * v₂ + v₂ * u₂) * B₁₁ + 2 * v₂ * v₂ * B₀₂
  set p₃₁ : ℚ := 2 * u₃ * u₁ * B₂₀ + (u₃ * v₁ + v₃ * u₁) * B₁₁ + 2 * v₃ * v₁ * B₀₂
  have hp33 : 2 * c₃s ^ 2 = p₃₃ := by
    dsimp only [c₃s, p₃₃]
    linear_combination hmul_b u₃ v₃ u₃ v₃
  have hp32 : 2 * c₃s * c₂s = p₃₂ := by
    dsimp only [c₃s, c₂s, p₃₂]
    linear_combination hmul_b u₃ v₃ u₂ v₂
  have hp22 : 2 * c₂s ^ 2 = p₂₂ := by
    dsimp only [c₂s, p₂₂]
    linear_combination hmul_b u₂ v₂ u₂ v₂
  have hp31 : 2 * c₃s * c₁s = p₃₁ := by
    dsimp only [c₃s, c₁s, p₃₁]
    linear_combination hmul_b u₃ v₃ u₁ v₁
  have hz1_red : 4 * z₁ = 25 * (2 * p₃₃) := by
    dsimp only [z₁]
    rw [hc3]
    linear_combination 50 * hp33
  have hz2_red : 4 * z₂ = 25 * (2 * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃)) := by
    dsimp only [z₂]
    rw [hDh, hc3, hc2]
    linear_combination -100 * hp32 - 50 * E₁ * hp33
  have hz3_red : 4 * z₃ = 25 * (2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_small ^ 2 - 2 * p₃₂ -
      E₁ * p₃₃) - E₂ * p₃₃)) := by
    dsimp only [z₃]
    rw [hc3, hc2, hc1]
    linear_combination 50 * hp22 + 100 * hp31 - E₁ * hz2_red - 50 * E₂ * hp33
  have hW_red : 2 * W = 25 * (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) := by
    dsimp only [W]
    rw [hc3, hc2, hc1]
    linear_combination 25 * E₁ * hp32 + 25 * E₂ * hp33 - 25 * hp31 + 25 * hp22
  have hk1 : 2 * p₃₃ - 5 * rkummerDelta1R45 ![1, s₁, s₂, x₄] =
      (-40 * s₁) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hW_red hz3_red hz2_red hz1_red hp31 hp22 hp32 hp33 hmul_b hDh hc1 hc2 hc3
      hb02 hb11 hb20 c₁s c₂s c₃s W z₃ z₂ z₁ c₁ c₂ c₃ D_h N_b hK hb1sq hR0 hR1 b₀ b₁
      p₃₁ p₂₂ p₃₂ u₁ v₁ u₂ v₂ E₁ E₂ Dh_small W_quot
    simp only [rkummerDelta1R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    dsimp only [A₁, A₀, B₂₀, B₁₁, B₀₂, u₃, v₃, p₃₃]
    grind
  have hk2 : 2 * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - 5 * rkummerDelta2R45 ![1, s₁, s₂, x₄] =
      (-80 * s₂ - 100) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk1 hW_red hz3_red hz2_red hz1_red hp31 hp22 hp32 hp33 hmul_b hDh hc1 hc2 hc3
      hb02 hb11 hb20 c₁s c₂s c₃s W z₃ z₂ z₁ c₁ c₂ c₃ D_h N_b hK hb1sq hR0 hR1 b₀ b₁
      p₃₁ p₂₂ u₁ v₁ E₂ W_quot
    simp only [rkummerDelta2R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    dsimp only [A₁, A₀, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, p₃₃, p₃₂, E₁, Dh_small]
    grind
  have hk3 : 2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_small ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - E₂ * p₃₃) -
      5 * rkummerDelta3R45 ![1, s₁, s₂, x₄] =
      (-60 * s₁ ^ 3 + 40 * s₁ * s₂ + 100 * s₁ - 40 * x₄) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk2 hk1 hW_red hz3_red hz2_red hz1_red hp31 hp22 hp32 hp33 hmul_b hDh hc1 hc2 hc3
      hb02 hb11 hb20 c₁s c₂s c₃s W z₃ z₂ z₁ c₁ c₂ c₃ D_h N_b hK hb1sq hR0 hR1 b₀ b₁ W_quot
    simp only [rkummerDelta3R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    dsimp only [A₁, A₀, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, p₃₃, p₃₂, p₂₂, p₃₁, E₁, E₂, Dh_small]
    grind
  have hkW : (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) - 5 * Dh_small * W_quot =
      5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk3 hk2 hk1 hW_red hz3_red hz2_red hz1_red hp31 hp22 hp32 hp33 hmul_b hDh hc1 hc2 hc3
      hb02 hb11 hb20 c₁s c₂s c₃s W z₃ z₂ z₁ c₁ c₂ c₃ D_h N_b hK hb1sq hR0 hR1 b₀ b₁
    simp only [rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [A₁, A₀, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, p₃₃, p₃₂, p₂₂, p₃₁, E₁, E₂,
      Dh_small, W_quot]
    grind
  refine ⟨hDh, ?_, ?_, ?_, ?_⟩
  · linear_combination hz1_red + 25 * hk1 + 25 * (-40 * s₁) * hK
  · linear_combination hz2_red + 25 * hk2 + 25 * (-80 * s₂ - 100) * hK
  · linear_combination hz3_red + 25 * hk3 + 25 * (-60 * s₁ ^ 3 + 40 * s₁ * s₂ +
      100 * s₁ - 40 * x₄) * hK
  · linear_combination hW_red + 25 * hkW + 25 * (5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5)) * hK

end SingmastersConjecture
