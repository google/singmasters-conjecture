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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg2.CurveEqs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg2.HnumDiv
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg2.Top3ModQuartic
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg2.RestZ4ModQuartic

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_dup_deg2_algebra (hirred : Irreducible (polyF45 ℚ))
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b) (hdeg : a.natDegree = 2) :
    let s₁ : ℚ := -a.coeff 1
    let s₂ : ℚ := a.coeff 0
    let b₁ : ℚ := b.coeff 1
    let b₀ : ℚ := b.coeff 0
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    ∃ c₃ c₂ c₁ c₀ : ℚ,
      let D_h : ℚ := 2 * N_b
      let H_num : Polynomial ℚ :=
        Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
      let E₁ : ℚ := 2 * s₁
      let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
      let E₃ : ℚ := 2 * s₁ * s₂
      let E₄ : ℚ := s₂ ^ 2
      let z₁ : ℚ := c₃ ^ 2
      let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
      let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
      let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
      let rest : ℚ :=
        -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
          4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
      let z₄ : ℚ := W ^ 2 / (5 * D_h ^ 2) + rest
      let z : Fin 4 → ℚ := ![z₁, z₂, z₃, z₄]
      D_h ≠ 0 ∧
      a ^ 2 = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
        Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ ∧
      (a ∣ H_num - Polynomial.C D_h * b) ∧
      H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
        a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
          Polynomial.C z₃) ∧
      (∀ i : Fin 4, 4 * z i = 125 * rkummerDeltaR45 (rkummerRat45 a b) i) :=
by
  intro s₁ s₂ b₁ b₀ N_b
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  rcases j45_deg2_curve_eqs_and_nb_ne_zero hirred a b hred hdeg with
    ⟨ha_eq, hb_eq, ha2_eq, hR1, hR0, hDh_ne, hb1sq, hK⟩
  set c₃ : ℚ :=
    15 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ - 25 * b₀ + b₁ ^ 3 - 5 * b₁ * s₁ ^ 3 +
      20 * b₁ * s₁ * s₂ + 25 * b₁ * s₁
  set c₂ : ℚ :=
    -b₀ * b₁ ^ 2 - 10 * b₀ * s₁ ^ 3 - 10 * b₀ * s₁ * s₂ - 2 * b₁ ^ 3 * s₁ +
      10 * b₁ * s₁ ^ 4 - 25 * b₁ * s₁ ^ 2 * s₂ - 50 * b₁ * s₁ ^ 2 -
      10 * b₁ * s₂ ^ 2 - 25 * b₁ * s₂
  set c₁ : ℚ :=
    2 * b₀ ^ 2 * b₁ + 3 * b₀ * b₁ ^ 2 * s₁ - 5 * b₀ * s₁ ^ 4 + 35 * b₀ * s₁ ^ 2 * s₂ +
      25 * b₀ * s₁ ^ 2 - 10 * b₀ * s₂ ^ 2 - 25 * b₀ * s₂ + b₁ ^ 3 * s₁ ^ 2 +
      3 * b₁ ^ 3 * s₂ - 5 * b₁ * s₁ ^ 5 + 25 * b₁ * s₁ ^ 3 + 30 * b₁ * s₁ * s₂ ^ 2 +
      50 * b₁ * s₁ * s₂
  set c₀ : ℚ :=
    2 * b₀ ^ 3 + 2 * b₀ ^ 2 * b₁ * s₁ + b₀ * b₁ ^ 2 * s₂ + 5 * b₀ * s₁ ^ 3 * s₂ -
      20 * b₀ * s₁ * s₂ ^ 2 - 25 * b₀ * s₁ * s₂ - b₁ ^ 3 * s₁ * s₂ +
      5 * b₁ * s₁ ^ 4 * s₂ - 5 * b₁ * s₁ ^ 2 * s₂ ^ 2 - 25 * b₁ * s₁ ^ 2 * s₂ -
      10 * b₁ * s₂ ^ 3 - 25 * b₁ * s₂ ^ 2
  refine ⟨c₃, c₂, c₁, c₀, ?_⟩
  intro D_h H_num E₁ E₂ E₃ E₄ z₁ z₂ z₃ W rest z₄ z
  rcases j45_deg2_hnum_structural_div s₁ s₂ b₁ b₀ hR1 hR0 with ⟨hdiv_raw, hfac_raw⟩
  have hdiv_Hb : a ∣ H_num - Polynomial.C D_h * b := by
    rw [ha_eq, hb_eq]
    exact hdiv_raw
  have hfac_H : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
      a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) := by
    rw [ha_eq]
    exact hfac_raw
  rcases j45_deg2_top3_and_w_mod_quartic s₁ s₂ b₁ b₀ x₄ hR1 hR0 hb1sq hK with
    ⟨hDh_red, hz1_eq, hz2_eq, hz3_eq, hW_eq⟩
  have hrest_eq := j45_deg2_rest_z4_mod_quartic s₁ s₂ b₁ b₀ x₄ hR1 hR0 hb1sq hK
  set Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
  set W_quot : ℚ :=
    -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
      2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
  have hDh_red' : D_h = 5 * Dh_small := hDh_red
  have hW_eq' : 2 * W = 125 * Dh_small * W_quot := hW_eq
  have hrest_eq' : 4 * rest = 125 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - W_quot ^ 2) := hrest_eq
  have hDh_small_ne : Dh_small ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDh_red'
    exact hDh_ne hDh_red'
  have hz4_eq : 4 * z₄ = 125 * rkummerDelta4R45 ![1, s₁, s₂, x₄] := by
    have halg0 : ∀ (w r d : ℚ), d ≠ 0 →
        (4 * (w ^ 2 / d + r)) * d = (2 * w) ^ 2 + 4 * r * d := by
      intro w r d hd
      have hdiv : w ^ 2 / d * d = w ^ 2 := div_mul_cancel₀ _ hd
      linear_combination 4 * hdiv
    have halg5 : ∀ (x : ℚ), 5 * (5 * x) ^ 2 = 125 * x ^ 2 := by intros; ring
    have halg : ∀ (a b c : ℚ),
        (125 * a * b) ^ 2 + 125 * (c - b ^ 2) * (125 * a ^ 2) = 125 * c * (125 * a ^ 2) := by
      intros; ring
    dsimp only [z₄]
    have hden_ne : 5 * D_h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hDh_ne)
    have h5D : 5 * D_h ^ 2 = 125 * Dh_small ^ 2 := by rw [hDh_red']; exact halg5 Dh_small
    apply mul_right_cancel₀ hden_ne
    rw [halg0 W rest (5 * D_h ^ 2) hden_ne, h5D, hW_eq', hrest_eq']
    exact halg Dh_small W_quot (rkummerDelta4R45 ![1, s₁, s₂, x₄])
  have hrat_eq : rkummerRat45 a b = ![1, s₁, s₂, x₄] := by
    simp only [rkummerRat45, hdeg, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte]
    rfl
  refine ⟨hDh_ne, ha2_eq, hdiv_Hb, hfac_H, ?_⟩
  intro i
  rw [hrat_eq]
  fin_cases i
  · exact hz1_eq
  · exact hz2_eq
  · exact hz3_eq
  · exact hz4_eq

end SingmastersConjecture
