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

private lemma dvd_polyF45_absurd (hirred : Irreducible (polyF45 ℚ)) (d : Polynomial ℚ)
    (hd : d ∣ polyF45 ℚ) (hlo : 0 < d.natDegree) (hhi : d.natDegree < 5) : False := by
  have hf_deg : (polyF45 ℚ).natDegree = 5 := by rw [polyF45]; compute_degree!
  rcases hd with ⟨g, hg⟩
  have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hlo
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; rw [hg, Polynomial.natDegree_zero] at hf_deg; omega
  rcases hirred.isUnit_or_isUnit hg with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have hdm := congrArg Polynomial.natDegree hg
    rw [hf_deg, Polynomial.natDegree_mul hd0 hg0, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdm
    omega

set_option maxHeartbeats 1000000 in
-- Five high-degree polynomial identities modulo the Kummer quartic via `grind`.
private lemma dup_deg2_kummer_eval (s₁ s₂ b₁ b₀ x₄ : ℚ)
    (hR1 : 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 -
      s₁ * b₁ ^ 2 - 2 * b₁ * b₀ = 0)
    (hR0 : -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 - b₀ ^ 2 = 0)
    (hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)))
    (hK : rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0) :
    let N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    let D_h : ℚ := 2 * N_b
    let qr₁ : ℚ := 15 * s₁ ^ 2 - 10 * s₂ - 25
    let qr₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁
    let c₃ : ℚ := b₀ * qr₁ - b₁ * qr₀
    let nh₀ : ℚ := b₀ * qr₀ + b₁ * (s₁ * qr₀ + s₂ * qr₁)
    let c₂ : ℚ := nh₀ - s₁ * c₃
    let c₁ : ℚ := D_h * b₁ + s₂ * c₃ - s₁ * nh₀
    let E₁ : ℚ := 2 * s₁
    let E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    let z₁ : ℚ := c₃ ^ 2
    let z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    let rest : ℚ := -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
      4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    let Dh_s : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
    let Wq : ℚ := -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
      2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
    D_h = 5 * Dh_s ∧
    4 * z₁ = 125 * rkummerDelta1R45 ![1, s₁, s₂, x₄] ∧
    4 * z₂ = 125 * rkummerDelta2R45 ![1, s₁, s₂, x₄] ∧
    4 * z₃ = 125 * rkummerDelta3R45 ![1, s₁, s₂, x₄] ∧
    2 * W = 125 * Dh_s * Wq ∧
    4 * rest = 125 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - Wq ^ 2) := by
  intro N_b D_h qr₁ qr₀ c₃ nh₀ c₂ c₁ E₁ E₂ z₁ z₂ z₃ W rest Dh_s Wq
  set B₂₀ : ℚ := 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5))
  set B₁₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 - s₁ * B₂₀
  set B₀₂ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * B₂₀
  have hb11 : 2 * b₁ * b₀ = B₁₁ := by dsimp only [B₁₁, B₂₀]; linear_combination -hR1 - s₁ * hb1sq
  have hb02 : b₀ ^ 2 = B₀₂ := by dsimp only [B₀₂, B₂₀]; linear_combination -hR0 + s₂ * hb1sq
  set u₃ : ℚ := 3 * s₁ * s₂ + x₄
  set v₃ : ℚ := 3 * s₁ ^ 2 - 2 * s₂ - 5
  set u₂ : ℚ := -3 * s₁ ^ 2 * s₂ - 2 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set v₂ : ℚ := -3 * s₁ ^ 3 - s₁ * s₂ + 5 * s₁ - x₄
  set u₁ : ℚ := 2 * s₁ ^ 3 * s₂ + s₁ ^ 2 * x₄ + 5 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 5 * s₂ * x₄ + 10
  set v₁ : ℚ := 2 * s₁ ^ 4 + 4 * s₁ ^ 2 * s₂ - 10 * s₁ ^ 2 + 3 * s₁ * x₄ - 2 * s₂ ^ 2 - 5 * s₂
  set c₃s := u₃ * b₁ + v₃ * b₀; set c₂s := u₂ * b₁ + v₂ * b₀; set c₁s := u₁ * b₁ + v₁ * b₀
  have hc3 : c₃ = 5 * c₃s := by
    dsimp only [c₃, qr₁, qr₀, c₃s, u₃, v₃]; linear_combination b₁ * hb1sq
  have hc2 : c₂ = 5 * c₂s := by
    dsimp only [c₂, nh₀, c₃, qr₁, qr₀, c₂s, u₂, v₂]; linear_combination -(b₀ + 2 * b₁ * s₁) * hb1sq
  have hc1 : c₁ = 5 * c₁s := by
    dsimp only [c₁, D_h, N_b, nh₀, c₃, qr₁, qr₀, c₁s, u₁, v₁]
    linear_combination -2 * b₁ * hR0 + (3 * b₀ * s₁ + b₁ * s₁ ^ 2 + 5 * b₁ * s₂) * hb1sq
  have hDh : D_h = 5 * Dh_s := by
    dsimp only [D_h, N_b, Dh_s]; linear_combination -s₁ * hR1 - 2 * hR0 + (4 * s₂ - s₁ ^ 2) * hb1sq
  have hmul : ∀ ua va ub vb : ℚ, 2 * (ua * b₁ + va * b₀) * (ub * b₁ + vb * b₀) =
      2 * ua * ub * B₂₀ + (ua * vb + va * ub) * B₁₁ + 2 * va * vb * B₀₂ := fun ua va ub vb => by
    linear_combination 2 * ua * ub * hb1sq + (ua * vb + va * ub) * hb11 + 2 * va * vb * hb02
  set p₃₃ : ℚ := 2 * u₃ * u₃ * B₂₀ + (u₃ * v₃ + v₃ * u₃) * B₁₁ + 2 * v₃ * v₃ * B₀₂
  set p₃₂ : ℚ := 2 * u₃ * u₂ * B₂₀ + (u₃ * v₂ + v₃ * u₂) * B₁₁ + 2 * v₃ * v₂ * B₀₂
  set p₂₂ : ℚ := 2 * u₂ * u₂ * B₂₀ + (u₂ * v₂ + v₂ * u₂) * B₁₁ + 2 * v₂ * v₂ * B₀₂
  set p₃₁ : ℚ := 2 * u₃ * u₁ * B₂₀ + (u₃ * v₁ + v₃ * u₁) * B₁₁ + 2 * v₃ * v₁ * B₀₂
  set p₂₁ : ℚ := 2 * u₂ * u₁ * B₂₀ + (u₂ * v₁ + v₂ * u₁) * B₁₁ + 2 * v₂ * v₁ * B₀₂
  have hp33 : 2 * c₃s ^ 2 = p₃₃ := by dsimp only [c₃s, p₃₃]; linear_combination hmul u₃ v₃ u₃ v₃
  have hp32 : 2 * c₃s * c₂s = p₃₂ := by
    dsimp only [c₃s, c₂s, p₃₂]; linear_combination hmul u₃ v₃ u₂ v₂
  have hp22 : 2 * c₂s ^ 2 = p₂₂ := by dsimp only [c₂s, p₂₂]; linear_combination hmul u₂ v₂ u₂ v₂
  have hp31 : 2 * c₃s * c₁s = p₃₁ := by
    dsimp only [c₃s, c₁s, p₃₁]; linear_combination hmul u₃ v₃ u₁ v₁
  have hp21 : 2 * c₂s * c₁s = p₂₁ := by
    dsimp only [c₂s, c₁s, p₂₁]; linear_combination hmul u₂ v₂ u₁ v₁
  have hz1r : 4 * z₁ = 25 * (2 * p₃₃) := by dsimp only [z₁]; rw [hc3]; linear_combination 50 * hp33
  have hz2r : 4 * z₂ = 25 * (2 * (10 * Dh_s ^ 2 - 2 * p₃₂ - E₁ * p₃₃)) := by
    dsimp only [z₂]; rw [hDh, hc3, hc2]; linear_combination -100 * hp32 - 50 * E₁ * hp33
  have hz3r : 4 * z₃ = 25 * (2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_s ^ 2 - 2 * p₃₂ - E₁ * p₃₃) -
      E₂ * p₃₃)) := by
    dsimp only [z₃]; rw [hc3, hc2, hc1]
    linear_combination 50 * hp22 + 100 * hp31 - E₁ * hz2r - 50 * E₂ * hp33
  have hWr : 2 * W = 25 * (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) := by
    dsimp only [W]; rw [hc3, hc2, hc1]
    linear_combination 25 * E₁ * hp32 + 25 * E₂ * hp33 - 25 * hp31 + 25 * hp22
  set R : ℚ := -E₁ * E₂ * p₃₃ - E₁ * p₂₂ - 5 * E₁ * p₃₃ + 10 * E₂ * Dh_s ^ 2 -
    4 * E₂ * p₃₂ + 50 * Dh_s ^ 2 + 2 * p₂₁ - 10 * p₃₂
  have hRr : 4 * rest = 25 * (2 * R) := by
    dsimp only [rest, R]; rw [hDh, hc3, hc2, hc1]
    linear_combination -50 * E₁ * E₂ * hp33 - 50 * E₁ * hp22 - 250 * E₁ * hp33 -
      200 * E₂ * hp32 + 100 * hp21 - 500 * hp32
  have hk1 : 2 * p₃₃ - 5 * rkummerDelta1R45 ![1, s₁, s₂, x₄] =
      (-40 * s₁) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hRr R hWr hz3r hz2r hz1r hp21 hp31 hp22 hp32 hp33 hmul hDh hc1 hc2 hc3 hb02 hb11
      c₁s c₂s c₃s rest W z₃ z₂ z₁ c₁ c₂ nh₀ c₃ qr₀ qr₁ D_h N_b hK hb1sq hR0 hR1 b₀ b₁
      p₂₁ p₃₁ p₂₂ p₃₂ u₁ v₁ u₂ v₂ E₁ E₂ Dh_s Wq
    simp only [rkummerDelta1R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp only [p₃₃, B₂₀, B₁₁, B₀₂, u₃, v₃]; grind
  have hk2 : 2 * (10 * Dh_s ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - 5 * rkummerDelta2R45 ![1, s₁, s₂, x₄] =
      (-80 * s₂ - 100) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk1 hRr R hWr hz3r hz2r hz1r hp21 hp31 hp22 hp32 hp33 hmul hDh hc1 hc2 hc3 hb02 hb11
      c₁s c₂s c₃s rest W z₃ z₂ z₁ c₁ c₂ nh₀ c₃ qr₀ qr₁ D_h N_b hK hb1sq hR0 hR1 b₀ b₁
      p₂₁ p₃₁ p₂₂ u₁ v₁ E₂ Wq
    simp only [rkummerDelta2R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp only [p₃₃, p₃₂, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, E₁, Dh_s]; grind
  have hk3 : 2 * (p₂₂ + 2 * p₃₁ - E₁ * (10 * Dh_s ^ 2 - 2 * p₃₂ - E₁ * p₃₃) - E₂ * p₃₃) -
      5 * rkummerDelta3R45 ![1, s₁, s₂, x₄] =
      (-60 * s₁ ^ 3 + 40 * s₁ * s₂ + 100 * s₁ - 40 * x₄) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk2 hk1 hRr R hWr hz3r hz2r hz1r hp21 hp31 hp22 hp32 hp33 hmul hDh hc1 hc2 hc3 hb02 hb11
      c₁s c₂s c₃s rest W z₃ z₂ z₁ c₁ c₂ nh₀ c₃ qr₀ qr₁ D_h N_b hK hb1sq hR0 hR1 b₀ b₁ p₂₁ Wq
    simp only [rkummerDelta3R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp only [p₃₃, p₃₂, p₂₂, p₃₁, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, E₁, E₂, Dh_s]; grind
  have hkW : (E₁ * p₃₂ + E₂ * p₃₃ - p₃₁ + p₂₂) - 5 * Dh_s * Wq =
      5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5) * rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hk3 hk2 hk1 hRr R hWr hz3r hz2r hz1r hp21 hp31 hp22 hp32 hp33 hmul hDh hc1 hc2 hc3 hb02
      hb11 c₁s c₂s c₃s rest W z₃ z₂ z₁ c₁ c₂ nh₀ c₃ qr₀ qr₁ D_h N_b hK hb1sq hR0 hR1 b₀ b₁ p₂₁
    simp only [rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [p₃₃, p₃₂, p₂₂, p₃₁, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, E₁, E₂, Dh_s, Wq]; grind
  have hkR : 2 * R - 5 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - Wq ^ 2) =
      20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ + 2) *
        rkummerQuarticR45 ![1, s₁, s₂, x₄] := by
    clear hkW hk3 hk2 hk1 hRr hWr hz3r hz2r hz1r hp21 hp31 hp22 hp32 hp33 hmul hDh hc1 hc2 hc3 hb02
      hb11 c₁s c₂s c₃s rest W z₃ z₂ z₁ c₁ c₂ nh₀ c₃ qr₀ qr₁ D_h N_b hK hb1sq hR0 hR1 b₀ b₁ p₃₁
    simp only [rkummerDelta4R45, rkummerQuarticR45, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    dsimp only [R, p₃₃, p₃₂, p₂₂, p₂₁, B₂₀, B₁₁, B₀₂, u₃, v₃, u₂, v₂, u₁, v₁, E₁, E₂, Dh_s, Wq]
    grind
  refine ⟨hDh, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hz1r + 25 * hk1 + 25 * (-40 * s₁) * hK
  · linear_combination hz2r + 25 * hk2 + 25 * (-80 * s₂ - 100) * hK
  · linear_combination hz3r + 25 * hk3 +
      25 * (-60 * s₁ ^ 3 + 40 * s₁ * s₂ + 100 * s₁ - 40 * x₄) * hK
  · linear_combination hWr + 25 * hkW + 25 * (5 * s₁ * (3 * s₁ ^ 2 - 2 * s₂ - 5)) * hK
  · linear_combination hRr + 25 * hkR +
      25 * (20 * (3 * s₁ ^ 4 + s₁ ^ 2 * s₂ - 5 * s₁ ^ 2 + 4 * s₁ * x₄ - 3 * s₂ ^ 2 - 5 * s₂ + 2)) *
        hK

set_option maxHeartbeats 1000000 in
-- Degree-2 Kummer duplication polynomial identities.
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
      (∀ i : Fin 4, 4 * z i = 125 * rkummerDeltaR45 (rkummerRat45 a b) i) := by
  intro s₁ s₂ b₁ b₀ N_b
  have ha_deg : a.degree = (2 : ℕ) := by rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
    have ha2 : a.coeff 2 = 1 := hdeg ▸ hred.1.coeff_natDegree
    ext n; rcases lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [s₁, s₂, ha2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have h0 := (Polynomial.degree_lt_iff_coeff_zero b 2).mp (ha_deg ▸ hred.2.2.1)
    ext n; rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [b₀, b₁]
    · rw [h0 n hn]; simp [Polynomial.coeff_X, Polynomial.coeff_C,
        show 1 ≠ n by omega, show n ≠ 0 by omega]
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set q_poly : Polynomial ℚ :=
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
    Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
    Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
  set R₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 -
    s₁ * b₁ ^ 2 - 2 * b₁ * b₀
  set R₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 + s₂ * b₁ ^ 2 - b₀ ^ 2
  have hF_rem : curvePoly45 ℚ - b ^ 2 - a * q_poly =
      Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
    rw [ha_eq, hb_eq]
    simp only [curvePoly45, polyF45, q_poly, R₁, R₀, Polynomial.C_add, Polynomial.C_sub,
      Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow, map_ofNat]; ring
  have hrem_zero : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt
      (hF_rem ▸ dvd_sub hred.2.2.2 (dvd_mul_right a q_poly)) ?_
    rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]; intro n hn
    simp [Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega]
  have hR1_0 : R₁ = 0 := by simpa using congrArg (·.coeff 1) hrem_zero
  have hR0_0 : R₀ = 0 := by simpa using congrArg (·.coeff 0) hrem_zero
  have hF_eq : curvePoly45 ℚ = b ^ 2 + a * q_poly := by
    have h0 := hF_rem.trans hrem_zero; linear_combination h0
  have hDh_ne : 2 * N_b ≠ 0 := by
    refine mul_ne_zero (by norm_num) fun hNb0 => ?_
    by_cases hb1 : b₁ = 0
    · have hb0 : b₀ = 0 :=
        sq_eq_zero_iff.mp (by dsimp only [N_b] at hNb0; rw [hb1] at hNb0; linarith)
      rcases (show a ∣ curvePoly45 ℚ by simpa [hb_eq, hb1, hb0] using hred.2.2.2) with ⟨g, hg⟩
      have hdvd : a ∣ polyF45 ℚ := ⟨Polynomial.C (1 / 5 : ℚ) * g, by
        have h5 := congrArg (Polynomial.C (1 / 5 : ℚ) * ·) hg
        have h1 : Polynomial.C (1 / 5 : ℚ) * (5 : Polynomial ℚ) = 1 := by
          rw [show (5 : Polynomial ℚ) = Polynomial.C 5 from (map_ofNat Polynomial.C 5).symm,
            ← Polynomial.C_mul]; norm_num
        simp only [curvePoly45, ← mul_assoc, h1, one_mul] at h5; linear_combination h5⟩
      exact dvd_polyF45_absurd hirred a hdvd (by omega) (by omega)
    · set r : ℚ := -b₀ / b₁
      have hbr : b.eval r = 0 := by rw [hb_eq]; simp [r]; field_simp [hb1]; ring
      have har : a.eval r = 0 := by
        rw [ha_eq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        have hnum : (-b₀ / b₁) ^ 2 - s₁ * (-b₀ / b₁) + s₂ = N_b / b₁ ^ 2 := by
          dsimp only [N_b]; field_simp [hb1]; ring
        rw [hnum, hNb0, zero_div]
      have hfr : (polyF45 ℚ).eval r = 0 := by
        have hev := congrArg (Polynomial.eval r) hF_eq
        simp [curvePoly45, hbr, har] at hev; linarith
      exact dvd_polyF45_absurd hirred (Polynomial.X - Polynomial.C r)
        (Polynomial.dvd_iff_isRoot.mpr hfr) (by simp) (by simp)
  have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by dsimp only [x₄]; ring
  have hK : rkummerQuarticR45 ![1, s₁, s₂, x₄] = 0 := by
    have h25 : 25 * rkummerQuarticR45 ![1, s₁, s₂, x₄] =
        R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
      dsimp only [rkummerQuarticR45, R₁, R₀, x₄]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hR1_0, hR0_0] at h25; linarith
  set qr₁ : ℚ := 15 * s₁ ^ 2 - 10 * s₂ - 25
  set qr₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 20 * s₁ * s₂ - 25 * s₁
  set nh₁ : ℚ := b₀ * qr₁ - b₁ * qr₀
  set nh₀ : ℚ := b₀ * qr₀ + b₁ * (s₁ * qr₀ + s₂ * qr₁)
  refine ⟨nh₁, nh₀ - s₁ * nh₁, 2 * N_b * b₁ + s₂ * nh₁ - s₁ * nh₀, 2 * N_b * b₀ + s₂ * nh₀, ?_⟩
  intro D_h H_num E₁ E₂ E₃ E₄ z₁ z₂ z₃ W rest z₄ z
  have ha2_eq : a ^ 2 = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
      Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ := by
    rw [ha_eq]; dsimp only [E₁, E₂, E₃, E₄]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]; ring
  set q_div : Polynomial ℚ := Polynomial.C 5 * Polynomial.X + Polynomial.C (10 * s₁)
  set q_rem : Polynomial ℚ := Polynomial.C qr₁ * Polynomial.X + Polynomial.C qr₀
  set L : Polynomial ℚ := -Polynomial.C b₁ * Polynomial.X + Polynomial.C (b₁ * s₁ + b₀)
  set w₀ : ℚ := -b₁ * qr₁
  set n_h : Polynomial ℚ := Polynomial.C nh₁ * Polynomial.X + Polynomial.C nh₀
  have hq_eq : q_poly = a * q_div + q_rem := by
    rw [ha_eq]; dsimp only [q_poly, q_div, q_rem, qr₁, qr₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow, map_ofNat]; ring
  have hLb : L * b = -Polynomial.C (b₁ ^ 2) * a + Polynomial.C N_b := by
    rw [ha_eq, hb_eq]; dsimp only [L, N_b]
    simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]; ring
  have hLq : L * q_rem = a * Polynomial.C w₀ + n_h := by
    rw [ha_eq]; dsimp only [L, q_rem, w₀, n_h, nh₁, nh₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg]; ring
  have hH_eq : H_num = Polynomial.C D_h * b + a * n_h := by
    rw [ha_eq, hb_eq]; dsimp only [H_num, D_h, n_h]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, map_ofNat]; ring
  have hdiv_Hb : a ∣ H_num - Polynomial.C D_h * b := ⟨n_h, by linear_combination hH_eq⟩
  have hfac_H : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
      a ^ 2 * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) := by
    have hD_eq : Polynomial.C D_h = 2 * Polynomial.C N_b := by
      dsimp only [D_h]; simp only [Polynomial.C_mul, map_ofNat]
    have hbn : b * n_h - Polynomial.C N_b * q_rem =
        -a * (Polynomial.C (b₁ ^ 2) * q_rem + b * Polynomial.C w₀) := by
      have h0 : L * b * q_rem - b * (L * q_rem) = 0 := by ring
      rw [hLb, hLq] at h0; linear_combination -h0
    have hQ : n_h ^ 2 - 2 * Polynomial.C D_h * (Polynomial.C (b₁ ^ 2) * q_rem +
        b * Polynomial.C w₀ + Polynomial.C N_b * q_div) =
        Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃ := by
      rw [hb_eq]; dsimp only [n_h, D_h, q_rem, w₀, q_div, z₁, z₂, z₃, E₁, E₂, nh₁]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
        Polynomial.C_pow, map_ofNat]; ring
    rw [← hQ, hH_eq, hF_eq, hq_eq]
    calc (Polynomial.C D_h * b + a * n_h) ^ 2 -
          Polynomial.C D_h ^ 2 * (b ^ 2 + a * (a * q_div + q_rem))
        = a * (a * n_h ^ 2 + 2 * Polynomial.C D_h *
            (b * n_h - Polynomial.C N_b * q_rem - Polynomial.C N_b * a * q_div)) := by
          rw [hD_eq]; ring
      _ = _ := by rw [hbn]; ring
  rcases dup_deg2_kummer_eval s₁ s₂ b₁ b₀ x₄ hR1_0 hR0_0 hb1sq hK with
    ⟨hDh_s, hz1, hz2, hz3, hW, hrest⟩
  set Dh_s : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
  set Wq : ℚ := -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
    2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
  have hDh_s' : D_h = 5 * Dh_s := hDh_s
  have hW' : 2 * W = 125 * Dh_s * Wq := hW
  have hrest' : 4 * rest = 125 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - Wq ^ 2) := hrest
  have hz4 : 4 * z₄ = 125 * rkummerDelta4R45 ![1, s₁, s₂, x₄] := by
    have hden : 5 * D_h ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hDh_ne)
    apply mul_right_cancel₀ hden
    have hdiv : W ^ 2 / (5 * D_h ^ 2) * (5 * D_h ^ 2) = W ^ 2 := div_mul_cancel₀ _ hden
    have h5D : 5 * D_h ^ 2 = 125 * Dh_s ^ 2 := by rw [hDh_s']; ring
    dsimp only [z₄]
    calc 4 * (W ^ 2 / (5 * D_h ^ 2) + rest) * (5 * D_h ^ 2)
        = (2 * W) ^ 2 + 4 * rest * (5 * D_h ^ 2) := by linear_combination 4 * hdiv
      _ = (125 * Dh_s * Wq) ^ 2 + 125 * (rkummerDelta4R45 ![1, s₁, s₂, x₄] - Wq ^ 2) *
            (125 * Dh_s ^ 2) := by rw [hW', hrest', h5D]
      _ = 125 * rkummerDelta4R45 ![1, s₁, s₂, x₄] * (5 * D_h ^ 2) := by rw [h5D]; ring
  have hrat : rkummerRat45 a b = ![1, s₁, s₂, x₄] := by
    simp only [rkummerRat45, hdeg, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte]; rfl
  refine ⟨hDh_ne, ha2_eq, hdiv_Hb, hfac_H, fun i => ?_⟩
  rw [hrat]; fin_cases i <;> assumption

end SingmastersConjecture
