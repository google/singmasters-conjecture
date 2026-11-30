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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.Kummer.DuplicationDeg2.AlgebraicIds
public import SingmastersConjecture.FourFive.CoordBound.Kummer.DuplicationDeg2.CantorRed

/-!
# Degree-2 Kummer Duplication Law (Pillar 5)

Proves `kummer45_duplication_deg2`: projective compatibility of `kummerVec45 (cantorAdd45 D D)`
with `kummerDup45 (kummerVec45 D)` for degree-2 reduced Mumford divisors.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported glue proof from LEMMA graph requires >200k heartbeats
/-- Kummer duplication compatibility for degree-2 reduced Mumford divisors. -/
theorem kummer45_duplication_deg2 (D : Polynomial ℚ × Polynomial ℚ)
    (hD : IsMumfordRed45 D.1 D.2) (hdeg : D.1.natDegree = 2) :
    ∃ lam2 : ℚ, lam2 ≠ 0 ∧
      kummerDup45 (kummerVec45 D) = fun i => lam2 * kummerVec45 (cantorAdd45 D D) i :=
  by
  set s₁ : ℚ := -D.1.coeff 1
  set s₂ : ℚ := D.1.coeff 0
  set b₁ : ℚ := D.2.coeff 1
  set b₀ : ℚ := D.2.coeff 0
  set x₄ : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
  set D_h : ℚ := 2 * N_b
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
  set E₁ : ℚ := 2 * s₁
  set E₂ : ℚ := s₁ ^ 2 + 2 * s₂
  set z₁ : ℚ := c₃ ^ 2
  set z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
  set z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
  set W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
  set rest : ℚ :=
    -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
      4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
  set z₄ : ℚ := W ^ 2 / (5 * D_h ^ 2) + rest
  set Dh_small : ℚ := -s₁ ^ 2 * x₄ + s₁ * s₂ ^ 2 - 5 * s₁ * s₂ + 4 * s₁ + 4 * s₂ * x₄ + 10
  set W_quot : ℚ :=
    -2 * s₁ ^ 3 * x₄ + 2 * s₁ ^ 2 * s₂ ^ 2 - 10 * s₁ ^ 2 * s₂ - 12 * s₁ ^ 2 +
      2 * s₁ * s₂ * x₄ + 10 * s₁ * x₄ + 6 * s₂ ^ 3 + 35 * s₂ ^ 2 + 58 * s₂ - x₄ ^ 2 + 20
  rcases kummer45_dup_deg2_cantor_red D hD hdeg with ⟨hR1, hR0, hDh_ne, hb1sq, hK, μ, hμ_ne,
      hz_kummer⟩
  rcases kummer45_dup_deg2_algebraic_ids s₁ s₂ b₁ b₀ x₄ hR1 hR0 hb1sq hK with
    ⟨hDh_small, hz1_dup, hz2_dup, hz3_dup, hW_eq, hrest_dup⟩
  change D_h ≠ 0 at hDh_ne
  change D_h = 5 * Dh_small at hDh_small
  have hkD : kummerVec45 D = ![1, s₁, s₂, 5 * x₄] := by
    have hne0 : D.1.natDegree ≠ 0 := by omega
    have hne1 : D.1.natDegree ≠ 1 := by omega
    simp only [kummerVec45, hne0, hne1, ↓reduceIte]
    have h4 : b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5) = 5 * x₄ := by dsimp only [x₄]; ring
    change ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)] = ![1, s₁, s₂, 5 * x₄]
    rw [h4]
  have hDh_small_ne : Dh_small ≠ 0 := by
    intro h0; apply hDh_ne; rw [hDh_small, h0]; ring
  have hz4_dup : 4 * (5 * z₄) = kummerDup45 ![1, s₁, s₂, 5 * x₄] 3 := by
    have hW_sq : 4 * (W ^ 2 / D_h ^ 2) = 625 * W_quot ^ 2 := by
      have hW_eq' : W = (125 / 2 : ℚ) * Dh_small * W_quot := by linarith only [hW_eq]
      rw [hW_eq', hDh_small]
      field_simp [hDh_small_ne]; ring
    have hstep : 4 * (5 * z₄) = 4 * (W ^ 2 / D_h ^ 2) + 20 * rest := by
      dsimp only [z₄]; field_simp [hDh_ne]; ring
    rw [hstep, hW_sq, hrest_dup]; ring
  refine ⟨4 * μ, mul_ne_zero (by norm_num) hμ_ne, ?_⟩
  rw [hkD]
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl | rfl
  · have hzi := hz_kummer 0
    simp only [Matrix.cons_val_zero] at hzi
    rw [← hz1_dup, hzi]; ring
  · have hzi := hz_kummer 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hzi
    rw [← hz2_dup, hzi]; ring
  · have hzi := hz_kummer 2
    simp only [Matrix.cons_val] at hzi
    rw [← hz3_dup, hzi]; ring
  · have hzi := hz_kummer 3
    simp only [Matrix.cons_val] at hzi
    rw [← hz4_dup, hzi]; ring

end SingmastersConjecture
