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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs

/-!
# Shared Coprime Degree-2 Kummer Definitions (Pillar 5)

Defines `kummer45CoprimeU4` and proves its coordinate bridge to `j45CoprimeU4`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Normalized Kummer vector of the Cantor sum (`eps = 1`) or difference (`eps = -1`) of two
coprime degree-2 reduced Mumford divisors. -/
def kummer45CoprimeU4 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps : ℚ) : Fin 4 → ℚ :=
  let al₁ : ℚ := t₁ - s₁
  let al₀ : ℚ := s₂ - t₂
  let R : ℚ := al₁ ^ 2 * s₂ + al₁ * al₀ * s₁ + al₀ ^ 2
  let p₁ : ℚ := al₁ * b₀ - al₀ * b₁
  let p₀ : ℚ := -al₁ * s₂ * b₁ - (al₀ + al₁ * s₁) * b₀
  let q₁ : ℚ := -al₁ * d₀ + al₀ * d₁
  let q₀ : ℚ := al₁ * t₂ * d₁ + (al₀ + al₁ * t₁) * d₀
  let A₃ : ℚ := -(s₁ + t₁)
  let A₂ : ℚ := s₂ + t₂ + s₁ * t₁
  let C₃ : ℚ := p₁ + eps * q₁
  let C₂ : ℚ := (p₀ - t₁ * p₁) + eps * (q₀ - s₁ * q₁)
  let C₁ : ℚ := (t₂ * p₁ - t₁ * p₀) + eps * (s₂ * q₁ - s₁ * q₀)
  let W : ℚ := A₂ * C₃ ^ 2 - A₃ * C₂ * C₃ - C₁ * C₃ + C₂ ^ 2
  let Q4 : ℚ := A₂ * A₃ * C₃ ^ 2 - 4 * A₂ * C₂ * C₃ + 5 * A₂ * R ^ 2 +
      A₃ * C₂ ^ 2 + 5 * A₃ * C₃ ^ 2 + 2 * C₁ * C₂ - 10 * C₂ * C₃ + 25 * R ^ 2
  ![C₃ ^ 2,
    A₃ * C₃ ^ 2 - 2 * C₂ * C₃ + 5 * R ^ 2,
    (A₃ ^ 2 - A₂) * C₃ ^ 2 - 2 * A₃ * C₂ * C₃ + 5 * A₃ * R ^ 2 + 2 * C₁ * C₃ + C₂ ^ 2,
    W ^ 2 / R ^ 2 + 5 * Q4]

/-- Coordinate bridge between `kummer45CoprimeU4` and `j45CoprimeU4`. -/
lemma kummer45CoprimeU4_eq_j45 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps : ℚ)
    (hR : (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2 ≠ 0) :
    (∀ idx : Fin 3,
      kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps idx.castSucc =
        j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps idx.castSucc) ∧
    kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 3 =
      5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 3 := by
  have hReq_u : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 =
      (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2 := by ring
  have hu1 : b₁ * (t₂ - s₂) - b₀ * (s₁ - t₁) = (t₁ - s₁) * b₀ - (s₂ - t₂) * b₁ := by ring
  have hu0 : b₁ * (s₁ - t₁) * s₂ + b₀ * ((s₁ - t₁) * s₁ + (t₂ - s₂)) =
      -(t₁ - s₁) * s₂ * b₁ - ((s₂ - t₂) + (t₁ - s₁) * s₁) * b₀ := by ring
  have hv1 : -d₁ * (t₂ - s₂) + d₀ * (s₁ - t₁) = -(t₁ - s₁) * d₀ + (s₂ - t₂) * d₁ := by ring
  have hv0 : -d₁ * (s₁ - t₁) * t₂ - d₀ * ((s₁ - t₁) * t₁ + (t₂ - s₂)) =
      (t₁ - s₁) * t₂ * d₁ + ((s₂ - t₂) + (t₁ - s₁) * t₁) * d₀ := by ring
  have halg1 : ∀ (R C3 C2 E1 : ℚ),
      (-E1) * C3 ^ 2 - 2 * C2 * C3 + 5 * R ^ 2 = 5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2 := by
    intros; ring
  have halg2 : ∀ (R C3 C2 C1 E1 E2 : ℚ),
      ((-E1) ^ 2 - E2) * C3 ^ 2 - 2 * (-E1) * C2 * C3 + 5 * (-E1) * R ^ 2 + 2 * C1 * C3 +
        C2 ^ 2 =
      C2 ^ 2 + 2 * C3 * C1 - E1 * (5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2) - E2 * C3 ^ 2 := by
    intros; ring
  have halg3 : ∀ (R C3 C2 C1 E1 E2 : ℚ), R ≠ 0 →
      let Wk := E2 * C3 ^ 2 - (-E1) * C2 * C3 - C1 * C3 + C2 ^ 2
      let Q4 := E2 * (-E1) * C3 ^ 2 - 4 * E2 * C2 * C3 + 5 * E2 * R ^ 2 +
          (-E1) * C2 ^ 2 + 5 * (-E1) * C3 ^ 2 + 2 * C1 * C2 - 10 * C2 * C3 + 25 * R ^ 2
      let Wj := E1 * C2 * C3 + E2 * C3 ^ 2 - C1 * C3 + C2 ^ 2
      let rest := -E1 * E2 * C3 ^ 2 - E1 * C2 ^ 2 - 5 * E1 * C3 ^ 2 + 5 * E2 * R ^ 2 -
          4 * E2 * C2 * C3 + 25 * R ^ 2 + 2 * C1 * C2 - 10 * C2 * C3
      Wk ^ 2 / R ^ 2 + 5 * Q4 = 5 * (Wj ^ 2 / (5 * R ^ 2) + rest) := fun R C3 C2 C1 E1 E2 h0 =>
    by dsimp only; field_simp; ring
  unfold kummer45CoprimeU4 j45CoprimeU4
  refine ⟨fun idx => ?_, ?_⟩
  · fin_cases idx
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero]; rw [hu1, hv1]
    · simp only [Fin.mk_one, Fin.castSucc_one, Matrix.cons_val_one]
      rw [hReq_u, hu1, hu0, hv1, hv0]; exact halg1 _ _ _ _
    · simp only [Fin.reduceFinMk]
      rw [hReq_u, hu1, hu0, hv1, hv0]; exact halg2 _ _ _ _ _ _
  · simp only [Matrix.cons_val]
    rw [hReq_u, hu1, hu0, hv1, hv0]; exact halg3 _ _ _ _ _ _ hR

end SingmastersConjecture
