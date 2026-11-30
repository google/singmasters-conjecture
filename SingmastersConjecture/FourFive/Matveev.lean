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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Matveev Linear Form Hypothesis and Baker Setup Definitions

Defines the absolute logarithmic height `absLogHeight`, the relative-unit setup structure
`RelUnitSetup45`, and the explicit Matveev (2000) real linear form in logarithms hypothesis
`MatveevRealLinearFormBound : Prop` threaded through the `(4, 5)` collision proof.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Absolute logarithmic height `h(x) = log H_K(x) / [K : ℚ]` on a number field `K`. -/
noncomputable def absLogHeight {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)

/-- Bundled field-tower and embedding data for the relative-unit Baker–Matveev step. -/
structure RelUnitSetup45 : Type 1 where
  /-- The quintic subfield `F`. -/
  F : Type
  [instFieldF : Field F]
  [instNFF : NumberField F]
  /-- The degree-10 quadratic extension `N / F`. -/
  N : Type
  [instFieldN : Field N]
  [instNFN : NumberField N]
  [instAlgFN : Algebra F N]
  [instTowerQFN : IsScalarTower ℚ F N]
  /-- The compositum `L`. -/
  L : Type
  [instFieldL : Field L]
  [instNFL : NumberField L]
  /-- The nontrivial `F`-automorphism of `N`. -/
  ι : N ≃ₐ[F] N
  /-- First embedding `N →+* L`. -/
  φ₁ : N →+* L
  /-- Second embedding `N →+* L`. -/
  φ₂ : N →+* L
  /-- Real embedding `L →+* ℝ`. -/
  ιL : L →+* ℝ
  /-- The six infinite places of `N` with `v ∘ ι = v`. -/
  vPlus : Fin 6 → NumberField.InfinitePlace N
  /-- Fixed auxiliary constant `c₀ ∈ L`. -/
  c₀ : L

/-- Matveev's (2000) real-case lower bound for linear forms in logarithms of algebraic numbers.
Carried as an explicit hypothesis of `no_four_five_collision_of_matveev` rather than an axiom. -/
def MatveevRealLinearFormBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L]
    (ιL : L →+* ℝ)
    (n : ℕ) (_hn : 1 ≤ n)
    (α : Fin n → L) (_hα_pos : ∀ j, 0 < ιL (α j))
    (b : Fin n → ℤ)
    (_hΛ : ∑ j : Fin n, (b j : ℝ) * Real.log (ιL (α j)) ≠ 0)
    (B : ℝ) (_hB1 : 1 ≤ B) (_hB : ∀ j, |(b j : ℝ)| ≤ B)
    (A : Fin n → ℝ)
    (_hA_h : ∀ j, (Module.finrank ℚ L : ℝ) * absLogHeight (α j) ≤ A j)
    (_hA_log : ∀ j, |Real.log (ιL (α j))| ≤ A j)
    (_hA_min : ∀ j, (16 : ℝ) / 100 ≤ A j),
    -(14 / 10 : ℝ) * (30 : ℝ) ^ (n + 3) * (n : ℝ) ^ ((9 : ℝ) / 2) *
      (Module.finrank ℚ L : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ L : ℝ)) *
      (1 + Real.log B) * (∏ j : Fin n, A j) <
    Real.log |∑ j : Fin n, (b j : ℝ) * Real.log (ιL (α j))|

end SingmastersConjecture
