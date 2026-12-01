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

public import SingmastersConjecture.Outer.SqrtLogBound.BinomialBP

/-!
# Linear (`d_n = 1`) Step A Shifted-Binomial Determinant and Sieve Bounds

Specializes the unified `q`-block machinery in `BinomialBP` to `q = 2` (`2 * m` columns).
-/

@[expose] public section

open Finset Metric Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- Step A determinant upper bound for the linear (`d_n = 1`, `2 * m` column) matrix. -/
noncomputable def stepABound1 (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  ((2 * m).factorial : ℝ) * 2 ^ (2 * m - 1) * (Δ / 4) ^ (2 * m * (2 * m - 1) / 2) *
    (∏ i ∈ range m, (1 / (i.factorial : ℝ))) * (m.factorial : ℝ) *
    (∏ r ∈ range m, R / (R - δ) ^ (m + r + 1)) *
    (∏ i ∈ range m, ((R + (i : ℝ)) ^ i / (i.factorial : ℝ))) * Bf ^ m

private lemma stepABound1_eq (m : ℕ) (Δ δ R Bf : ℝ) :
    stepABound1 m Δ δ R Bf = stepABoundQ 2 m Δ δ R Bf := by simp [stepABound1, stepABoundQ]

/-- **Linear (`d_n = 1`) integer relation extraction on `[a, a + Δ]`.** -/
theorem exists_int_lin_relation_of_interval {m N : ℕ} (hm : 1 ≤ m) (m_star : ℤ)
    {a Δ δ R Bf Y_max ε_y : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ) (hδR : δ < R) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hU : closedBall (m_star : ℂ) R ⊆ U)
    (hBf : ∀ z ∈ sphere (m_star : ℂ) R, ‖f z‖ ≤ Bf) (xs ys : Fin N → ℤ) (hxs : StrictMono xs)
    (hxa : ∀ r, (xs r : ℝ) ∈ Set.Icc a (a + Δ)) (hxδ : ∀ r, |(xs r : ℝ) - (m_star : ℝ)| ≤ δ)
    (hys : ∀ r, |(ys r : ℝ)| ≤ Y_max) (hε : ∀ r, ‖(ys r : ℂ) - f (xs r : ℂ)‖ ≤ ε_y)
    (hsmall : stepABound1 m Δ δ R Bf < 1 / 2)
    (hpert : ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
      (max 1 Y_max + ε_y) ^ m * ε_y < 1 / 2) :
    ∃ c : Fin 2 → Fin m → ℤ, (∃ j i, c j i ≠ 0) ∧
      (∀ r, ∑ j : Fin 2, (∑ i : Fin m,
        (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) ∧
      ∀ j i, |(c j i : ℝ)| ≤ ((2 * m).factorial : ℝ) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
        (max 1 Y_max) ^ m := by
  rw [stepABound1_eq] at hsmall
  simpa using exists_int_relation_of_interval (q := 2) (by omega) hm m_star hΔ hδ hδR hf hU hBf
    xs ys hxs hxa hxδ hys hε hsmall (by simpa using hpert)

/-- **Non-degeneracy of the linear relation**: some `c 1 i` is nonzero when `m ≤ N`. -/
theorem exists_ne_zero_of_int_lin_relation {m N : ℕ} (hmN : m ≤ N) (m_star : ℤ)
    (xs ys : Fin N → ℤ) (hxs : Function.Injective xs) (c : Fin 2 → Fin m → ℤ)
    (hc : ∃ j i, c j i ≠ 0)
    (hrel : ∀ r, ∑ j : Fin 2, (∑ i : Fin m,
      (c j i : ℝ) * shiftedBinomR m_star (i : ℕ) (xs r : ℝ)) * (ys r : ℝ) ^ (j : ℕ) = 0) :
    ∃ i, c 1 i ≠ 0 := by
  obtain ⟨j, hj, i, hi⟩ :=
    exists_ne_zero_of_int_relation (by omega) hmN m_star xs ys hxs c hc hrel
  fin_cases j <;> [exact absurd rfl hj; exact ⟨i, hi⟩]

/-- Exponent of the closed-form bound for `stepABound1`. -/
noncomputable def stepAExponent1 (m : ℕ) (Δ δ R Bf : ℝ) : ℝ :=
  (m : ℝ) ^ 2 * (2 * log (Δ / 4) - 3 / 2 * log (R - δ) + 1 / 2 * log (R + m) -
      log m + 3 / 2) +
    (m : ℝ) * (log Bf + log R - 1 / 2 * log (R - δ) - 1 / 2 * log (R + m) -
      log (Δ / 4) + 2 * log m + 2 * log (2 * m) + 2 * log 2)

/-- **Linear (`d_n = 1`) Step A smallness criterion.** -/
theorem stepABound1_lt_half {m : ℕ} (hm : 1 ≤ m) {Δ δ R Bf : ℝ} (hΔ : 0 < Δ) (hδ : 0 ≤ δ)
    (hδR : δ < R) (hBf : 0 < Bf) (h : stepAExponent1 m Δ δ R Bf < -log 2) :
    stepABound1 m Δ δ R Bf < 1 / 2 := by
  rw [stepABound1_eq]
  refine stepABoundQ_lt_half (by omega) hm hΔ hδ hδR hBf ?_
  have heq : stepAExponentQ 2 m Δ δ R Bf = stepAExponent1 m Δ δ R Bf := by
    simp only [stepAExponentQ, stepAExponent1, Nat.cast_ofNat,
      show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    ring
  rwa [heq]

/-- **Linear (`d_n = 1`) Step A perturbation smallness criterion.** -/
theorem stepAPert1_lt_half {m : ℕ} (hm : 1 ≤ m) {δ Y_max ε_y : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε_y)
    (h : (2 * (m : ℝ) + 1) * log (2 * (m : ℝ)) + 2 * (m : ℝ) ^ 2 * log (δ + (m : ℝ)) +
      (m : ℝ) * log (max 1 Y_max + ε_y) + log ε_y < -log 2) :
    ((2 * m).factorial : ℝ) * (2 * (m : ℝ)) * ((δ + (m : ℝ)) ^ m) ^ (2 * m) *
      (max 1 Y_max + ε_y) ^ m * ε_y < 1 / 2 := by
  simpa using stepAPertQ_lt_half (q := 2) (by omega) hm hδ hε (by simpa using h)

end SingmastersConjecture.Outer.SqrtLogBound
