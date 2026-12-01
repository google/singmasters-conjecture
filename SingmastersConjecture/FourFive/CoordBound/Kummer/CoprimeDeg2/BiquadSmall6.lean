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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.BiquadSmall6
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.Defs

/-!
# Coprime degree-2 Kummer biquadratic small-6 identities (Pillar 5)

Proves `kummer45_coprime_deg2_biquad_small6` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Coprime degree-2 Kummer biquadratic small-6 identities (Pillar 5). -/
theorem kummer45_coprime_deg2_biquad_small6 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
    (hR : (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2 ≠ 0)
    (hb1 : 2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ +
      4) - s₁ * b₁ ^ 2)
    (hb0 : b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2)
    (hd1 : 2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ +
      4) - t₁ * d₁ ^ 2)
    (hd0 : d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2) :
    let R : ℚ := (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2
    let U4p := kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1
    let U4m := kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1)
    let k : Fin 4 → ℚ := ![1, s₁, s₂, b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5)]
    let l : Fin 4 → ℚ := ![1, t₁, t₂, d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5)]
    ∀ i j : Fin 3,
      R ^ 2 * kummerBiquad45 i.castSucc j.castSucc k l =
        if i = j then
          U4p i.castSucc * U4m i.castSucc
        else
          U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc := by
  have hkm : ∀ (x4 y4 s1 s2 t1 t2 : ℚ),
      let k := ![1, s1, s2, 5 * x4]; let l := ![1, t1, t2, 5 * y4]
      let X := ![1, s1, s2, x4]; let Y := ![1, t1, t2, y4]
      kummerM11_45 k l = 25 * rkummerB11_45 X Y ∧ kummerM12_45 k l = 50 * rkummerB12_45 X Y ∧
      kummerM13_45 k l = 50 * rkummerB13_45 X Y ∧ kummerM22_45 k l = 25 * rkummerB22_45 X Y ∧
      kummerM23_45 k l = 50 * rkummerB23_45 X Y ∧ kummerM33_45 k l = 25 * rkummerB33_45 X Y := by
    intro x4 y4 s1 s2 t1 t2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [kummerM11_45, kummerM12_45, kummerM13_45, kummerM22_45, kummerM23_45,
        kummerM33_45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB22_45, rkummerB23_45,
        rkummerB33_45, rkummerSymPair45, rkummerDiagPair45]; simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring)
  intro R U4p U4m k l i j
  have hReq : R = (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 := by
    dsimp only [R]; ring
  have hj := j45_coprime_deg2_biquad_small6 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (hReq ▸ hR) hb1 hb0 hd1 hd0
  set x4 : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set y4 : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  have hk_eq : k = ![1, s₁, s₂, 5 * x4] := by
    ext t; rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl |
      rfl <;> (dsimp only [k, x4]; simp; try ring)
  have hl_eq : l = ![1, t₁, t₂, 5 * y4] := by
    ext t; rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl |
      rfl <;> (dsimp only [l, y4]; simp; try ring)
  have hU4p := (kummer45CoprimeU4_eq_j45 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 hR).1
  have hU4m := (kummer45CoprimeU4_eq_j45 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) hR).1
  have hij : U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc =
      50 * R ^ 2 * rkummerBiquad45 i.castSucc j.castSucc ![1, s₁, s₂, x4] ![1, t₁, t₂, y4] := by
    have h0 := hj i j; rwa [← hReq, ← hU4p i, ← hU4p j, ← hU4m i, ← hU4m j] at h0
  rcases hkm x4 y4 s₁ s₂ t₁ t₂ with ⟨h11, h12, h13, h22, h23, h33⟩
  rw [hk_eq, hl_eq]
  have h2cs : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    simp only [Fin.castSucc_zero, Fin.castSucc_one, h2cs, Fin.reduceEq, ↓reduceIte,
      kummerBiquad45, rkummerBiquad45] at hij ⊢ <;>
    first
    | (rw [h11]; linarith) | (rw [h12]; linarith) | (rw [h13]; linarith)
    | (rw [h22]; linarith) | (rw [h23]; linarith) | (rw [h33]; linarith)

end SingmastersConjecture
