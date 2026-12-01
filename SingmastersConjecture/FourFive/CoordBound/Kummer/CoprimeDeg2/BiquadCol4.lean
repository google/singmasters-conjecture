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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.BiquadCol4
public import SingmastersConjecture.FourFive.CoordBound.Kummer.CoprimeDeg2.Defs
public import SingmastersConjecture.FourFive.CoordBound.Kummer.SharedRoot.ScaleBridge

/-!
# Coprime degree-2 Kummer biquadratic column 4 identity (Pillar 5)

Proves `kummer45_coprime_deg2_biquad_col4` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Coprime degree-2 Kummer biquadratic column 4 identity (Pillar 5). -/
theorem kummer45_coprime_deg2_biquad_col4 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ : ℚ)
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
    ∀ i : Fin 4,
      R ^ 2 * kummerBiquad45 i 3 k l =
        if i = 3 then
          U4p 3 * U4m 3
        else
          U4p i * U4m 3 + U4p 3 * U4m i := by
  intro R U4p U4m k l i
  have hReq : R = (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 := by
    dsimp only [R]; ring
  have hj := j45_coprime_deg2_biquad_col4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (hReq ▸ hR) hb1 hb0 hd1 hd0
  set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]; let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v t => wsc t * v t
  have hk_eq : k = S X := by
    ext t; rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl |
      rfl <;> (dsimp only [k, X, S, wsc]; simp; try ring)
  have hl_eq : l = S Y := by
    ext t; rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl |
      rfl <;> (dsimp only [l, Y, S, wsc]; simp; try ring)
  have hbiq : kummerBiquad45 i 3 k l =
      (if i = 3 then 25 else 50) * (wsc i * wsc 3) * rkummerBiquad45 i 3 X Y := by
    rw [hk_eq, hl_eq]; exact kummer45_biquad_scale_bridge.1 i 3 X Y
  have hU4p := kummer45CoprimeU4_eq_j45 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 hR
  have hU4m := kummer45CoprimeU4_eq_j45 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) hR
  have h3p : U4p 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 := hU4p.2
  have h3m : U4m 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 := hU4m.2
  have hcast : ∀ (idx : Fin 3) (v : Fin 4), idx.castSucc = v →
      U4p v = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 v ∧
      U4m v = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) v := fun idx v hv =>
    hv ▸ ⟨hU4p.1 idx, hU4m.1 idx⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · have hi := hj 0; rw [← hReq] at hi; rcases hcast 0 0 rfl with ⟨h0p, h0m⟩
    simp only [Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 0 3 k l = 50 * (1 * 5) * rkummerBiquad45 0 3 X Y at hbiq
    rw [hbiq, h0p, h0m, h3p, h3m]; linear_combination -5 * hi
  · have hi := hj 1; rw [← hReq] at hi; rcases hcast 1 1 rfl with ⟨h1p, h1m⟩
    simp only [Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 1 3 k l = 50 * (1 * 5) * rkummerBiquad45 1 3 X Y at hbiq
    rw [hbiq, h1p, h1m, h3p, h3m]; linear_combination -5 * hi
  · have hi := hj 2; rw [← hReq] at hi; rcases hcast 2 2 rfl with ⟨h2p, h2m⟩
    simp only [Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 2 3 k l = 50 * (1 * 5) * rkummerBiquad45 2 3 X Y at hbiq
    rw [hbiq, h2p, h2m, h3p, h3m]; linear_combination -5 * hi
  · have hi := hj 3; rw [← hReq] at hi
    simp only [↓reduceIte] at hbiq ⊢
    change kummerBiquad45 3 3 k l = 25 * (5 * 5) * rkummerBiquad45 3 3 X Y at hbiq
    rw [hbiq, h3p, h3m]; linear_combination -(25 / 2 : ℚ) * hi

end SingmastersConjecture
