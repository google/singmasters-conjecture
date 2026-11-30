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
          U4p i * U4m 3 + U4p 3 * U4m i :=
  by
  have hU4_eq : ∀ (eps : ℚ) (idx : Fin 3),
      kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps idx.castSucc =
      j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps idx.castSucc := by
    intro eps idx
    have halg1 : ∀ (R C3 C2 E1 : ℚ),
        (-E1) * C3 ^ 2 - 2 * C2 * C3 + 5 * R ^ 2 = 5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2 := by
      intros; ring
    have halg2 : ∀ (R C3 C2 C1 E1 E2 : ℚ),
        ((-E1) ^ 2 - E2) * C3 ^ 2 - 2 * (-E1) * C2 * C3 + 5 * (-E1) * R ^ 2 + 2 * C1 * C3 + C2 ^ 2 =
        C2 ^ 2 + 2 * C3 * C1 - E1 * (5 * R ^ 2 - 2 * C3 * C2 - E1 * C3 ^ 2) - E2 * C3 ^ 2 := by
      intros; ring
    unfold kummer45CoprimeU4 j45CoprimeU4
    have hal1 : s₁ - t₁ = -(t₁ - s₁) := by ring
    have hal0 : t₂ - s₂ = -(s₂ - t₂) := by ring
    have hReq_u : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 =
        (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2 := by rw [hal1, hal0]; ring
    have hu1 : b₁ * (t₂ - s₂) - b₀ * (s₁ - t₁) = (t₁ - s₁) * b₀ - (s₂ - t₂) * b₁ := by
      rw [hal1, hal0]; ring
    have hu0 : b₁ * (s₁ - t₁) * s₂ + b₀ * ((s₁ - t₁) * s₁ + (t₂ - s₂)) =
        -(t₁ - s₁) * s₂ * b₁ - ((s₂ - t₂) + (t₁ - s₁) * s₁) * b₀ := by rw [hal1, hal0]; ring
    have hv1 : -d₁ * (t₂ - s₂) + d₀ * (s₁ - t₁) = -(t₁ - s₁) * d₀ + (s₂ - t₂) * d₁ := by
      rw [hal1, hal0]; ring
    have hv0 : -d₁ * (s₁ - t₁) * t₂ - d₀ * ((s₁ - t₁) * t₁ + (t₂ - s₂)) =
        (t₁ - s₁) * t₂ * d₁ + ((s₂ - t₂) + (t₁ - s₁) * t₁) * d₀ := by rw [hal1, hal0]; ring
    fin_cases idx
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Matrix.cons_val_zero]
      rw [hu1, hv1]
    · simp only [Fin.mk_one, Fin.castSucc_one, Matrix.cons_val_one]
      rw [hReq_u, hu1, hu0, hv1, hv0]
      exact halg1 _ _ _ _
    · simp only [Fin.reduceFinMk]
      rw [hReq_u, hu1, hu0, hv1, hv0]
      exact halg2 _ _ _ _ _ _
  have hU4_3 : ∀ (eps : ℚ),
      kummer45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 3 =
      5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps 3 := by
    intro eps
    have halg3 : ∀ (R C3 C2 C1 E1 E2 : ℚ), R ≠ 0 →
        let Wk := E2 * C3 ^ 2 - (-E1) * C2 * C3 - C1 * C3 + C2 ^ 2
        let Q4 := E2 * (-E1) * C3 ^ 2 - 4 * E2 * C2 * C3 + 5 * E2 * R ^ 2 +
            (-E1) * C2 ^ 2 + 5 * (-E1) * C3 ^ 2 + 2 * C1 * C2 - 10 * C2 * C3 + 25 * R ^ 2
        let Wj := E1 * C2 * C3 + E2 * C3 ^ 2 - C1 * C3 + C2 ^ 2
        let rest := -E1 * E2 * C3 ^ 2 - E1 * C2 ^ 2 - 5 * E1 * C3 ^ 2 + 5 * E2 * R ^ 2 -
            4 * E2 * C2 * C3 + 25 * R ^ 2 + 2 * C1 * C2 - 10 * C2 * C3
        Wk ^ 2 / R ^ 2 + 5 * Q4 = 5 * (Wj ^ 2 / (5 * R ^ 2) + rest) := by
      intro R C3 C2 C1 E1 E2 hR0
      dsimp only
      field_simp
      ring
    unfold kummer45CoprimeU4 j45CoprimeU4
    have hal1 : s₁ - t₁ = -(t₁ - s₁) := by ring
    have hal0 : t₂ - s₂ = -(s₂ - t₂) := by ring
    have hReq_u : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 =
        (t₁ - s₁) ^ 2 * s₂ + (t₁ - s₁) * (s₂ - t₂) * s₁ + (s₂ - t₂) ^ 2 := by rw [hal1, hal0]; ring
    have hu1 : b₁ * (t₂ - s₂) - b₀ * (s₁ - t₁) = (t₁ - s₁) * b₀ - (s₂ - t₂) * b₁ := by
      rw [hal1, hal0]; ring
    have hu0 : b₁ * (s₁ - t₁) * s₂ + b₀ * ((s₁ - t₁) * s₁ + (t₂ - s₂)) =
        -(t₁ - s₁) * s₂ * b₁ - ((s₂ - t₂) + (t₁ - s₁) * s₁) * b₀ := by rw [hal1, hal0]; ring
    have hv1 : -d₁ * (t₂ - s₂) + d₀ * (s₁ - t₁) = -(t₁ - s₁) * d₀ + (s₂ - t₂) * d₁ := by
      rw [hal1, hal0]; ring
    have hv0 : -d₁ * (s₁ - t₁) * t₂ - d₀ * ((s₁ - t₁) * t₁ + (t₂ - s₂)) =
        (t₁ - s₁) * t₂ * d₁ + ((s₂ - t₂) + (t₁ - s₁) * t₁) * d₀ := by rw [hal1, hal0]; ring
    simp only [Matrix.cons_val]
    rw [hReq_u, hu1, hu0, hv1, hv0]
    exact halg3 _ _ _ _ _ _ hR
  intro R U4p U4m k l i
  have hReq : R = (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 := by
    dsimp only [R]; ring
  have hR_j : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 ≠ 0 := by
    rw [← hReq]; exact hR
  have hj := j45_coprime_deg2_biquad_col4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR_j hb1 hb0 hd1 hd0
  have hsb := kummer45_biquad_scale_bridge.1
  set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v t => wsc t * v t
  have hk_eq : k = S X := by
    ext t; fin_cases t
    · change 1 = 1 * 1; ring
    · change s₁ = 1 * s₁; ring
    · change s₂ = 1 * s₂; ring
    · change b₁ ^ 2 - 5 * s₁ * (s₁ ^ 2 - s₂ - 5) = 5 * ((1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ -
        5)); ring
  have hl_eq : l = S Y := by
    ext t; fin_cases t
    · change 1 = 1 * 1; ring
    · change t₁ = 1 * t₁; ring
    · change t₂ = 1 * t₂; ring
    · change d₁ ^ 2 - 5 * t₁ * (t₁ ^ 2 - t₂ - 5) = 5 * ((1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ -
        5)); ring
  have hbiq : kummerBiquad45 i 3 k l =
      (if i = 3 then 25 else 50) * (wsc i * wsc 3) * rkummerBiquad45 i 3 X Y := by
    rw [hk_eq, hl_eq]
    exact hsb i 3 X Y
  fin_cases i
  · have hi := hj 0; rw [← hReq] at hi
    have h0p : U4p 0 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 0 := hU4_eq 1 0
    have h0m : U4m 0 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 0 := hU4_eq (-1) 0
    have h3p : U4p 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 := hU4_3 1
    have h3m : U4m 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 := hU4_3 (-1)
    simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 0 3 k l = 50 * (1 * 5) * rkummerBiquad45 0 3 X Y at hbiq
    rw [hbiq, h0p, h0m, h3p, h3m]
    linear_combination -5 * hi
  · have hi := hj 1; rw [← hReq] at hi
    have h1p : U4p 1 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 1 := hU4_eq 1 1
    have h1m : U4m 1 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 1 := hU4_eq (-1) 1
    have h3p : U4p 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 := hU4_3 1
    have h3m : U4m 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 := hU4_3 (-1)
    simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 1 3 k l = 50 * (1 * 5) * rkummerBiquad45 1 3 X Y at hbiq
    rw [hbiq, h1p, h1m, h3p, h3m]
    linear_combination -5 * hi
  · have hi := hj 2; rw [← hReq] at hi
    have h2p : U4p 2 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 2 := hU4_eq 1 2
    have h2m : U4m 2 = j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 2 := hU4_eq (-1) 2
    have h3p : U4p 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 := hU4_3 1
    have h3m : U4m 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 := hU4_3 (-1)
    simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 2 3 k l = 50 * (1 * 5) * rkummerBiquad45 2 3 X Y at hbiq
    rw [hbiq, h2p, h2m, h3p, h3m]
    linear_combination -5 * hi
  · have hi := hj 3; rw [← hReq] at hi
    have h3p : U4p 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 3 := hU4_3 1
    have h3m : U4m 3 = 5 * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) 3 := hU4_3 (-1)
    simp only [Fin.reduceFinMk, ↓reduceIte] at hbiq ⊢
    change kummerBiquad45 3 3 k l = 25 * (5 * 5) * rkummerBiquad45 3 3 X Y at hbiq
    rw [hbiq, h3p, h3m]
    linear_combination -(25 / 2 : ℚ) * hi

end SingmastersConjecture
