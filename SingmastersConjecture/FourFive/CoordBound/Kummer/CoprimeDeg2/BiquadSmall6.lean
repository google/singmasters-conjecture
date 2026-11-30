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
          U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc :=
  by
  have hkm11 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM11_45 k l = 25 * rkummerB11_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM11_45 rkummerB11_45 rkummerSymPair45 rkummerDiagPair45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3, hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]
    ring
  have hkm12 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM12_45 k l = 50 * rkummerB12_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 hkm11
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM12_45 rkummerB12_45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3]
    simp only [mul_add, mul_sub]
    have ht0 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 0 1 1) = 500 * 1 ^ 2 * t1 ^ 2 +
        500 * s1 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht1 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 0 1 2) = 400 * 1 ^ 2 * t1 * t2 +
        400 * s1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht2 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 0 2 3) = 50 * 1 ^ 2 * t2 * (5 * y4) +
        50 * s2 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht3 : (50 : ℚ) * (20 * rkummerDiagPair45 X Y 0 1) = 1000 * 1 * s1 * 1 * t1 := by
      unfold rkummerDiagPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht4 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 1 0 2) = 400 * 1 * s1 * 1 * t2 +
        400 * 1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht5 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 1 2 2) = 250 * 1 * s1 * t2 ^ 2 +
        250 * s2 ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht6 : (50 : ℚ) * rkummerSymPair45 X Y 0 1 3 3 = 2 * 1 * s1 * (5 * y4) ^ 2 +
        2 * (5 * x4) ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht7 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 2 0 3) = 50 * 1 * s2 * 1 * (5 * y4) +
        50 * 1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht8 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 2 1 2) = 250 * 1 * s2 * t1 * t2 +
        250 * s1 * s2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht9 : (50 : ℚ) * (2 * rkummerSymPair45 X Y 0 2 2 3) = 20 * 1 * s2 * t2 * (5 * y4) +
        20 * s2 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht10 : (50 : ℚ) * rkummerSymPair45 X Y 0 3 1 3 = 2 * 1 * (5 * x4) * t1 * (5 * y4) +
        2 * s1 * (5 * x4) * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht11 : (50 : ℚ) * (2 * rkummerSymPair45 X Y 0 3 2 2) = 20 * 1 * (5 * x4) * t2 ^ 2 +
        20 * s2 ^ 2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht12 : (50 : ℚ) * rkummerSymPair45 X Y 1 1 2 3 = 10 * s1 ^ 2 * t2 * (5 * y4) +
        10 * s2 * (5 * x4) * t1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    have ht13 : (50 : ℚ) * rkummerSymPair45 X Y 1 2 1 3 = 10 * s1 * s2 * t1 * (5 * y4) +
        10 * s1 * (5 * x4) * t1 * t2 := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13]
    abel
  have hkm13 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM13_45 k l = 50 * rkummerB13_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 hkm11 hkm12
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM13_45 rkummerB13_45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3]
    simp only [mul_add, mul_sub]
    have ht0 : (50 : ℚ) * ((-16) * rkummerDiagPair45 X Y 0 0) = (-800) * 1 ^ 2 * 1 ^ 2 := by
      unfold rkummerDiagPair45; rw [hX0, hY0]; ring
    have ht1 : (50 : ℚ) * (50 * rkummerSymPair45 X Y 0 0 0 1) = 2500 * 1 ^ 2 * 1 * t1 +
        2500 * 1 * s1 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht2 : (50 : ℚ) * (20 * rkummerSymPair45 X Y 0 0 0 2) = 1000 * 1 ^ 2 * 1 * t2 +
        1000 * 1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht3 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 0 0 3) = 100 * 1 ^ 2 * 1 * (5 * y4) +
        100 * 1 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX3, hY0, hY3]; ring
    have ht4 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 0 1 2) = 500 * 1 ^ 2 * t1 * t2 +
        500 * s1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht5 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 0 2 2) = 200 * 1 ^ 2 * t2 ^ 2 +
        200 * s2 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht6 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 1 0 3) = 40 * 1 * s1 * 1 * (5 * y4) +
        40 * 1 * (5 * x4) * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht7 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 1 1 1) = 500 * 1 * s1 * t1 ^ 2 +
        500 * s1 ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht8 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 1 1 2) = 200 * 1 * s1 * t1 * t2 +
        200 * s1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht9 : (50 : ℚ) * (25 * rkummerDiagPair45 X Y 0 2) = 1250 * 1 * s2 * 1 * t2 := by
      unfold rkummerDiagPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht10 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 2 1 1) = 200 * 1 * s2 * t1 ^ 2 +
        200 * s1 ^ 2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht11 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 2 1 3) = 50 * 1 * s2 * t1 * (5 * y4) +
        50 * s1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht12 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 2 2 2) = 250 * 1 * s2 * t2 ^ 2 +
        250 * s2 ^ 2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht13 : (50 : ℚ) * rkummerSymPair45 X Y 0 2 3 3 = 2 * 1 * s2 * (5 * y4) ^ 2 +
        2 * (5 * x4) ^ 2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht14 : (50 : ℚ) * rkummerSymPair45 X Y 0 3 2 3 = 2 * 1 * (5 * x4) * t2 * (5 * y4) +
        2 * s2 * (5 * x4) * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht15 : (50 : ℚ) * rkummerSymPair45 X Y 1 2 2 3 = 10 * s1 * s2 * t2 * (5 * y4) +
        10 * s2 * (5 * x4) * t1 * t2 := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    have ht16 : (50 : ℚ) * rkummerDiagPair45 X Y 1 3 = 2 * s1 * (5 * x4) * t1 * (5 * y4) := by
      unfold rkummerDiagPair45; rw [hX1, hX3, hY1, hY3]; ring
    have ht17 : (50 : ℚ) * rkummerDiagPair45 X Y 2 2 = 50 * s2 ^ 2 * t2 ^ 2 := by
      unfold rkummerDiagPair45; rw [hX2, hY2]; ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16,
        ht17]
    abel
  have hkm22 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM22_45 k l = 25 * rkummerB22_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 hkm11 hkm12 hkm13
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM22_45 rkummerB22_45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3]
    simp only [mul_add, mul_sub]
    have ht0 : (25 : ℚ) * (32 * rkummerDiagPair45 X Y 0 0) = 800 * 1 ^ 2 * 1 ^ 2 := by
      unfold rkummerDiagPair45; rw [hX0, hY0]; ring
    have ht1 : (25 : ℚ) * (100 * rkummerSymPair45 X Y 0 0 0 1) = 2500 * 1 ^ 2 * 1 * t1 +
        2500 * 1 * s1 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht2 : (25 : ℚ) * (40 * rkummerSymPair45 X Y 0 0 0 2) = 1000 * 1 ^ 2 * 1 * t2 +
        1000 * 1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht3 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 0 0 3) = 100 * 1 ^ 2 * 1 * (5 * y4) +
        100 * 1 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX3, hY0, hY3]; ring
    have ht4 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 0 1 2) = 500 * 1 ^ 2 * t1 * t2 +
        500 * s1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht5 : (25 : ℚ) * (8 * rkummerSymPair45 X Y 0 0 1 3) = 40 * 1 ^ 2 * t1 * (5 * y4) +
        40 * s1 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht6 : (25 : ℚ) * (17 * rkummerSymPair45 X Y 0 0 2 2) = 425 * 1 ^ 2 * t2 ^ 2 +
        425 * s2 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht7 : (25 : ℚ) * (40 * rkummerSymPair45 X Y 0 1 0 2) = 1000 * 1 * s1 * 1 * t2 +
        1000 * 1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht8 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 1 1 1) = 500 * 1 * s1 * t1 ^ 2 +
        500 * s1 ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht9 : (25 : ℚ) * (16 * rkummerSymPair45 X Y 0 1 1 2) = 400 * 1 * s1 * t1 * t2 +
        400 * s1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht10 : (25 : ℚ) * (10 * rkummerSymPair45 X Y 0 1 2 3) = 50 * 1 * s1 * t2 * (5 * y4) +
        50 * s2 * (5 * x4) * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht11 : (25 : ℚ) * (32 * rkummerDiagPair45 X Y 0 2) = 800 * 1 * s2 * 1 * t2 := by
      unfold rkummerDiagPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht12 : (25 : ℚ) * (10 * rkummerSymPair45 X Y 0 2 1 3) = 50 * 1 * s2 * t1 * (5 * y4) +
        50 * s1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht13 : (25 : ℚ) * (10 * rkummerSymPair45 X Y 0 2 2 2) = 250 * 1 * s2 * t2 ^ 2 +
        250 * s2 ^ 2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht14 : (25 : ℚ) * (10 * rkummerSymPair45 X Y 0 3 1 2) = 50 * 1 * (5 * x4) * t1 * t2 +
        50 * s1 * s2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht15 : (25 : ℚ) * (4 * rkummerSymPair45 X Y 0 3 2 3) = 4 * 1 * (5 * x4) * t2 * (5 * y4) +
        4 * s2 * (5 * x4) * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht16 : (25 : ℚ) * rkummerSymPair45 X Y 1 1 3 3 = s1 ^ 2 * (5 * y4) ^ 2 +
        (5 * x4) ^ 2 * t1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX1, hX3, hY1, hY3]; ring
    have ht17 : (25 : ℚ) * (2 * rkummerSymPair45 X Y 1 3 2 2) = 10 * s1 * (5 * x4) * t2 ^ 2 +
        10 * s2 ^ 2 * t1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    have ht18 : (25 : ℚ) * (2 * rkummerDiagPair45 X Y 2 2) = 50 * s2 ^ 2 * t2 ^ 2 := by
      unfold rkummerDiagPair45; rw [hX2, hY2]; ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16,
        ht17, ht18]
    abel
  have hkm23 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM23_45 k l = 50 * rkummerB23_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 hkm11 hkm12 hkm13 hkm22
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM23_45 rkummerB23_45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3]
    simp only [mul_add, mul_sub]
    have ht0 : (50 : ℚ) * ((-50) * rkummerSymPair45 X Y 0 0 1 1) =
        (-2500) * 1 ^ 2 * t1 ^ 2 - 2500 * s1 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht1 : (50 : ℚ) * (20 * rkummerSymPair45 X Y 0 0 1 2) = 1000 * 1 ^ 2 * t1 * t2 +
        1000 * s1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht2 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 0 1 3) = 100 * 1 ^ 2 * t1 * (5 * y4) +
        100 * s1 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht3 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 0 2 2) = 500 * 1 ^ 2 * t2 ^ 2 +
        500 * s2 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht4 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 0 2 3) = 80 * 1 ^ 2 * t2 * (5 * y4) +
        80 * s2 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht5 : (50 : ℚ) * (100 * rkummerDiagPair45 X Y 0 1) = 5000 * 1 * s1 * 1 * t1 := by
      unfold rkummerDiagPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht6 : (50 : ℚ) * (20 * rkummerSymPair45 X Y 0 1 0 2) = 1000 * 1 * s1 * 1 * t2 +
        1000 * 1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht7 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 1 0 3) = 100 * 1 * s1 * 1 * (5 * y4) +
        100 * 1 * (5 * x4) * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht8 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 1 1 2) = 500 * 1 * s1 * t1 * t2 +
        500 * s1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht9 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 1 1 3) = 40 * 1 * s1 * t1 * (5 * y4) +
        40 * s1 * (5 * x4) * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht10 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 1 2 2) = 400 * 1 * s1 * t2 ^ 2 +
        400 * s2 ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht11 : (50 : ℚ) * (20 * rkummerDiagPair45 X Y 0 2) = 1000 * 1 * s2 * 1 * t2 := by
      unfold rkummerDiagPair45; rw [hX0, hX2, hY0, hY2]; ring
    have ht12 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 2 0 3) = 80 * 1 * s2 * 1 * (5 * y4) +
        80 * 1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht13 : (50 : ℚ) * (10 * rkummerSymPair45 X Y 0 2 1 1) = 500 * 1 * s2 * t1 ^ 2 +
        500 * s1 ^ 2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht14 : (50 : ℚ) * (8 * rkummerSymPair45 X Y 0 2 1 2) = 400 * 1 * s2 * t1 * t2 +
        400 * s1 * s2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht15 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 2 2 3) = 50 * 1 * s2 * t2 * (5 * y4) +
        50 * s2 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht16 : (50 : ℚ) * (4 * rkummerSymPair45 X Y 0 3 1 1) = 40 * 1 * (5 * x4) * t1 ^ 2 +
        40 * s1 ^ 2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht17 : (50 : ℚ) * (5 * rkummerSymPair45 X Y 0 3 2 2) = 50 * 1 * (5 * x4) * t2 ^ 2 +
        50 * s2 ^ 2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht18 : (50 : ℚ) * rkummerSymPair45 X Y 1 2 3 3 = 2 * s1 * s2 * (5 * y4) ^ 2 +
        2 * (5 * x4) ^ 2 * t1 * t2 := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    have ht19 : (50 : ℚ) * rkummerSymPair45 X Y 1 3 2 3 = 2 * s1 * (5 * x4) * t2 * (5 * y4) +
        2 * s2 * (5 * x4) * t1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX1, hX2, hX3, hY1, hY2, hY3]; ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16,
        ht17, ht18, ht19]
    abel
  have hkm33 : ∀ (x4 y4 s1 s2 t1 t2 : ℚ) (k l X Y : Fin 4 → ℚ),
      k 0 = 1 → k 1 = s1 → k 2 = s2 → k 3 = 5 * x4 →
      l 0 = 1 → l 1 = t1 → l 2 = t2 → l 3 = 5 * y4 →
      X 0 = 1 → X 1 = s1 → X 2 = s2 → X 3 = x4 →
      Y 0 = 1 → Y 1 = t1 → Y 2 = t2 → Y 3 = y4 →
      kummerM33_45 k l = 25 * rkummerB33_45 X Y := by
    clear s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR hb1 hb0 hd1 hd0 hkm11 hkm12 hkm13 hkm22 hkm23
    intro x4 y4 s1 s2 t1 t2 k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2 hY3
    unfold kummerM33_45 rkummerB33_45
    dsimp only
    rw [hk0, hk1, hk2, hk3, hl0, hl1, hl2, hl3]
    simp only [mul_add, mul_sub]
    have ht0 : (25 : ℚ) * (16 * rkummerSymPair45 X Y 0 0 1 1) = 400 * 1 ^ 2 * t1 ^ 2 +
        400 * s1 ^ 2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht1 : (25 : ℚ) * (100 * rkummerSymPair45 X Y 0 0 1 2) = 2500 * 1 ^ 2 * t1 * t2 +
        2500 * s1 * s2 * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht2 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 0 2 3) = 100 * 1 ^ 2 * t2 * (5 * y4) +
        100 * s2 * (5 * x4) * 1 ^ 2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht3 : (25 : ℚ) * (32 * rkummerDiagPair45 X Y 0 1) = 800 * 1 * s1 * 1 * t1 := by
      unfold rkummerDiagPair45; rw [hX0, hX1, hY0, hY1]; ring
    have ht4 : (25 : ℚ) * (100 * rkummerSymPair45 X Y 0 1 0 2) = 2500 * 1 * s1 * 1 * t2 +
        2500 * 1 * s2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht5 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 1 1 3) = 100 * 1 * s1 * t1 * (5 * y4) +
        100 * s1 * (5 * x4) * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht6 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 1 2 2) = 500 * 1 * s1 * t2 ^ 2 +
        500 * s2 ^ 2 * 1 * t1 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht7 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 2 0 3) = 100 * 1 * s2 * 1 * (5 * y4) +
        100 * 1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX2, hX3, hY0, hY2, hY3]; ring
    have ht8 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 2 1 2) = 500 * 1 * s2 * t1 * t2 +
        500 * s1 * s2 * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hY0, hY1, hY2]; ring
    have ht9 : (25 : ℚ) * (8 * rkummerSymPair45 X Y 0 2 1 3) = 40 * 1 * s2 * t1 * (5 * y4) +
        40 * s1 * (5 * x4) * 1 * t2 := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht10 : (25 : ℚ) * (20 * rkummerSymPair45 X Y 0 3 1 1) = 100 * 1 * (5 * x4) * t1 ^ 2 +
        100 * s1 ^ 2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX3, hY0, hY1, hY3]; ring
    have ht11 : (25 : ℚ) * (8 * rkummerSymPair45 X Y 0 3 1 2) = 40 * 1 * (5 * x4) * t1 * t2 +
        40 * s1 * s2 * 1 * (5 * y4) := by
      unfold rkummerSymPair45; rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; ring
    have ht12 : (25 : ℚ) * rkummerSymPair45 X Y 2 2 3 3 = s2 ^ 2 * (5 * y4) ^ 2 +
        (5 * x4) ^ 2 * t2 ^ 2 := by
      unfold rkummerSymPair45; rw [hX2, hX3, hY2, hY3]; ring
    have ht13 : (25 : ℚ) * (2 * rkummerDiagPair45 X Y 2 3) = 2 * s2 * (5 * x4) * t2 * (5 * y4) := by
      unfold rkummerDiagPair45; rw [hX2, hX3, hY2, hY3]; ring
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13]
    abel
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
  intro R U4p U4m k l i j
  have hReq : R = (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 := by
    dsimp only [R]; ring
  have hR_j : (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2 ≠ 0 := by
    rw [← hReq]; exact hR
  have hj := j45_coprime_deg2_biquad_small6 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ hR_j hb1 hb0 hd1 hd0
  set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
  set x4 : ℚ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
  set y4 : ℚ := (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)
  have hk0 : k 0 = 1 := rfl
  have hk1 : k 1 = s₁ := rfl
  have hk2 : k 2 = s₂ := rfl
  have hk3 : k 3 = 5 * x4 := by dsimp only [k, x4]; simp only [Matrix.cons_val]; ring
  have hl0 : l 0 = 1 := rfl
  have hl1 : l 1 = t₁ := rfl
  have hl2 : l 2 = t₂ := rfl
  have hl3 : l 3 = 5 * y4 := by dsimp only [l, y4]; simp only [Matrix.cons_val]; ring
  have hX0 : X 0 = 1 := rfl
  have hX1 : X 1 = s₁ := rfl
  have hX2 : X 2 = s₂ := rfl
  have hX3 : X 3 = x4 := rfl
  have hY0 : Y 0 = 1 := rfl
  have hY1 : Y 1 = t₁ := rfl
  have hY2 : Y 2 = t₂ := rfl
  have hY3 : Y 3 = y4 := rfl
  have hij : U4p i.castSucc * U4m j.castSucc + U4p j.castSucc * U4m i.castSucc =
      50 * R ^ 2 * rkummerBiquad45 i.castSucc j.castSucc X Y := by
    have h0 := hj i j
    rw [← hReq, ← hU4_eq 1 i, ← hU4_eq 1 j, ← hU4_eq (-1) i, ← hU4_eq (-1) j] at h0
    exact h0
  fin_cases i <;> fin_cases j
  · simp only [↓reduceIte]
    have hm : kummerBiquad45 0 0 k l = 25 * rkummerBiquad45 0 0 X Y :=
      hkm11 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 0 0 k l = U4p 0 * U4m 0
    change U4p 0 * U4m 0 + U4p 0 * U4m 0 = 50 * R ^ 2 * rkummerBiquad45 0 0 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte]
    have hm : kummerBiquad45 0 1 k l = 50 * rkummerBiquad45 0 1 X Y :=
      hkm12 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 0 1 k l = U4p 0 * U4m 1 + U4p 1 * U4m 0
    change U4p 0 * U4m 1 + U4p 1 * U4m 0 = 50 * R ^ 2 * rkummerBiquad45 0 1 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    have hm : kummerBiquad45 0 2 k l = 50 * rkummerBiquad45 0 2 X Y :=
      hkm13 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 0 2 k l = U4p 0 * U4m 2 + U4p 2 * U4m 0
    change U4p 0 * U4m 2 + U4p 2 * U4m 0 = 50 * R ^ 2 * rkummerBiquad45 0 2 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.mk_one, Fin.zero_eta, one_ne_zero, ↓reduceIte]
    have hm : kummerBiquad45 1 0 k l = 50 * rkummerBiquad45 1 0 X Y :=
      hkm12 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 1 0 k l = U4p 1 * U4m 0 + U4p 0 * U4m 1
    change U4p 1 * U4m 0 + U4p 0 * U4m 1 = 50 * R ^ 2 * rkummerBiquad45 1 0 X Y at hij
    rw [hm]; linarith
  · simp only [↓reduceIte]
    have hm : kummerBiquad45 1 1 k l = 25 * rkummerBiquad45 1 1 X Y :=
      hkm22 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 1 1 k l = U4p 1 * U4m 1
    change U4p 1 * U4m 1 + U4p 1 * U4m 1 = 50 * R ^ 2 * rkummerBiquad45 1 1 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    have hm : kummerBiquad45 1 2 k l = 50 * rkummerBiquad45 1 2 X Y :=
      hkm23 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 1 2 k l = U4p 1 * U4m 2 + U4p 2 * U4m 1
    change U4p 1 * U4m 2 + U4p 2 * U4m 1 = 50 * R ^ 2 * rkummerBiquad45 1 2 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
    have hm : kummerBiquad45 2 0 k l = 50 * rkummerBiquad45 2 0 X Y :=
      hkm13 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 2 0 k l = U4p 2 * U4m 0 + U4p 0 * U4m 2
    change U4p 2 * U4m 0 + U4p 0 * U4m 2 = 50 * R ^ 2 * rkummerBiquad45 2 0 X Y at hij
    rw [hm]; linarith
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    have hm : kummerBiquad45 2 1 k l = 50 * rkummerBiquad45 2 1 X Y :=
      hkm23 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 2 1 k l = U4p 2 * U4m 1 + U4p 1 * U4m 2
    change U4p 2 * U4m 1 + U4p 1 * U4m 2 = 50 * R ^ 2 * rkummerBiquad45 2 1 X Y at hij
    rw [hm]; linarith
  · simp only [↓reduceIte]
    have hm : kummerBiquad45 2 2 k l = 25 * rkummerBiquad45 2 2 X Y :=
      hkm33 x4 y4 s₁ s₂ t₁ t₂ k l X Y hk0 hk1 hk2 hk3 hl0 hl1 hl2 hl3 hX0 hX1 hX2 hX3 hY0 hY1 hY2
        hY3
    change R ^ 2 * kummerBiquad45 2 2 k l = U4p 2 * U4m 2
    change U4p 2 * U4m 2 + U4p 2 * U4m 2 = 50 * R ^ 2 * rkummerBiquad45 2 2 X Y at hij
    rw [hm]; linarith

end SingmastersConjecture
