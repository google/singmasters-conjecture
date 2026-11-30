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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_biquad_deg2_deg1_shared_double_algebra (a₁ b₁ : Polynomial ℚ) (hred1 :
  IsReducedMumford45 a₁ b₁) (hdeg1 : a₁.natDegree = 2)
    (v y₂ : ℚ) (hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v) (hy2_ne : y₂ ≠ 0)
    (ha1 : a₁ = (Polynomial.X - Polynomial.C v) ^ 2)
    (hb1_v : b₁.eval v = y₂) :
    let F_v := (curvePoly45 ℚ).eval v
    let F_v' := (curvePoly45 ℚ).derivative.eval v
    let F_v'' := (curvePoly45 ℚ).derivative.derivative.eval v
    let d_den := 8 * y₂ ^ 3
    let H_num :=
      Polynomial.C (8 * F_v ^ 2) +
      Polynomial.C (4 * F_v * F_v') * (Polynomial.X - Polynomial.C v) +
      Polynomial.C (2 * F_v * F_v'' - F_v' ^ 2) * (Polynomial.X - Polynomial.C v) ^ 2
    let c₂ := H_num.coeff 2
    let c₁ := H_num.coeff 1
    let c₀ := H_num.coeff 0
    let E₁ := 3 * v
    let E₂ := 3 * v ^ 2
    let E₃ := v ^ 3
    let z : Fin 4 → ℚ :=
      ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
        -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
        5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
    let w : Fin 4 → ℚ := ![0, 1, v, v ^ 2]
    b₁ = Polynomial.C y₂ + Polynomial.C (F_v' / (2 * y₂)) * (Polynomial.X - Polynomial.C v) ∧
    (d_den ≠ 0 ∧
     a₁ * (Polynomial.X - Polynomial.C v) =
       Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
         Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃) ∧
    H_num = Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ ∧
    (a₁ ∣ H_num - Polynomial.C d_den * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_num - Polynomial.C d_den * Polynomial.C y₂ ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) ∧
    ((Polynomial.X - Polynomial.C v) ∣ b₁ - Polynomial.C y₂ ∧
     b₁ %ₘ (Polynomial.X - Polynomial.C v) = Polynomial.C y₂) ∧
    (∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (400 * F_v ^ 2) *
          rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) :=
by
  dsimp only
  have hfin0 : ∀ h : 0 < 4, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have hfin1 : ∀ h : 1 < 4, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have hfin2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have hfin3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  have hvec0 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 0 = v₀ := fun _ _ _ _ => rfl
  have hvec1 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 1 = v₁ := fun _ _ _ _ => rfl
  have hvec2 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 2 = v₂ := fun _ _ _ _ => rfl
  have hvec3 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 3 = v₃ := fun _ _ _ _ => rfl
  have halg : ∀ (Fv x4 z0 z1 z2 z3 : ℚ),
      Fv = 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5) →
      20 * Fv * x4 = 25 * (v ^ 8 + 10 * v ^ 6 - 31 * v ^ 4 - 120 * v ^ 3 + 40 * v ^ 2 + 200 * v +
        16) →
      z0 = 5 * (64 * Fv ^ 3) →
      z1 = (25 * (15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 + 200 * v ^ 3 - 120 * v ^ 2 - 300 * v -
        16)) ^ 2 -
        5 * (64 * Fv ^ 3) * (3 * v) →
      z2 = -25 * (64 * Fv ^ 3) -
        2 * (25 * (15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 + 200 * v ^ 3 - 120 * v ^ 2 - 300 * v -
          16)) *
            (25 * (-10 * v ^ 9 + 60 * v ^ 7 + 6 * v ^ 5 - 300 * v ^ 4 - 80 * v ^ 3 + 300 * v ^ 2 +
              96 * v + 80)) -
        (3 * v) * z1 - 5 * (64 * Fv ^ 3) * (3 * v ^ 2) →
      z3 = 5 * (3 * v) * (3 * v ^ 2) * (64 * Fv ^ 3) -
        (3 * v ^ 2) * (25 * (15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 +
          200 * v ^ 3 - 120 * v ^ 2 - 300 * v - 16)) ^ 2 +
        (25 * (-10 * v ^ 9 + 60 * v ^ 7 + 6 * v ^ 5 - 300 * v ^ 4 - 80 * v ^ 3 + 300 * v ^ 2 +
          96 * v + 80)) ^ 2 →
      ∀ i j : Fin 4,
        ![z0, z1, z2, z3] i * ![0, 1, v, v ^ 2] j + ![z0, z1, z2, z3] j * ![0, 1, v, v ^ 2] i =
          2 * (400 * Fv ^ 2) * rkummerBiquad45 i j ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] := by
    intro Fv x4 z0 z1 z2 z3 hFv hx4 hz0e hz1e hz2e hz3e
    let f : ℚ := v ^ 5 - 5 * v ^ 3 + 4 * v + 5
    let c2_5 : ℚ := 15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 + 200 * v ^ 3 - 120 * v ^ 2 - 300 * v -
        16
    let c1_5 : ℚ := -10 * v ^ 9 + 60 * v ^ 7 + 6 * v ^ 5 - 300 * v ^ 4 - 80 * v ^ 3 + 300 * v ^ 2 +
        96 * v + 80
    let k4_5 : ℚ := v ^ 8 + 10 * v ^ 6 - 31 * v ^ 4 - 120 * v ^ 3 + 40 * v ^ 2 + 200 * v + 16
    have hK_zero : rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] = 0 := by
      have hlin : 25 * rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] = 25 * k4_5 - 20 * Fv * x4 := by
        rw [hFv]; dsimp only [rkummerQuarticR45, k4_5]; simp only [hvec0, hvec1, hvec2, hvec3]; ring
      have h25 : 25 * rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] = 0 := by rw [hlin, hx4, sub_self]
      linarith only [h25]
    have hB00 : rkummerB11_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] = 0 := by
      dsimp only [rkummerB11_45, rkummerSymPair45, rkummerDiagPair45]; simp only [hvec0, hvec1,
        hvec2, hvec3]; ring
    have hB01 : 5 * rkummerB12_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] = 2 * Fv := by
      rw [hFv]; dsimp only [rkummerB12_45, rkummerSymPair45, rkummerDiagPair45]; simp only [hvec0,
          hvec1, hvec2, hvec3]; ring
    have hB02 : rkummerB13_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        v * rkummerB12_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] := by
      dsimp only [rkummerB12_45, rkummerB13_45, rkummerSymPair45,
        rkummerDiagPair45]; simp only [hvec0, hvec1, hvec2, hvec3]; ring
    have hB03 : rkummerB14_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        v ^ 2 * rkummerB12_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] := by
      dsimp only [rkummerB12_45, rkummerB14_45, rkummerSymPair45,
        rkummerDiagPair45]; simp only [hvec0, hvec1, hvec2, hvec3]; ring
    have hB11_val : rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        4 * v ^ 6 + 20 * v ^ 4 - 8 * v ^ 3 * x4 - 23 * v ^ 2 + 10 * v * x4 - 60 * v + x4 ^ 2 := by
      dsimp only [rkummerB22_45, rkummerSymPair45, rkummerDiagPair45]; simp only [hvec0, hvec1,
        hvec2, hvec3]; ring
    have hB12_val : rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        2 * v ^ 7 + 5 * v ^ 5 - 3 * v ^ 4 * x4 + 8 * v ^ 3 - 5 * v ^ 2 * x4 + 30 * v ^ 2 +
          v * x4 ^ 2 - 20 * v + 4 * x4 - 50 := by
      dsimp only [rkummerB23_45, rkummerSymPair45, rkummerDiagPair45]; simp only [hvec0, hvec1,
        hvec2, hvec3]; ring
    have hB13_val : rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        -10 * v ^ 6 + 4 * v ^ 5 * x4 + 39 * v ^ 4 - 30 * v ^ 3 * x4 + 120 * v ^ 3 +
          v ^ 2 * x4 ^ 2 - 40 * v ^ 2 + 16 * v * x4 - 100 * v + 10 * x4 := by
      dsimp only [rkummerB24_45, rkummerSymPair45, rkummerDiagPair45]; simp only [hvec0, hvec1,
        hvec2, hvec3]; ring
    have hrel22 : rkummerB33_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        v * (2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] - v * rkummerB22_45 ![1,
          2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) := by
      have h : v * (2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
          v ^ 2] - v * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) -
          rkummerB33_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
            -rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] := by
        dsimp only [rkummerB22_45, rkummerB23_45, rkummerB33_45, rkummerQuarticR45,
          rkummerSymPair45, rkummerDiagPair45]
        simp only [hvec0, hvec1, hvec2, hvec3]; ring
      rw [hK_zero, neg_zero] at h; linear_combination -h
    have hrel23 : 2 * rkummerB34_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        v * (2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] -
          v ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) +
        v ^ 2 * (2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
          v ^ 2] - v * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) := by
      have h : v * (2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
          v ^ 2] - v ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) +
          v ^ 2 * (2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
            v ^ 2] - v * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) -
          2 * rkummerB34_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
            -4 * v * rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] := by
        dsimp only [rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB34_45, rkummerQuarticR45,
          rkummerSymPair45, rkummerDiagPair45]
        simp only [hvec0, hvec1, hvec2, hvec3]; ring
      rw [hK_zero, mul_zero] at h; linear_combination -h
    have hrel33 : rkummerB44_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
        v ^ 2 * (2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
          v ^ 2] - v ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) := by
      have h : v ^ 2 * (2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
          v ^ 2] - v ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2]) -
          rkummerB44_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
            -4 * v ^ 2 * rkummerQuarticR45 ![1, 2 * v, v ^ 2, x4] := by
        dsimp only [rkummerB22_45, rkummerB24_45, rkummerB44_45, rkummerQuarticR45,
          rkummerSymPair45, rkummerDiagPair45]
        simp only [hvec0, hvec1, hvec2, hvec3]; ring
      rw [hK_zero, mul_zero] at h; linear_combination -h
    have h400_x4 : 400 * Fv ^ 2 * x4 = 20 * Fv * (25 * k4_5) := by
      calc 400 * Fv ^ 2 * x4 = 20 * Fv * (20 * Fv * x4) := by ring
        _ = 20 * Fv * (25 * k4_5) := by rw [hx4]
    have h400_x4sq : 400 * Fv ^ 2 * x4 ^ 2 = (25 * k4_5) ^ 2 := by
      calc 400 * Fv ^ 2 * x4 ^ 2 = (20 * Fv * x4) ^ 2 := by ring
        _ = (25 * k4_5) ^ 2 := by rw [hx4]
    have hz1_core : c2_5 ^ 2 - 192 * v * f ^ 3 =
        (4 * v ^ 6 + 20 * v ^ 4 - 23 * v ^ 2 - 60 * v) * (16 * f ^ 2) +
          (-8 * v ^ 3 + 10 * v) * (4 * f * k4_5) + k4_5 ^ 2 := by
      dsimp only [c2_5, k4_5, f]; ring
    have hz12_core :
        v * (c2_5 ^ 2 - 192 * v * f ^ 3) +
          (-320 * f ^ 3 - 2 * c2_5 * c1_5 - 3 * v * (c2_5 ^ 2 - 192 * v * f ^ 3) -
            192 * v ^ 2 * f ^ 3) =
        2 * ((2 * v ^ 7 + 5 * v ^ 5 + 8 * v ^ 3 + 30 * v ^ 2 - 20 * v - 50) * (16 * f ^ 2) +
          (-3 * v ^ 4 - 5 * v ^ 2 + 4) * (4 * f * k4_5) + v * k4_5 ^ 2) := by
      dsimp only [c2_5, c1_5, k4_5, f]; ring
    have hz13_core :
        v ^ 2 * (c2_5 ^ 2 - 192 * v * f ^ 3) +
          (576 * v ^ 3 * f ^ 3 - 3 * v ^ 2 * c2_5 ^ 2 + c1_5 ^ 2) =
        2 * ((-10 * v ^ 6 + 39 * v ^ 4 + 120 * v ^ 3 - 40 * v ^ 2 - 100 * v) * (16 * f ^ 2) +
          (4 * v ^ 5 - 30 * v ^ 3 + 16 * v + 10) * (4 * f * k4_5) + v ^ 2 * k4_5 ^ 2) := by
      dsimp only [c2_5, c1_5, k4_5, f]; ring
    have hz0 : z0 = 800 * Fv ^ 2 * rkummerB12_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] := by
      rw [hz0e]; linear_combination -160 * Fv ^ 2 * hB01
    have hz1 : z1 = 400 * Fv ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] := by
      have hB : 400 * Fv ^ 2 * rkummerB22_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
          (4 * v ^ 6 + 20 * v ^ 4 - 23 * v ^ 2 - 60 * v) * (400 * Fv ^ 2) +
            (-8 * v ^ 3 + 10 * v) * (400 * Fv ^ 2 * x4) + (400 * Fv ^ 2 * x4 ^ 2) := by
        rw [hB11_val]; ring
      rw [hz1e, hB, h400_x4, h400_x4sq, hFv]
      linear_combination 625 * hz1_core
    have hz12 : v * z1 + z2 = 800 * Fv ^ 2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
        v ^ 2] := by
      have hB : 800 * Fv ^ 2 * rkummerB23_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
          2 * ((2 * v ^ 7 + 5 * v ^ 5 + 8 * v ^ 3 + 30 * v ^ 2 - 20 * v - 50) * (400 * Fv ^ 2) +
            (-3 * v ^ 4 - 5 * v ^ 2 + 4) * (400 * Fv ^ 2 * x4) + v * (400 * Fv ^ 2 * x4 ^ 2)) := by
        rw [hB12_val]; ring
      rw [hz2e, hz1e, hB, h400_x4, h400_x4sq, hFv]
      linear_combination 625 * hz12_core
    have hz13 : v ^ 2 * z1 + z3 = 800 * Fv ^ 2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v,
        v ^ 2] := by
      have hB : 800 * Fv ^ 2 * rkummerB24_45 ![1, 2 * v, v ^ 2, x4] ![0, 1, v, v ^ 2] =
          2 * ((-10 * v ^ 6 + 39 * v ^ 4 + 120 * v ^ 3 - 40 * v ^ 2 - 100 * v) * (400 * Fv ^ 2) +
            (4 * v ^ 5 - 30 * v ^ 3 + 16 * v + 10) * (400 * Fv ^ 2 * x4) +
              v ^ 2 * (400 * Fv ^ 2 * x4 ^ 2)) := by
        rw [hB13_val]; ring
      rw [hz3e, hz1e, hB, h400_x4, h400_x4sq, hFv]
      linear_combination 625 * hz13_core
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [hfin0, hfin1, hfin2, hfin3, rkummerBiquad45, hvec0, hvec1, hvec2, hvec3]
    · linear_combination -800 * Fv ^ 2 * hB00
    · linear_combination hz0
    · linear_combination v * hz0 - 800 * Fv ^ 2 * hB02
    · linear_combination v ^ 2 * hz0 - 800 * Fv ^ 2 * hB03
    · linear_combination hz0
    · linear_combination 2 * hz1
    · linear_combination hz12
    · linear_combination hz13
    · linear_combination v * hz0 - 800 * Fv ^ 2 * hB02
    · linear_combination hz12
    · linear_combination 2 * v * hz12 - 2 * v ^ 2 * hz1 - 800 * Fv ^ 2 * hrel22
    · linear_combination v ^ 2 * hz12 + v * hz13 - 2 * v ^ 3 * hz1 - 400 * Fv ^ 2 * hrel23
    · linear_combination v ^ 2 * hz0 - 800 * Fv ^ 2 * hB03
    · linear_combination hz13
    · linear_combination v ^ 2 * hz12 + v * hz13 - 2 * v ^ 3 * hz1 - 400 * Fv ^ 2 * hrel23
    · linear_combination 2 * v ^ 2 * hz13 - 2 * v ^ 4 * hz1 - 800 * Fv ^ 2 * hrel33
  set F_v : ℚ := (curvePoly45 ℚ).eval v
  set F_v' : ℚ := (curvePoly45 ℚ).derivative.eval v
  set F_v'' : ℚ := (curvePoly45 ℚ).derivative.derivative.eval v
  set d_den : ℚ := 8 * y₂ ^ 3
  set T : Polynomial ℚ := Polynomial.X - Polynomial.C v
  set H_num : Polynomial ℚ :=
    Polynomial.C (8 * F_v ^ 2) +
    Polynomial.C (4 * F_v * F_v') * T +
    Polynomial.C (2 * F_v * F_v'' - F_v' ^ 2) * T ^ 2
  set c₂ : ℚ := H_num.coeff 2
  set c₁ : ℚ := H_num.coeff 1
  set c₀ : ℚ := H_num.coeff 0
  set E₁ : ℚ := 3 * v
  set E₂ : ℚ := 3 * v ^ 2
  set E₃ : ℚ := v ^ 3
  set z : Fin 4 → ℚ :=
    ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
      -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
      5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
  set w : Fin 4 → ℚ := ![0, 1, v, v ^ 2]
  have hF_eq : curvePoly45 ℚ =
      5 * Polynomial.X ^ 5 - 25 * Polynomial.X ^ 3 + 20 * Polynomial.X + 25 := by
    simp only [curvePoly45, polyF45]; ring
  have hFp_eq : (curvePoly45 ℚ).derivative =
      25 * Polynomial.X ^ 4 - 75 * Polynomial.X ^ 2 + 20 := by
    rw [hF_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_ofNat,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hFpp_eq : (curvePoly45 ℚ).derivative.derivative =
      100 * Polynomial.X ^ 3 - 150 * Polynomial.X := by
    rw [hFp_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_ofNat,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hFv_val : F_v = 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5) := by
    dsimp only [F_v]; rw [hF_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    ring
  have hFvp_val : F_v' = 25 * v ^ 4 - 75 * v ^ 2 + 20 := by
    dsimp only [F_v']; rw [hFp_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
  have hFvpp_val : F_v'' = 100 * v ^ 3 - 150 * v := by
    dsimp only [F_v'']; rw [hFpp_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
  have h2y2_ne : 2 * y₂ ≠ 0 := mul_ne_zero (by norm_num) hy2_ne
  have hFv_ne : F_v ≠ 0 := by rw [← hy2]; exact pow_ne_zero 2 hy2_ne
  have hd_ne : d_den ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy2_ne)
  have hd_sq : d_den ^ 2 = 64 * F_v ^ 3 := by
    dsimp only [d_den]
    calc (8 * y₂ ^ 3) ^ 2 = 64 * (y₂ ^ 2) ^ 3 := by ring
      _ = 64 * F_v ^ 3 := by rw [hy2]
  have hd_y2 : d_den * y₂ = 8 * F_v ^ 2 := by
    dsimp only [d_den]
    calc 8 * y₂ ^ 3 * y₂ = 8 * (y₂ ^ 2) ^ 2 := by ring
      _ = 8 * F_v ^ 2 := by rw [hy2]
  have hFvpp_half : F_v'' / 2 = 50 * v ^ 3 - 75 * v := by
    rw [hFvpp_val]; ring
  have hF_taylor : curvePoly45 ℚ =
      Polynomial.C F_v + Polynomial.C F_v' * T + Polynomial.C (F_v'' / 2) * T ^ 2 +
      Polynomial.C (50 * v ^ 2 - 25) * T ^ 3 + Polynomial.C (25 * v) * T ^ 4 + 5 * T ^ 5 := by
    rw [hF_eq, hFv_val, hFvp_val, hFvpp_half]
    dsimp only [T]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  set s : ℚ := F_v' / (2 * y₂)
  set H : Polynomial ℚ := Polynomial.C y₂ + Polynomial.C s * T
  have hs_mul : 2 * y₂ * s = F_v' := by
    dsimp only [s]; field_simp [hy2_ne]
  have hH_sq : H ^ 2 =
      Polynomial.C F_v + Polynomial.C F_v' * T + Polynomial.C (s ^ 2) * T ^ 2 := by
    dsimp only [H]
    calc (Polynomial.C y₂ + Polynomial.C s * T) ^ 2
        = Polynomial.C (y₂ ^ 2) + Polynomial.C (2 * y₂ * s) * T + Polynomial.C (s ^ 2) * T ^ 2 := by
          simp only [Polynomial.C_mul, Polynomial.C_pow, map_ofNat]; ring
      _ = Polynomial.C F_v + Polynomial.C F_v' * T + Polynomial.C (s ^ 2) * T ^ 2 := by
          rw [hy2, hs_mul]
  have hFH_dvd : a₁ ∣ curvePoly45 ℚ - H ^ 2 := by
    refine ⟨Polynomial.C (F_v'' / 2 - s ^ 2) + Polynomial.C (50 * v ^ 2 - 25) * T +
        Polynomial.C (25 * v) * T ^ 2 + 5 * T ^ 3, ?_⟩
    rw [hF_taylor, hH_sq, ha1]
    dsimp only [T]
    simp only [Polynomial.C_sub]
    ring
  have ha1_dvd_prod : a₁ ∣ (H - b₁) * (H + b₁) := by
    have hsub : a₁ ∣ (curvePoly45 ℚ - b₁ ^ 2) - (curvePoly45 ℚ - H ^ 2) :=
      dvd_sub hred1.2.2.2 hFH_dvd
    have heq : (curvePoly45 ℚ - b₁ ^ 2) - (curvePoly45 ℚ - H ^ 2) = (H - b₁) * (H + b₁) := by
      ring
    rwa [heq] at hsub
  have hcop_T : IsCoprime T (H + b₁) := by
    have hroot : (H + b₁ - Polynomial.C (2 * y₂)).IsRoot v := by
      rw [Polynomial.IsRoot.def]
      simp only [H, T, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero, add_zero, hb1_v]
      ring
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨R, hR⟩
    refine ⟨-Polynomial.C (2 * y₂)⁻¹ * R, Polynomial.C (2 * y₂)⁻¹, ?_⟩
    have hsum : H + b₁ = Polynomial.C (2 * y₂) + T * R := eq_add_of_sub_eq' hR
    have hinv : Polynomial.C (2 * y₂)⁻¹ * Polynomial.C (2 * y₂) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ h2y2_ne, map_one]
    calc (-Polynomial.C (2 * y₂)⁻¹ * R) * T + Polynomial.C (2 * y₂)⁻¹ * (H + b₁)
        = (-Polynomial.C (2 * y₂)⁻¹ * R) * T +
            Polynomial.C (2 * y₂)⁻¹ * (Polynomial.C (2 * y₂) + T * R) := by rw [hsum]
      _ = Polynomial.C (2 * y₂)⁻¹ * Polynomial.C (2 * y₂) := by ring
      _ = 1 := hinv
  have hcop_a1 : IsCoprime a₁ (H + b₁) := by
    rw [ha1]
    exact hcop_T.pow_left
  have ha1_dvd_sub : a₁ ∣ H - b₁ := hcop_a1.dvd_of_dvd_mul_right ha1_dvd_prod
  have hH_deg : H.degree ≤ (1 : ℕ) := by
    refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
    · calc (Polynomial.C s * T).degree
          ≤ (Polynomial.C s).degree + T.degree := Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C])
        _ = (1 : ℕ) := rfl
  have ha1_deg : a₁.degree = (2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hred1.1.ne_zero, hdeg1]
  have hH_lt : H.degree < a₁.degree :=
    lt_of_le_of_lt hH_deg (by rw [ha1_deg]; exact WithBot.coe_lt_coe.mpr (by decide))
  have hsub_lt : (H - b₁).degree < a₁.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le H b₁) (max_lt hH_lt hred1.2.2.1)
  have hb1 : b₁ = H :=
    (sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt ha1_dvd_sub hsub_lt)).symm
  have ha1_cub : a₁ * T =
      Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ := by
    rw [ha1]
    dsimp only [T, E₁, E₂, E₃]
    simp only [Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hb1_dvd : T ∣ b₁ - Polynomial.C y₂ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
      hb1_v, sub_self]
  have hb1_mod : b₁ %ₘ T = Polynomial.C y₂ := by
    dsimp only [T]
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hb1_v]
  let C₂ : ℚ := 2 * F_v * F_v'' - F_v' ^ 2
  let C₁ : ℚ := 4 * F_v * F_v' - 2 * v * C₂
  let C₀ : ℚ := 8 * F_v ^ 2 - 4 * v * F_v * F_v' + v ^ 2 * C₂
  have hHnum_exp : H_num =
      Polynomial.C C₂ * Polynomial.X ^ 2 + Polynomial.C C₁ * Polynomial.X + Polynomial.C C₀ := by
    dsimp only [H_num, T, C₂, C₁, C₀]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have hc2 : c₂ = C₂ := by
    change H_num.coeff 2 = C₂
    rw [hHnum_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : c₁ = C₁ := by
    change H_num.coeff 1 = C₁
    rw [hHnum_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc0 : c₀ = C₀ := by
    change H_num.coeff 0 = C₀
    rw [hHnum_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hHnum_canon : H_num =
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    rw [hc2, hc1, hc0]; exact hHnum_exp
  have hd_s : d_den * s = 4 * F_v * F_v' := by
    dsimp only [d_den, s]
    field_simp [hy2_ne]
    rw [← hy2]
    ring
  have hHnum_dvd1 : a₁ ∣ H_num - Polynomial.C d_den * b₁ := by
    refine ⟨Polynomial.C c₂, ?_⟩
    rw [hb1, ha1, hc2]
    dsimp only [H_num, H, C₂, T]
    have hmul_b1 : Polynomial.C d_den * (Polynomial.C y₂ + Polynomial.C s * (Polynomial.X -
        Polynomial.C v)) =
        Polynomial.C (d_den * y₂) + Polynomial.C (d_den * s) * (Polynomial.X - Polynomial.C v) := by
      simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]
    rw [hmul_b1, hd_y2, hd_s]
    ring
  have hHnum_dvd2 : T ∣ H_num - Polynomial.C d_den * Polynomial.C y₂ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [H_num, T, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [hd_y2, sub_self]
  have hHnum_dvd3 : a₁ * T ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
    refine ⟨Polynomial.C (64 * F_v ^ 3) *
        (Polynomial.C (50 * v ^ 2 - 25) + Polynomial.C (25 * v) * T + 5 * T ^ 2) -
        Polynomial.C (8 * F_v * F_v' * c₂) - Polynomial.C (c₂ ^ 2) * T, ?_⟩
    rw [hd_sq, hF_taylor, ha1, hc2]
    have h64_half : Polynomial.C (64 * F_v ^ 3) * Polynomial.C (F_v'' / 2) =
        Polynomial.C (32 * F_v ^ 3 * F_v'') := by
      rw [← Polynomial.C_mul]
      congr 1
      ring
    have hC_half : Polynomial.C (64 * F_v ^ 3) * (Polynomial.C F_v + Polynomial.C F_v' * T +
        Polynomial.C (F_v'' / 2) * T ^ 2 + Polynomial.C (50 * v ^ 2 - 25) * T ^ 3 +
        Polynomial.C (25 * v) * T ^ 4 + 5 * T ^ 5) =
        Polynomial.C (64 * F_v ^ 4) + Polynomial.C (64 * F_v ^ 3 * F_v') * T +
        Polynomial.C (32 * F_v ^ 3 * F_v'') * T ^ 2 +
        T ^ 3 * (Polynomial.C (64 * F_v ^ 3) * (Polynomial.C (50 * v ^ 2 - 25) +
          Polynomial.C (25 * v) * T + 5 * T ^ 2)) := by
      have h1 : Polynomial.C (64 * F_v ^ 3) * Polynomial.C F_v = Polynomial.C (64 * F_v ^ 4) := by
        rw [← Polynomial.C_mul]; congr 1; ring
      have h2 : Polynomial.C (64 * F_v ^ 3) * Polynomial.C F_v' =
          Polynomial.C (64 * F_v ^ 3 * F_v') := by
        rw [← Polynomial.C_mul]
      calc Polynomial.C (64 * F_v ^ 3) * (Polynomial.C F_v + Polynomial.C F_v' * T +
            Polynomial.C (F_v'' / 2) * T ^ 2 + Polynomial.C (50 * v ^ 2 - 25) * T ^ 3 +
            Polynomial.C (25 * v) * T ^ 4 + 5 * T ^ 5)
          = Polynomial.C (64 * F_v ^ 3) * Polynomial.C F_v +
            (Polynomial.C (64 * F_v ^ 3) * Polynomial.C F_v') * T +
            (Polynomial.C (64 * F_v ^ 3) * Polynomial.C (F_v'' / 2)) * T ^ 2 +
            T ^ 3 * (Polynomial.C (64 * F_v ^ 3) * (Polynomial.C (50 * v ^ 2 - 25) +
              Polynomial.C (25 * v) * T + 5 * T ^ 2)) := by ring
        _ = _ := by rw [h1, h2, h64_half]
    rw [hC_half]
    dsimp only [H_num, C₂]
    simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have ha1_exp : a₁ = Polynomial.X ^ 2 - Polynomial.C (2 * v) * Polynomial.X +
      Polynomial.C (v ^ 2) := by
    rw [ha1]
    simp only [Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
    ring
  have ha1_c1 : a₁.coeff 1 = -2 * v := by
    rw [ha1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have ha1_c0 : a₁.coeff 0 = v ^ 2 := by
    rw [ha1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hb1_exp : b₁ = Polynomial.C s * Polynomial.X + Polynomial.C (y₂ - v * s) := by
    rw [hb1]; dsimp only [H, T]
    simp only [Polynomial.C_sub, Polynomial.C_mul]
    ring
  have hb1_c1 : b₁.coeff 1 = s := by
    rw [hb1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  set x₄ : ℚ := (1 / 5 : ℚ) * s ^ 2 - (2 * v) * ((2 * v) ^ 2 - v ^ 2 - 5)
  have hrat : rkummerRat45 a₁ b₁ = ![1, 2 * v, v ^ 2, x₄] := by
    simp only [rkummerRat45, hdeg1, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, ha1_c1, ha1_c0, hb1_c1, show -(-2 * v) = 2 * v by ring]
    rfl
  set K₄ : ℚ := F_v' ^ 2 - 40 * v * (3 * v ^ 2 - 5) * F_v
  have hx4_mul : 20 * F_v * x₄ = K₄ := by
    dsimp only [x₄, s, K₄]
    rw [← hy2]
    field_simp [hy2_ne]
    ring
  let f : ℚ := v ^ 5 - 5 * v ^ 3 + 4 * v + 5
  let c2_5 : ℚ := 15 * v ^ 8 - 110 * v ^ 6 + 195 * v ^ 4 + 200 * v ^ 3 - 120 * v ^ 2 - 300 * v - 16
  let c1_5 : ℚ := -10 * v ^ 9 + 60 * v ^ 7 + 6 * v ^ 5 - 300 * v ^ 4 - 80 * v ^ 3 + 300 * v ^ 2 +
      96 * v + 80
  let k4_5 : ℚ := v ^ 8 + 10 * v ^ 6 - 31 * v ^ 4 - 120 * v ^ 3 + 40 * v ^ 2 + 200 * v + 16
  have hFv_f : F_v = 5 * f := hFv_val
  have hC2_5 : C₂ = 25 * c2_5 := by
    dsimp only [C₂, c2_5]; rw [hFv_val, hFvp_val, hFvpp_val]; ring
  have hC1_5 : C₁ = 25 * c1_5 := by
    dsimp only [C₁]; rw [hC2_5, hFv_val, hFvp_val]; dsimp only [c2_5, c1_5]; ring
  have hK4_5 : K₄ = 25 * k4_5 := by
    dsimp only [K₄, k4_5]; rw [hFv_val, hFvp_val]; ring
  have hbiquad_all : ∀ i j : Fin 4,
      z i * w j + z j * w i = 2 * (400 * F_v ^ 2) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) w := by
    rw [hrat]
    have hz_eq : ∀ k : Fin 4, z k = ![z 0, z 1, z 2, z 3] k := fun k => by fin_cases k <;> rfl
    have hz0e : z 0 = 5 * (64 * F_v ^ 3) := by
      change 5 * d_den ^ 2 = _; rw [hd_sq]
    have hz1e : z 1 = (25 * c2_5) ^ 2 - 5 * (64 * F_v ^ 3) * (3 * v) := by
      change c₂ ^ 2 - 5 * d_den ^ 2 * E₁ = _; rw [hc2, hC2_5, hd_sq]
    have hz2e : z 2 = -25 * (64 * F_v ^ 3) - 2 * (25 * c2_5) * (25 * c1_5) - (3 * v) * z 1 -
        5 * (64 * F_v ^ 3) * (3 * v ^ 2) := by
      change -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) -
          5 * d_den ^ 2 * E₂ = _
      have h1 : c₂ ^ 2 - 5 * d_den ^ 2 * E₁ = z 1 := rfl
      rw [h1, hd_sq, hc2, hc1, hC2_5, hC1_5]
    have hz3e : z 3 = 5 * (3 * v) * (3 * v ^ 2) * (64 * F_v ^ 3) - (3 * v ^ 2) * (25 * c2_5) ^ 2 +
        (25 * c1_5) ^ 2 := by
      change 5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2 = _
      rw [hd_sq, hc2, hc1, hC2_5, hC1_5]
    intro i j
    rw [hz_eq i, hz_eq j]
    exact halg F_v x₄ (z 0) (z 1) (z 2) (z 3) hFv_val (hx4_mul.trans hK4_5) hz0e hz1e hz2e hz3e i j
  exact ⟨hb1, ⟨hd_ne, ha1_cub⟩, hHnum_canon, ⟨hHnum_dvd1, hHnum_dvd2, hHnum_dvd3⟩,
    ⟨hb1_dvd, hb1_mod⟩, hbiquad_all⟩

end SingmastersConjecture
