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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

/-!
# Kummer Biquadratic `(1, 1, 1, 5)` Scaling Bridge (Pillar 5)

Proves `kummer45_biquad_scale_bridge`: the 4-part scaling, quartic, `(2, 2)`-homogeneity, and
symmetry bridge between `kummerBiquad45` and `rkummerBiquad45`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Scaling, quartic, homogeneity, and symmetry bridge for `kummerBiquad45`. -/
theorem kummer45_biquad_scale_bridge :
    let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
    let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
    (∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      kummerBiquad45 i j (S X) (S Y) =
        (if i = j then 25 else 50) * (wsc i * wsc j) * rkummerBiquad45 i j X Y) ∧
    (∀ (X : Fin 4 → ℚ), kummerQuartic45 (S X) = 25 * rkummerQuarticR45 X) ∧
    (∀ (i j : Fin 4) (c₁ c₂ : ℚ) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j (fun t => c₁ * k t) (fun t => c₂ * l t) =
        c₁ ^ 2 * c₂ ^ 2 * kummerBiquad45 i j k l) ∧
    (∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j l k = kummerBiquad45 i j k l) :=
  by
  let wsc : Fin 4 → ℚ := ![1, 1, 1, 5]
  let S : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v i => wsc i * v i
  have hS_biquad : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      kummerBiquad45 i j (S X) (S Y) =
        (if i = j then 25 else 50) * (wsc i * wsc j) * rkummerBiquad45 i j X Y := by
    intro i j X Y
    have hX0 : S X 0 = X 0 := one_mul _
    have hX1 : S X 1 = X 1 := one_mul _
    have hX2 : S X 2 = X 2 := one_mul _
    have hX3 : S X 3 = 5 * X 3 := rfl
    have hY0 : S Y 0 = Y 0 := one_mul _
    have hY1 : S Y 1 = Y 1 := one_mul _
    have hY2 : S Y 2 = Y 2 := one_mul _
    have hY3 : S Y 3 = 5 * Y 3 := rfl
    have h11 : kummerM11_45 (S X) (S Y) = 25 * rkummerB11_45 X Y := by
      dsimp only [kummerM11_45, rkummerB11_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h12 : kummerM12_45 (S X) (S Y) = 50 * rkummerB12_45 X Y := by
      dsimp only [kummerM12_45, rkummerB12_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h13 : kummerM13_45 (S X) (S Y) = 50 * rkummerB13_45 X Y := by
      dsimp only [kummerM13_45, rkummerB13_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h14 : kummerM14_45 (S X) (S Y) = 250 * rkummerB14_45 X Y := by
      dsimp only [kummerM14_45, rkummerB14_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h22 : kummerM22_45 (S X) (S Y) = 25 * rkummerB22_45 X Y := by
      dsimp only [kummerM22_45, rkummerB22_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h23 : kummerM23_45 (S X) (S Y) = 50 * rkummerB23_45 X Y := by
      dsimp only [kummerM23_45, rkummerB23_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h24 : kummerM24_45 (S X) (S Y) = 250 * rkummerB24_45 X Y := by
      dsimp only [kummerM24_45, rkummerB24_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h33 : kummerM33_45 (S X) (S Y) = 25 * rkummerB33_45 X Y := by
      dsimp only [kummerM33_45, rkummerB33_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h34 : kummerM34_45 (S X) (S Y) = 250 * rkummerB34_45 X Y := by
      dsimp only [kummerM34_45, rkummerB34_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    have h44 : kummerM44_45 (S X) (S Y) = 625 * rkummerB44_45 X Y := by
      dsimp only [kummerM44_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45]
      rw [hX0, hX1, hX2, hX3, hY0, hY1, hY2, hY3]; grind
    fin_cases i <;> fin_cases j <;> dsimp only [kummerBiquad45, rkummerBiquad45, wsc]
    · rw [h11]; change 25 * rkummerB11_45 X Y = 25 * (1 * 1) * rkummerB11_45 X Y; ring
    · rw [h12]; change 50 * rkummerB12_45 X Y = 50 * (1 * 1) * rkummerB12_45 X Y; ring
    · rw [h13]; change 50 * rkummerB13_45 X Y = 50 * (1 * 1) * rkummerB13_45 X Y; ring
    · rw [h14]; change 250 * rkummerB14_45 X Y = 50 * (1 * 5) * rkummerB14_45 X Y; ring
    · rw [h12]; change 50 * rkummerB12_45 X Y = 50 * (1 * 1) * rkummerB12_45 X Y; ring
    · rw [h22]; change 25 * rkummerB22_45 X Y = 25 * (1 * 1) * rkummerB22_45 X Y; ring
    · rw [h23]; change 50 * rkummerB23_45 X Y = 50 * (1 * 1) * rkummerB23_45 X Y; ring
    · rw [h24]; change 250 * rkummerB24_45 X Y = 50 * (1 * 5) * rkummerB24_45 X Y; ring
    · rw [h13]; change 50 * rkummerB13_45 X Y = 50 * (1 * 1) * rkummerB13_45 X Y; ring
    · rw [h23]; change 50 * rkummerB23_45 X Y = 50 * (1 * 1) * rkummerB23_45 X Y; ring
    · rw [h33]; change 25 * rkummerB33_45 X Y = 25 * (1 * 1) * rkummerB33_45 X Y; ring
    · rw [h34]; change 250 * rkummerB34_45 X Y = 50 * (1 * 5) * rkummerB34_45 X Y; ring
    · rw [h14]; change 250 * rkummerB14_45 X Y = 50 * (5 * 1) * rkummerB14_45 X Y; ring
    · rw [h24]; change 250 * rkummerB24_45 X Y = 50 * (5 * 1) * rkummerB24_45 X Y; ring
    · rw [h34]; change 250 * rkummerB34_45 X Y = 50 * (5 * 1) * rkummerB34_45 X Y; ring
    · rw [h44]; change 625 * rkummerB44_45 X Y = 25 * (5 * 5) * rkummerB44_45 X Y; ring
  have hS_quartic : ∀ (X : Fin 4 → ℚ), kummerQuartic45 (S X) = 25 * rkummerQuarticR45 X := by
    intro X
    have hX0 : S X 0 = X 0 := one_mul _
    have hX1 : S X 1 = X 1 := one_mul _
    have hX2 : S X 2 = X 2 := one_mul _
    have hX3 : S X 3 = 5 * X 3 := rfl
    dsimp only [kummerQuartic45, rkummerQuarticR45]
    rw [hX0, hX1, hX2, hX3]
    clear hS_biquad
    grind
  have hB_scale : ∀ (i j : Fin 4) (c₁ c₂ : ℚ) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j (fun t => c₁ * k t) (fun t => c₂ * l t) =
        c₁ ^ 2 * c₂ ^ 2 * kummerBiquad45 i j k l := by
    intro i j c₁ c₂ k l
    have hrk_scale : ∀ (X Y : Fin 4 → ℚ),
        rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
          c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := by
      intro X Y
      have hSym : ∀ a b c' d : Fin 4,
          rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c' d =
            (c₁ ^ 2 * c₂ ^ 2) * rkummerSymPair45 X Y a b c' d :=
        fun _ _ _ _ => by dsimp only [rkummerSymPair45]; ring
      have hDiag : ∀ a b : Fin 4,
          rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
            (c₁ ^ 2 * c₂ ^ 2) * rkummerDiagPair45 X Y a b :=
        fun _ _ => by dsimp only [rkummerDiagPair45]; ring
      have hMulS : ∀ (m : ℚ) (a b c' d : Fin 4),
          m * ((c₁ ^ 2 * c₂ ^ 2) * rkummerSymPair45 X Y a b c' d) =
            (c₁ ^ 2 * c₂ ^ 2) * (m * rkummerSymPair45 X Y a b c' d) :=
        fun _ _ _ _ _ => by ring
      have hMulD : ∀ (m : ℚ) (a b : Fin 4),
          m * ((c₁ ^ 2 * c₂ ^ 2) * rkummerDiagPair45 X Y a b) =
            (c₁ ^ 2 * c₂ ^ 2) * (m * rkummerDiagPair45 X Y a b) :=
        fun _ _ _ => by ring
      fin_cases i <;> fin_cases j <;>
        dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
          rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
            rkummerB44_45] <;>
        simp only [hSym, hDiag, hMulS, hMulD, ← mul_add, ← mul_sub]
    let Sinv : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v t => (wsc t)⁻¹ * v t
    have hSSinv : ∀ v : Fin 4 → ℚ, S (Sinv v) = v := by
      intro v; ext t; dsimp only [S, Sinv, wsc]
      fin_cases t
      · change 1 * (1⁻¹ * v 0) = v 0; ring
      · change 1 * (1⁻¹ * v 1) = v 1; ring
      · change 1 * (1⁻¹ * v 2) = v 2; ring
      · change 5 * (5⁻¹ * v 3) = v 3; ring
    have hSc : ∀ (c : ℚ) (v : Fin 4 → ℚ), (fun t => c * v t) = S (fun t => c * Sinv v t) := by
      intro c v; ext t; dsimp only [S, Sinv, wsc]
      fin_cases t
      · change c * v 0 = 1 * (c * (1⁻¹ * v 0)); ring
      · change c * v 1 = 1 * (c * (1⁻¹ * v 1)); ring
      · change c * v 2 = 1 * (c * (1⁻¹ * v 2)); ring
      · change c * v 3 = 5 * (c * (5⁻¹ * v 3)); ring
    rw [hSc c₁ k, hSc c₂ l, hS_biquad, hrk_scale]
    conv_rhs => rw [← hSSinv k, ← hSSinv l, hS_biquad]
    ring
  have p5cs_kummerBiquad45_symm : ∀ (i j : Fin 4) (k l : Fin 4 → ℚ),
      kummerBiquad45 i j l k = kummerBiquad45 i j k l := by
    intro i j k l
    let Sinv : (Fin 4 → ℚ) → (Fin 4 → ℚ) := fun v t => (wsc t)⁻¹ * v t
    have hSSinv : ∀ v : Fin 4 → ℚ, S (Sinv v) = v := by
      intro v; ext t; dsimp only [S, Sinv, wsc]
      fin_cases t
      · change 1 * (1⁻¹ * v 0) = v 0; ring
      · change 1 * (1⁻¹ * v 1) = v 1; ring
      · change 1 * (1⁻¹ * v 2) = v 2; ring
      · change 5 * (5⁻¹ * v 3) = v 3; ring
    have hrk_symm : ∀ (X Y : Fin 4 → ℚ), rkummerBiquad45 i j Y X = rkummerBiquad45 i j X Y := by
      intro X Y
      have hSym : ∀ a b c' d : Fin 4, rkummerSymPair45 Y X a b c' d =
          rkummerSymPair45 X Y a b c' d :=
        fun _ _ _ _ => by dsimp only [rkummerSymPair45]; ring
      have hDiag : ∀ a b : Fin 4, rkummerDiagPair45 Y X a b = rkummerDiagPair45 X Y a b :=
        fun _ _ => by dsimp only [rkummerDiagPair45]; ring
      fin_cases i <;> fin_cases j <;>
        dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
          rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45,
            rkummerB44_45] <;>
        simp only [hSym, hDiag]
    rw [← hSSinv l, ← hSSinv k, hS_biquad, hrk_symm, ← hS_biquad]
  exact ⟨hS_biquad, hS_quartic, hB_scale, p5cs_kummerBiquad45_symm⟩

end SingmastersConjecture
