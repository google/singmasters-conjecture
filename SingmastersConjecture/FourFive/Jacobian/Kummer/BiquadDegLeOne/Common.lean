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

public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture

open Polynomial

theorem biquad45_comm_ij (i j : Fin 4) (X Y : Fin 4 → ℚ) :
    rkummerBiquad45 i j X Y = rkummerBiquad45 j i X Y := by
  fin_cases i <;> fin_cases j <;> rfl

theorem biquad45_comm_xy (i j : Fin 4) (X Y : Fin 4 → ℚ) :
    rkummerBiquad45 i j Y X = rkummerBiquad45 i j X Y := by
  have hS : ∀ a b c d, rkummerSymPair45 Y X a b c d = rkummerSymPair45 X Y a b c d :=
    fun _ _ _ _ => by simp only [rkummerSymPair45]; ring
  have hD : ∀ a b, rkummerDiagPair45 Y X a b = rkummerDiagPair45 X Y a b :=
    fun _ _ => by simp only [rkummerDiagPair45]; ring
  fin_cases i <;> fin_cases j <;> simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45,
    rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
    rkummerB34_45, rkummerB44_45, hS, hD]

theorem biquad45_scale (i j : Fin 4) (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ) :
    rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
      c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := by
  have hS : ∀ a b c d, rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c d =
      c₁ ^ 2 * c₂ ^ 2 * rkummerSymPair45 X Y a b c d :=
    fun _ _ _ _ => by simp only [rkummerSymPair45]; ring
  have hD : ∀ a b, rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
      c₁ ^ 2 * c₂ ^ 2 * rkummerDiagPair45 X Y a b :=
    fun _ _ => by simp only [rkummerDiagPair45]; ring
  have hp : ∀ a x : ℚ, c₁ ^ 2 * c₂ ^ 2 * (a * x) = a * (c₁ ^ 2 * c₂ ^ 2 * x) := fun _ _ => by ring
  fin_cases i <;> fin_cases j <;> simp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45,
    rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
    rkummerB34_45, rkummerB44_45, hS, hD, mul_add, mul_sub, hp]

theorem biquad45_symm_zw {X Y z w : Fin 4 → ℚ} {c : ℚ}
    (h : ∀ i j : Fin 4, i ≤ j → z i * w j + z j * w i = c * rkummerBiquad45 i j X Y)
    (i j : Fin 4) : z i * w j + z j * w i = c * rkummerBiquad45 i j X Y :=
  (le_total i j).elim (h i j) fun hji => by rw [add_comm, biquad45_comm_ij]; exact h j i hji

theorem biquad45_e3 (i j : Fin 4) (X : Fin 4 → ℚ) :
    rkummerBiquad45 i j X ![0, 0, 0, 1] = X i * X j := by
  fin_cases i <;> fin_cases j <;>
    dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
      rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
      rkummerSymPair45, rkummerDiagPair45, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem curvePoly45_eval (t : ℚ) :
    (curvePoly45 ℚ).eval t = 5 * (t ^ 5 - 5 * t ^ 3 + 4 * t + 5) := by
  simp [curvePoly45, polyF45]

private theorem curvePoly45_deriv :
    (curvePoly45 ℚ).derivative = 25 * X ^ 4 - 75 * X ^ 2 + 20 := by
  simp [curvePoly45, polyF45, map_ofNat]; ring

theorem curvePoly45_deriv_eval (t : ℚ) :
    (curvePoly45 ℚ).derivative.eval t = 25 * t ^ 4 - 75 * t ^ 2 + 20 := by
  rw [curvePoly45_deriv]; simp

theorem curvePoly45_deriv2_eval (t : ℚ) :
    (curvePoly45 ℚ).derivative.derivative.eval t = 100 * t ^ 3 - 150 * t := by
  rw [show (curvePoly45 ℚ).derivative.derivative = 100 * X ^ 3 - 150 * X by
    rw [curvePoly45_deriv]; simp [map_ofNat]; ring]; simp

theorem curvePoly45_taylor (v : ℚ) :
    curvePoly45 ℚ = C ((curvePoly45 ℚ).eval v) + C ((curvePoly45 ℚ).derivative.eval v) * (X - C v) +
      C (50 * v ^ 3 - 75 * v) * (X - C v) ^ 2 + C (50 * v ^ 2 - 25) * (X - C v) ^ 3 +
      C (25 * v) * (X - C v) ^ 4 + 5 * (X - C v) ^ 5 := by
  rw [curvePoly45_eval, curvePoly45_deriv_eval]
  simp only [curvePoly45, polyF45, C_add, C_sub, C_mul, C_pow, map_ofNat]; ring

theorem poly_quad_coeffs (a b c : ℚ) :
    (C a * X ^ 2 + C b * X + C c).coeff 2 = a ∧
    (C a * X ^ 2 + C b * X + C c).coeff 1 = b ∧
    (C a * X ^ 2 + C b * X + C c).coeff 0 = c := ⟨by simp, by simp, by simp⟩

theorem poly_monic_deg2_eq {a : Polynomial ℚ} (hm : a.Monic) (hd : a.natDegree = 2) :
    a = X ^ 2 - C (-a.coeff 1) * X + C (a.coeff 0) := by
  ext m; rcases lt_or_ge m 3 with h | h
  · interval_cases m <;> simp [show a.coeff 2 = 1 by simpa [hd] using hm.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [coeff_X_pow, coeff_X, coeff_C, show m ≠ 2 by omega, show (1 : ℕ) ≠ m by omega,
      show m ≠ 0 by omega]

theorem poly_deg_lt2_eq {b : Polynomial ℚ} (hd : b.degree < (2 : ℕ)) :
    b = C (b.coeff 1) * X + C (b.coeff 0) := by
  ext m; rcases lt_or_ge m 2 with h | h
  · interval_cases m <;> simp
  · rw [(degree_lt_iff_coeff_zero b 2).mp hd m h]
    simp [coeff_X, coeff_C, show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]

theorem poly_deg_lt1_eq {b : Polynomial ℚ} (hd : b.degree < (1 : ℕ)) : b = C (b.coeff 0) := by
  ext m; rcases eq_or_ne m 0 with rfl | h
  · simp
  · rw [(degree_lt_iff_coeff_zero b 1).mp hd m (Nat.pos_of_ne_zero h), coeff_C, if_neg h]

theorem isCoprime_X_sub_C {u v : ℚ} (h : u ≠ v) : IsCoprime (X - C v) (X - C u) := by
  refine ⟨C (u - v)⁻¹, -C (u - v)⁻¹, ?_⟩
  rw [show C (u - v)⁻¹ * (X - C v) + -C (u - v)⁻¹ * (X - C u) = C (u - v)⁻¹ * C (u - v) by
    rw [map_sub]; ring, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h), map_one]

theorem rkummerRat45_deg1 (u y : ℚ) : rkummerRat45 (X - C u) (C y) = ![0, 1, u, u ^ 2] := by
  simp [rkummerRat45]

theorem rkummerRat45_deg2 {a b : Polynomial ℚ} (hd : a.natDegree = 2) :
    rkummerRat45 a b = ![1, -a.coeff 1, a.coeff 0,
      (1 / 5 : ℚ) * b.coeff 1 ^ 2 - (-a.coeff 1) * ((-a.coeff 1) ^ 2 - a.coeff 0 - 5)] := by
  rw [rkummerRat45, if_neg (by omega), if_neg (by omega), if_pos hd]

theorem rkummerRat45_quad (s₁ s₂ β₁ β₀ : ℚ) :
    rkummerRat45 (X ^ 2 - C s₁ * X + C s₂) (C β₁ * X + C β₀) =
      ![1, s₁, s₂, (1 / 5 : ℚ) * β₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)] := by
  rw [rkummerRat45_deg2 (by compute_degree!)]; simp

end SingmastersConjecture
