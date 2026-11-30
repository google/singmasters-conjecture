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

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_biquad_deg1_deg1_algebra (u₁ u₂ y₁ y₂ : ℚ) (hne : u₁ ≠ u₂)
    (hy₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval u₁)
    (hy₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval u₂) :
    let a₁ := Polynomial.X - Polynomial.C u₁
    let b₁ := Polynomial.C y₁
    let a₂ := Polynomial.X - Polynomial.C u₂
    let b₂ := Polynomial.C y₂
    let A := a₁ * a₂
    let H_p := Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
      Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    let H_m := Polynomial.C ((y₁ + y₂) / (u₁ - u₂)) * Polynomial.X +
      Polynomial.C ((-u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    (IsReducedMumford45 A H_p ∧ IsReducedMumford45 A H_m) ∧
    (a₁ ∣ H_p - b₁ ∧ a₂ ∣ H_p - b₂ ∧ a₁ ∣ H_m - b₁ ∧ a₂ ∣ H_m - (-b₂)) ∧
    (∀ i j : Fin 4,
      rkummerRat45 A H_p i * rkummerRat45 A H_m j +
      rkummerRat45 A H_p j * rkummerRat45 A H_m i =
        2 * (1 / (u₁ - u₂) ^ 2) *
          rkummerBiquad45 i j (rkummerRat45 a₁ b₁) (rkummerRat45 a₂ b₂)) :=
by
  intro a₁ b₁ a₂ b₂ A H_p H_m
  have hd : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have ha₁_monic : a₁.Monic := Polynomial.monic_X_sub_C u₁
  have ha₂_monic : a₂.Monic := Polynomial.monic_X_sub_C u₂
  have ha₁_ne : a₁ ≠ 0 := Polynomial.X_sub_C_ne_zero u₁
  have ha₂_ne : a₂ ≠ 0 := Polynomial.X_sub_C_ne_zero u₂
  have ha₁_deg : a₁.natDegree = 1 := Polynomial.natDegree_X_sub_C u₁
  have ha₂_deg : a₂.natDegree = 1 := Polynomial.natDegree_X_sub_C u₂
  have hA_monic : A.Monic := ha₁_monic.mul ha₂_monic
  have hA_ne : A ≠ 0 := hA_monic.ne_zero
  have hA_deg : A.natDegree = 2 := by
    change (a₁ * a₂).natDegree = 2
    rw [Polynomial.natDegree_mul ha₁_ne ha₂_ne, ha₁_deg, ha₂_deg]
  have hA_degree : A.degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hA_ne, hA_deg]
  have hdeg_lin : ∀ α β : ℚ,
      (Polynomial.C α * Polynomial.X + Polynomial.C β).degree < ((2 : ℕ) : WithBot ℕ) := by
    intro α β
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    simp [show 1 ≠ m by omega, show m ≠ 0 by omega]
  have hHp_deg : H_p.degree < A.degree := by
    rw [hA_degree]
    exact hdeg_lin _ _
  have hHm_deg : H_m.degree < A.degree := by
    rw [hA_degree]
    exact hdeg_lin _ _
  have ha₁_c0 : a₁.coeff 0 = -u₁ := by simp [a₁]
  have ha₂_c0 : a₂.coeff 0 = -u₂ := by simp [a₂]
  have hA_eq : A = Polynomial.X ^ 2 - Polynomial.C (u₁ + u₂) * Polynomial.X +
      Polynomial.C (u₁ * u₂) := by
    dsimp only [A, a₁, a₂]
    simp only [map_add, map_mul]
    ring
  have hA_c1 : A.coeff 1 = -(u₁ + u₂) := by
    rw [hA_eq]
    simp
  have hA_c0 : A.coeff 0 = u₁ * u₂ := by
    rw [hA_eq]
    simp
  have hHp_c1 : H_p.coeff 1 = (y₁ - y₂) / (u₁ - u₂) := by
    dsimp only [H_p]
    simp
  have hHm_c1 : H_m.coeff 1 = (y₁ + y₂) / (u₁ - u₂) := by
    dsimp only [H_m]
    simp
  have hHp_u1 : H_p.eval u₁ = y₁ := by
    dsimp only [H_p]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hd]
    ring
  have hHp_u2 : H_p.eval u₂ = y₂ := by
    dsimp only [H_p]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hd]
    ring
  have hHm_u1 : H_m.eval u₁ = y₁ := by
    dsimp only [H_m]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hd]
    ring
  have hHm_u2 : H_m.eval u₂ = -y₂ := by
    dsimp only [H_m]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hd]
    ring
  have hdvd_1p : a₁ ∣ H_p - b₁ := by
    dsimp only [a₁, b₁]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hHp_u1, sub_self]
  have hdvd_2p : a₂ ∣ H_p - b₂ := by
    dsimp only [a₂, b₂]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hHp_u2, sub_self]
  have hdvd_1m : a₁ ∣ H_m - b₁ := by
    dsimp only [a₁, b₁]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hHm_u1, sub_self]
  have hdvd_2m : a₂ ∣ H_m - (-b₂) := by
    dsimp only [a₂, b₂]
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_C, hHm_u2, sub_self]
  have hcop : IsCoprime a₁ a₂ := by
    refine ⟨-Polynomial.C (u₁ - u₂)⁻¹, Polynomial.C (u₁ - u₂)⁻¹, ?_⟩
    dsimp only [a₁, a₂]
    calc (-Polynomial.C (u₁ - u₂)⁻¹) * (Polynomial.X - Polynomial.C u₁) +
          Polynomial.C (u₁ - u₂)⁻¹ * (Polynomial.X - Polynomial.C u₂)
        = Polynomial.C (u₁ - u₂)⁻¹ * Polynomial.C (u₁ - u₂) := by
          rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have hdvd_Ap : A ∣ curvePoly45 ℚ - H_p ^ 2 := by
    apply hcop.mul_dvd
    · dsimp only [a₁]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hHp_u1, hy₁, sub_self]
    · dsimp only [a₂]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hHp_u2, hy₂, sub_self]
  have hdvd_Am : A ∣ curvePoly45 ℚ - H_m ^ 2 := by
    apply hcop.mul_dvd
    · dsimp only [a₁]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hHm_u1, hy₁, sub_self]
    · dsimp only [a₂]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hHm_u2, neg_sq, hy₂, sub_self]
  refine ⟨⟨⟨hA_monic, by omega, hHp_deg, hdvd_Ap⟩,
      ⟨hA_monic, by omega, hHm_deg, hdvd_Am⟩⟩,
    ⟨hdvd_1p, hdvd_2p, hdvd_1m, hdvd_2m⟩, ?_⟩
  let s₁ : ℚ := u₁ + u₂
  let s₂ : ℚ := u₁ * u₂
  let c : ℚ := s₁ * (s₁ ^ 2 - s₂ - 5)
  let z₃ : ℚ := (1 / 5 : ℚ) * ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - c
  let w₃ : ℚ := (1 / 5 : ℚ) * ((y₁ + y₂) / (u₁ - u₂)) ^ 2 - c
  have hx_vec : rkummerRat45 a₁ b₁ = ![0, 1, u₁, u₁ ^ 2] := by
    simp only [rkummerRat45, ha₁_deg, one_ne_zero, ↓reduceIte, ha₁_c0, neg_neg]
  have hy_vec : rkummerRat45 a₂ b₂ = ![0, 1, u₂, u₂ ^ 2] := by
    simp only [rkummerRat45, ha₂_deg, one_ne_zero, ↓reduceIte, ha₂_c0, neg_neg]
  have hz_vec : rkummerRat45 A H_p = ![1, s₁, s₂, z₃] := by
    simp only [rkummerRat45, hA_deg, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hA_c1, hA_c0, hHp_c1, neg_neg]
    rfl
  have hw_vec : rkummerRat45 A H_m = ![1, s₁, s₂, w₃] := by
    simp only [rkummerRat45, hA_deg, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hA_c1, hA_c0, hHm_c1, neg_neg]
    rfl
  have hy₁' : y₁ ^ 2 = 5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) := by
    rw [hy₁]
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hy₂' : y₂ ^ 2 = 5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5) := by
    rw [hy₂]
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  let B03 : ℚ := u₁ ^ 3 * u₂ ^ 2 + u₁ ^ 2 * u₂ ^ 3 - 5 * u₁ ^ 2 * u₂ -
    5 * u₁ * u₂ ^ 2 + 4 * u₁ + 4 * u₂ + 10
  let B33 : ℚ := u₁ ^ 4 * u₂ ^ 4 + 10 * u₁ ^ 3 * u₂ ^ 3 - 16 * u₁ ^ 3 * u₂ -
    20 * u₁ ^ 3 + u₁ ^ 2 * u₂ ^ 2 - 40 * u₁ ^ 2 * u₂ - 16 * u₁ * u₂ ^ 3 -
    40 * u₁ * u₂ ^ 2 + 40 * u₁ * u₂ + 100 * u₁ - 20 * u₂ ^ 3 + 100 * u₂ + 16
  have hsum_z3w3 : (u₁ - u₂) ^ 2 * (z₃ + w₃) = 2 * B03 := by
    have hstep : 5 * (u₁ - u₂) ^ 2 * (z₃ + w₃) =
        2 * (y₁ ^ 2 + y₂ ^ 2) - 10 * (u₁ - u₂) ^ 2 * c := by
      dsimp only [z₃, w₃]
      field_simp [hd]
      ring
    rw [hy₁', hy₂'] at hstep
    have hstep2 : 5 * ((u₁ - u₂) ^ 2 * (z₃ + w₃)) = 5 * (2 * B03) := by
      calc 5 * ((u₁ - u₂) ^ 2 * (z₃ + w₃))
          = 5 * (u₁ - u₂) ^ 2 * (z₃ + w₃) := by ring
        _ = 2 * (5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) +
              5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5)) -
              10 * (u₁ - u₂) ^ 2 * c := hstep
        _ = 5 * (2 * B03) := by dsimp only [B03, c, s₁, s₂]; ring
    linarith only [hstep2]
  have hprod_z3w3 : (u₁ - u₂) ^ 2 * (z₃ * w₃) = B33 := by
    have hstep : 25 * (u₁ - u₂) ^ 4 * (z₃ * w₃) =
        (y₁ ^ 2 - y₂ ^ 2) ^ 2 - 10 * (u₁ - u₂) ^ 2 * c * (y₁ ^ 2 + y₂ ^ 2) +
          25 * (u₁ - u₂) ^ 4 * c ^ 2 := by
      dsimp only [z₃, w₃]
      field_simp [hd]
      ring
    rw [hy₁', hy₂'] at hstep
    have hstep2 : 25 * ((u₁ - u₂) ^ 4 * (z₃ * w₃)) =
        25 * ((u₁ - u₂) ^ 2 * B33) := by
      calc 25 * ((u₁ - u₂) ^ 4 * (z₃ * w₃))
          = 25 * (u₁ - u₂) ^ 4 * (z₃ * w₃) := by ring
        _ = (5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) -
              5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5)) ^ 2 -
              10 * (u₁ - u₂) ^ 2 * c *
                (5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5) +
                 5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5)) +
              25 * (u₁ - u₂) ^ 4 * c ^ 2 := hstep
        _ = 25 * ((u₁ - u₂) ^ 2 * B33) := by dsimp only [B33, c, s₁, s₂]; ring
    have hstep3 : (u₁ - u₂) ^ 4 * (z₃ * w₃) = (u₁ - u₂) ^ 2 * B33 := by
      linarith only [hstep2]
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    calc (u₁ - u₂) ^ 2 * ((u₁ - u₂) ^ 2 * (z₃ * w₃))
        = (u₁ - u₂) ^ 4 * (z₃ * w₃) := by ring
      _ = (u₁ - u₂) ^ 2 * B33 := hstep3
  have hz3w3_sum : z₃ + w₃ = 2 * B03 / (u₁ - u₂) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]
    exact hsum_z3w3
  have hz3w3_prod : z₃ * w₃ = B33 / (u₁ - u₂) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]
    exact hprod_z3w3
  have hfin0 : ∀ h : 0 < 4, (⟨0, h⟩ : Fin 4) = 0 := fun _ => rfl
  have hfin1 : ∀ h : 1 < 4, (⟨1, h⟩ : Fin 4) = 1 := fun _ => rfl
  have hfin2 : ∀ h : 2 < 4, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
  have hfin3 : ∀ h : 3 < 4, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
  have hvec0 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 0 = v₀ := fun _ _ _ _ => rfl
  have hvec1 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 1 = v₁ := fun _ _ _ _ => rfl
  have hvec2 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 2 = v₂ := fun _ _ _ _ => rfl
  have hvec3 : ∀ v₀ v₁ v₂ v₃ : ℚ, ![v₀, v₁, v₂, v₃] 3 = v₃ := fun _ _ _ _ => rfl
  intro i j
  rw [hx_vec, hy_vec, hz_vec, hw_vec]
  fin_cases i <;> fin_cases j <;>
    dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45,
      rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
      rkummerB34_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45] <;>
    simp only [hfin0, hfin1, hfin2, hfin3, hvec0, hvec1, hvec2, hvec3]
  · field_simp [hd]; ring
  · field_simp [hd]; dsimp only [s₁]; ring
  · field_simp [hd]; dsimp only [s₂]; ring
  · rw [show 1 * w₃ + z₃ * 1 = z₃ + w₃ by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03]; ring
  · field_simp [hd]; dsimp only [s₁]; ring
  · field_simp [hd]; dsimp only [s₁]; ring
  · field_simp [hd]; dsimp only [s₁, s₂]; ring
  · rw [show s₁ * w₃ + z₃ * s₁ = s₁ * (z₃ + w₃) by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03, s₁]; ring
  · field_simp [hd]; dsimp only [s₂]; ring
  · field_simp [hd]; dsimp only [s₁, s₂]; ring
  · field_simp [hd]; dsimp only [s₂]; ring
  · rw [show s₂ * w₃ + z₃ * s₂ = s₂ * (z₃ + w₃) by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03, s₂]; ring
  · rw [show z₃ * 1 + 1 * w₃ = z₃ + w₃ by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03]; ring
  · rw [show z₃ * s₁ + s₁ * w₃ = s₁ * (z₃ + w₃) by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03, s₁]; ring
  · rw [show z₃ * s₂ + s₂ * w₃ = s₂ * (z₃ + w₃) by ring, hz3w3_sum]
    field_simp [hd]; dsimp only [B03, s₂]; ring
  · rw [show z₃ * w₃ + z₃ * w₃ = 2 * (z₃ * w₃) by ring, hz3w3_prod]
    field_simp [hd]; dsimp only [B33]; ring

end SingmastersConjecture
