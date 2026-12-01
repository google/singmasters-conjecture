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

public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Common

@[expose] public section

namespace SingmastersConjecture

open Polynomial

set_option maxHeartbeats 1000000 in
-- Degree-2/1 biquadratic polynomial identities require extra heartbeats.
theorem j45_biquad_deg2_deg1_shared_distinct_scaled_algebra (a₁ b₁ : Polynomial ℚ)
    (hred1 : IsReducedMumford45 a₁ b₁) (hdeg1 : a₁.natDegree = 2)
    (u v y₂ : ℚ) (huv : u ≠ v)
    (hy2 : y₂ ^ 2 = (curvePoly45 ℚ).eval v) (hy2_ne : y₂ ≠ 0)
    (ha1 : a₁ = (Polynomial.X - Polynomial.C v) * (Polynomial.X - Polynomial.C u))
    (hb1_v : b₁.eval v = y₂) :
    let y₁ := b₁.eval u
    let F_v := (curvePoly45 ℚ).eval v
    let F_v' := (curvePoly45 ℚ).derivative.eval v
    let d_den := 2 * y₂ * (u - v) ^ 2
    let H_num :=
      Polynomial.C (2 * F_v * (u - v) ^ 2) +
      Polynomial.C (F_v' * (u - v) ^ 2) * (Polynomial.X - Polynomial.C v) +
      Polynomial.C (2 * y₂ * y₁ - 2 * F_v - F_v' * (u - v)) * (Polynomial.X - Polynomial.C v) ^ 2
    let c₂ := H_num.coeff 2
    let c₁ := H_num.coeff 1
    let c₀ := H_num.coeff 0
    let E₁ := u + 2 * v
    let E₂ := 2 * u * v + v ^ 2
    let E₃ := u * v ^ 2
    let z : Fin 4 → ℚ :=
      ![5 * d_den ^ 2, c₂ ^ 2 - 5 * d_den ^ 2 * E₁,
        -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d_den ^ 2 * E₁) - 5 * d_den ^ 2 * E₂,
        5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]
    let w : Fin 4 → ℚ := ![0, 1, u, u ^ 2]
    (y₁ ^ 2 = (curvePoly45 ℚ).eval u ∧ IsReducedMumford45 (Polynomial.X -
      Polynomial.C u) (Polynomial.C y₁)) ∧
    (d_den ≠ 0 ∧
     a₁ * (Polynomial.X - Polynomial.C v) =
       Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
         Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃) ∧
    H_num = Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ ∧
    (a₁ ∣ H_num - Polynomial.C d_den * b₁ ∧
     (Polynomial.X - Polynomial.C v) ∣ H_num - Polynomial.C d_den * Polynomial.C y₂ ∧
     a₁ * (Polynomial.X - Polynomial.C v) ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) ∧
    ((Polynomial.X - Polynomial.C v) ∣ b₁ - Polynomial.C y₂ ∧
     b₁ %ₘ (Polynomial.X - Polynomial.C u) = Polynomial.C y₁) ∧
    (∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (25 * (u - v) ^ 4) *
          rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) := by
  intro y₁ F_v F_v' d_den H_num c₂ c₁ c₀ E₁ E₂ E₃ z w
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hFv_eq : F_v = 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5) := curvePoly45_eval v
  have hFvp_eq : F_v' = 25 * v ^ 4 - 75 * v ^ 2 + 20 := curvePoly45_deriv_eval v
  have hy1 : y₁ ^ 2 = (curvePoly45 ℚ).eval u := by
    have h := dvd_iff_isRoot.mp (dvd_trans (by rw [ha1]; exact dvd_mul_left _ _) hred1.2.2.2)
    simp only [IsRoot.def, eval_sub, eval_pow] at h; linarith
  set C_B := 2 * y₂ * y₁ - 2 * F_v - F_v' * (u - v)
  set c₁' := F_v' * (u - v) ^ 2 - 2 * v * C_B
  set c₀' := 2 * F_v * (u - v) ^ 2 - v * F_v' * (u - v) ^ 2 + v ^ 2 * C_B
  have hH_exp : H_num = C C_B * X ^ 2 + C c₁' * X + C c₀' := by
    dsimp only [H_num, C_B, c₁', c₀']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  obtain ⟨hc2_eq, hc1_eq, hc0_eq⟩ : c₂ = C_B ∧ c₁ = c₁' ∧ c₀ = c₀' := by
    change H_num.coeff 2 = _ ∧ H_num.coeff 1 = _ ∧ H_num.coeff 0 = _
    rw [hH_exp]; exact poly_quad_coeffs C_B c₁' c₀'
  have hcop_vu : IsCoprime (X - C v) (X - C u) := isCoprime_X_sub_C huv
  set s := (y₁ - y₂) / (u - v); let L : Polynomial ℚ := C s * (X - C v) + C y₂
  have hb1_eq_L : b₁ = L := by
    have hda : a₁ ∣ b₁ - L := by
      rw [ha1]; refine hcop_vu.mul_dvd ?_ ?_
      · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, hb1_v]; simp [L]
      · rw [dvd_iff_isRoot, IsRoot.def, eval_sub]; simp only [L, eval_add, eval_mul, eval_sub,
          eval_X, eval_C, s]; field_simp [huv_ne]; ring
    have ha1_deg : a₁.degree = (2 : ℕ) := by rw [degree_eq_natDegree hred1.1.ne_zero, hdeg1]
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hda (lt_of_le_of_lt (degree_sub_le _ _)
      (max_lt hred1.2.2.1 (by rw [ha1_deg]; dsimp only [L]; compute_degree!))))
  have hdsq_val : d_den ^ 2 = 4 * F_v * (u - v) ^ 4 := by
    dsimp only [d_den]; linear_combination 4 * (u - v) ^ 4 * hy2
  have hdvd_4a : a₁ ∣ H_num - C d_den * b₁ := by
    refine ⟨C C_B, ?_⟩
    rw [hb1_eq_L, ha1, show C d_den * L = C (2 * y₂ * (y₁ - y₂) * (u - v)) * (X - C v) +
        C (2 * y₂ ^ 2 * (u - v) ^ 2) by
      dsimp only [L, d_den, s]; rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2
      · field_simp [huv_ne]
      · ring]
    dsimp only [H_num, C_B]; rw [show F_v = y₂ ^ 2 from hy2.symm]
    simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have hdvd_4c : a₁ * (X - C v) ∣ C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
    set T : Polynomial ℚ := X - C v
    have hdvd_T2 : T ^ 2 ∣ C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
      refine ⟨C (d_den ^ 2) * (C (50 * v ^ 3 - 75 * v) + C (50 * v ^ 2 - 25) * T +
          C (25 * v) * T ^ 2 + 5 * T ^ 3) - C ((u - v) ^ 4 * F_v' ^ 2) -
        C (2 * (u - v) ^ 2 * C_B) * (C (2 * F_v) + C F_v' * T) - C (C_B ^ 2) * T ^ 2, ?_⟩
      rw [curvePoly45_taylor v, hdsq_val]; dsimp only [H_num, C_B, T, F_v, F_v']
      simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
    have hdvd_Xu : X - C u ∣ C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_C,
        show H_num.eval u = d_den * y₁ by dsimp only [H_num, d_den]; simp; ring, ← hy1]; ring
    rw [show a₁ * (X - C v) = T ^ 2 * (X - C u) by rw [ha1]; dsimp only [T]; ring]
    exact hcop_vu.pow_left.mul_dvd hdvd_T2 hdvd_Xu
  refine ⟨⟨hy1, ⟨monic_X_sub_C u, by rw [natDegree_X_sub_C]; omega,
      by rw [degree_X_sub_C]; exact lt_of_le_of_lt degree_C_le (by decide),
      by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_C, hy1, sub_self]⟩⟩,
    ⟨mul_ne_zero (mul_ne_zero (by norm_num) hy2_ne) (pow_ne_zero 2 huv_ne), by
      rw [ha1]; dsimp only [E₁, E₂, E₃]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring⟩,
    by rw [hc2_eq, hc1_eq, hc0_eq]; exact hH_exp,
    ⟨hdvd_4a, by
        rw [dvd_iff_isRoot, IsRoot.def]; dsimp only [H_num, d_den]
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, sub_self, mul_zero,
          zero_pow (by decide : 2 ≠ 0), add_zero]
        rw [show F_v = y₂ ^ 2 from hy2.symm]; ring,
      hdvd_4c⟩,
    ⟨by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hb1_v, sub_self],
      modByMonic_X_sub_C_eq_C_eval b₁ u⟩, ?_⟩
  set p := y₁ * y₂; set F_u := 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
  have hp2' : p ^ 2 = F_u * (5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5)) := by
    dsimp only [p]; rw [mul_pow, hy1.trans (curvePoly45_eval u), hy2.trans (curvePoly45_eval v)]
  set Xsc : Fin 4 → ℚ :=
    ![(u - v) ^ 2, (u - v) ^ 2 * (u + v), (u - v) ^ 2 * (u * v),
      (F_u + F_v - 2 * p) / 5 - (u - v) ^ 2 * (u + v) * ((u + v) ^ 2 - u * v - 5)]
  have hX_scaled : (fun t => (u - v) ^ 2 * rkummerRat45 a₁ b₁ t) = Xsc := by
    have hrat : rkummerRat45 a₁ b₁ =
        ![1, u + v, u * v, (1 / 5 : ℚ) * s ^ 2 - (u + v) * ((u + v) ^ 2 - u * v - 5)] := by
      rw [show a₁ = X ^ 2 - C (u + v) * X + C (u * v) by
          rw [ha1]; simp only [map_add, map_mul]; ring,
        show b₁ = C s * X + C (y₂ - s * v) by
          rw [hb1_eq_L]; dsimp only [L]; simp only [map_sub, map_mul]; ring, rkummerRat45_quad]
    have hs2 : (u - v) ^ 2 * s ^ 2 = F_u + F_v - 2 * p := by
      rw [show (u - v) ^ 2 * s ^ 2 = (y₁ - y₂) ^ 2 by dsimp only [s]; field_simp [huv_ne]]
      linear_combination (hy1.trans (curvePoly45_eval u)) + hy2
    rw [hrat]; ext t; fin_cases t <;> simp [Xsc]; linear_combination (1 / 5 : ℚ) * hs2
  have hCB_p : C_B = 2 * p - 2 * F_v - F_v' * (u - v) := by dsimp only [C_B, p]; ring
  have h10 : ∀ i j : Fin 4, i ≤ j →
      z i * w j + z j * w i = 50 * rkummerBiquad45 i j Xsc ![0, 1, v, v ^ 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB11_45, rkummerB12_45,
        rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45,
        rkummerB33_45, rkummerB34_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      try rw [hc2_eq]; try rw [hc1_eq]; dsimp only [c₁', F_u] at *
      try rw [hCB_p]; try rw [hdsq_val]; rw [hFv_eq]; try rw [hFvp_eq]
    all_goals try ring1
    · linear_combination 4 * (u - v) ^ 2 * hp2'
    · linear_combination -8 * (u - v) ^ 2 * hp2'
    · linear_combination -4 * (u - v) ^ 2 * (u + 2 * v) * hp2'
    · linear_combination -8 * v * (u - v) ^ 2 * (2 * u + v) * hp2'
  intro i j
  have hsc := biquad45_scale i j ((u - v) ^ 2) 1 (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]
  simp only [one_mul, one_pow, mul_one, hX_scaled] at hsc
  rw [show 2 * (25 * (u - v) ^ 4) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2] =
      50 * rkummerBiquad45 i j Xsc ![0, 1, v, v ^ 2] by
    change _ = 50 * rkummerBiquad45 i j Xsc (fun t => ![0, 1, v, v ^ 2] t); rw [hsc]; ring]
  exact biquad45_symm_zw h10 i j

end SingmastersConjecture
