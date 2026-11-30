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
theorem j45_biquad_deg2_deg1_shared_distinct_scaled_algebra (a₁ b₁ : Polynomial ℚ) (hred1 :
  IsReducedMumford45 a₁ b₁) (hdeg1 : a₁.natDegree = 2)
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
          rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]) :=
by
  intro y₁ F_v F_v' d_den H_num c₂ c₁ c₀ E₁ E₂ E₃ z w
  have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hF_eval : ∀ t : ℚ, (curvePoly45 ℚ).eval t = 5 * (t ^ 5 - 5 * t ^ 3 + 4 * t + 5) :=
      fun t => by
    simp [curvePoly45, polyF45]
  have hF_deriv_poly : (curvePoly45 ℚ).derivative =
      Polynomial.C 5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
    simp [curvePoly45, polyF45, map_ofNat]
    ring
  have hFv_eq : F_v = 5 * (v ^ 5 - 5 * v ^ 3 + 4 * v + 5) := hF_eval v
  have hFvp_eq : F_v' = 5 * (5 * v ^ 4 - 15 * v ^ 2 + 4) := by
    dsimp only [F_v']
    rw [hF_deriv_poly]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow]
  have hy1 : y₁ ^ 2 = (curvePoly45 ℚ).eval u := by
    have hdvd_u : Polynomial.X - Polynomial.C u ∣ curvePoly45 ℚ - b₁ ^ 2 :=
      dvd_trans (by rw [ha1]; exact dvd_mul_left _ _) hred1.2.2.2
    have hroot : (curvePoly45 ℚ - b₁ ^ 2).eval u = 0 := Polynomial.dvd_iff_isRoot.mp hdvd_u
    simp only [Polynomial.eval_sub, Polynomial.eval_pow] at hroot
    linarith only [hroot]
  have hFu_eq : (curvePoly45 ℚ).eval u = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := hF_eval u
  have hred_u : IsReducedMumford45 (Polynomial.X - Polynomial.C u) (Polynomial.C y₁) := by
    refine ⟨Polynomial.monic_X_sub_C u, ?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_X_sub_C]; omega
    · rw [Polynomial.degree_X_sub_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hy1, sub_self]
  have hd_ne : d_den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hy2_ne) (pow_ne_zero 2 huv_ne)
  have ha1_mul : a₁ * (Polynomial.X - Polynomial.C v) =
      Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ := by
    rw [ha1]
    dsimp only [E₁, E₂, E₃]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  set C_B : ℚ := 2 * y₂ * y₁ - 2 * F_v - F_v' * (u - v)
  set c₁' : ℚ := F_v' * (u - v) ^ 2 - 2 * v * C_B
  set c₀' : ℚ := 2 * F_v * (u - v) ^ 2 - v * F_v' * (u - v) ^ 2 + v ^ 2 * C_B
  have hH_exp : H_num =
      Polynomial.C C_B * Polynomial.X ^ 2 + Polynomial.C c₁' * Polynomial.X + Polynomial.C c₀' := by
    dsimp only [H_num, C_B, c₁', c₀']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hc2_eq : c₂ = C_B := by
    change H_num.coeff 2 = C_B
    rw [hH_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1_eq : c₁ = c₁' := by
    change H_num.coeff 1 = c₁'
    rw [hH_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc0_eq : c₀ = c₀' := by
    change H_num.coeff 0 = c₀'
    rw [hH_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hH_form : H_num =
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    rw [hc2_eq, hc1_eq, hc0_eq]
    exact hH_exp
  have hb1_dvd_v : Polynomial.X - Polynomial.C v ∣ b₁ - Polynomial.C y₂ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hb1_v, sub_self]
  have hb1_mod_u : b₁ %ₘ (Polynomial.X - Polynomial.C u) = Polynomial.C y₁ :=
    Polynomial.modByMonic_X_sub_C_eq_C_eval b₁ u
  have hcop_vu : IsCoprime (Polynomial.X - Polynomial.C v) (Polynomial.X - Polynomial.C u) := by
    refine ⟨Polynomial.C (u - v)⁻¹, -Polynomial.C (u - v)⁻¹, ?_⟩
    have hcc : Polynomial.C (u - v)⁻¹ * Polynomial.C (u - v) = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ huv_ne, map_one]
    calc Polynomial.C (u - v)⁻¹ * (Polynomial.X - Polynomial.C v) +
          (-Polynomial.C (u - v)⁻¹) * (Polynomial.X - Polynomial.C u)
        = Polynomial.C (u - v)⁻¹ * (Polynomial.C u - Polynomial.C v) := by ring
      _ = Polynomial.C (u - v)⁻¹ * Polynomial.C (u - v) := by rw [map_sub]
      _ = 1 := hcc
  set s : ℚ := (y₁ - y₂) / (u - v)
  let L : Polynomial ℚ := Polynomial.C s * (Polynomial.X - Polynomial.C v) + Polynomial.C y₂
  have hb1_eq_L : b₁ = L := by
    have hLv : L.eval v = y₂ := by simp [L]
    have hLu : L.eval u = y₁ := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, s]
      field_simp [huv_ne]
      ring
    have hdv : Polynomial.X - Polynomial.C v ∣ b₁ - L := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hb1_v, hLv,
          sub_self]
    have hdu : Polynomial.X - Polynomial.C u ∣ b₁ - L := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hLu, sub_self]
    have hda : a₁ ∣ b₁ - L := by
      rw [ha1]; exact hcop_vu.mul_dvd hdv hdu
    have hdeg_a1 : a₁.degree = (2 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree hred1.1.ne_zero, hdeg1]
    have hdeg_L : L.degree < (2 : ℕ) := by
      refine (Polynomial.degree_lt_iff_coeff_zero L 2).mpr (fun m hm => ?_)
      dsimp only [L]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ m by omega, show m ≠ 0 by omega,
        ↓reduceIte, sub_zero, mul_zero, add_zero]
    have hdeg_sub : (b₁ - L).degree < a₁.degree := by
      rw [hdeg_a1]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le b₁ L)
        (max_lt (hdeg_a1 ▸ hred1.2.2.1) hdeg_L)
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hda hdeg_sub)
  have hdd_s : d_den * s = 2 * y₂ * (y₁ - y₂) * (u - v) := by
    dsimp only [d_den, s]
    field_simp [huv_ne]
  have hdvd_4a : a₁ ∣ H_num - Polynomial.C d_den * b₁ := by
    refine ⟨Polynomial.C C_B, ?_⟩
    rw [hb1_eq_L, ha1]
    have h1 : Polynomial.C d_den * L =
        Polynomial.C (2 * y₂ * (y₁ - y₂) * (u - v)) * (Polynomial.X - Polynomial.C v) +
          Polynomial.C (2 * y₂ ^ 2 * (u - v) ^ 2) := by
      dsimp only [L]
      rw [mul_add, ← mul_assoc, ← map_mul, hdd_s, ← map_mul]
      congr 1; congr 1
      dsimp only [d_den]; ring
    rw [h1]
    have hFv_hy2 : F_v = y₂ ^ 2 := hy2.symm
    dsimp only [H_num, C_B]
    rw [hFv_hy2]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hdvd_4b : Polynomial.X - Polynomial.C v ∣ H_num - Polynomial.C d_den * Polynomial.C y₂ := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
    dsimp only [H_num, d_den]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hFv_hy2 : F_v = y₂ ^ 2 := hy2.symm
    rw [hFv_hy2]; ring
  have hdvd_4c : a₁ * (Polynomial.X - Polynomial.C v) ∣
      Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
    set T : Polynomial ℚ := Polynomial.X - Polynomial.C v
    have hdsq : d_den ^ 2 = 4 * F_v * (u - v) ^ 4 := by
      dsimp only [d_den]
      have hFv_hy2 : F_v = y₂ ^ 2 := hy2.symm
      rw [hFv_hy2]; ring
    have hdvd_T2 : T ^ 2 ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
      let F_quad : Polynomial ℚ :=
        Polynomial.C (50 * v ^ 3 - 75 * v) + Polynomial.C (50 * v ^ 2 - 25) * T +
          Polynomial.C (25 * v) * T ^ 2 + Polynomial.C 5 * T ^ 3
      have hFtay : curvePoly45 ℚ = Polynomial.C F_v + Polynomial.C F_v' * T + T ^ 2 * F_quad := by
        rw [hFv_eq, hFvp_eq]
        dsimp only [T, F_quad, curvePoly45, polyF45]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      let Q_B : Polynomial ℚ :=
        Polynomial.C (d_den ^ 2) * F_quad - Polynomial.C ((u - v) ^ 4 * F_v' ^ 2) -
          Polynomial.C (2 * (u - v) ^ 2 * C_B) * (Polynomial.C (2 * F_v) + Polynomial.C F_v' * T) -
          Polynomial.C (C_B ^ 2) * T ^ 2
      refine ⟨Q_B, ?_⟩
      rw [hFtay, hdsq]
      dsimp only [H_num, Q_B, C_B]
      rw [hdsq]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hdvd_Xu : Polynomial.X - Polynomial.C u ∣
        Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
      have hHu : H_num.eval u = d_den * y₁ := by
        dsimp only [H_num, d_den]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hHu, ← hy1]
      ring
    have hcop2 : IsCoprime (T ^ 2) (Polynomial.X - Polynomial.C u) := hcop_vu.pow_left
    have hmul : T ^ 2 * (Polynomial.X - Polynomial.C u) ∣
        Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 :=
      hcop2.mul_dvd hdvd_T2 hdvd_Xu
    have hprod_eq : a₁ * (Polynomial.X - Polynomial.C v) = T ^ 2 * (Polynomial.X -
        Polynomial.C u) := by
      rw [ha1]; dsimp only [T]; ring
    rw [hprod_eq]
    exact hmul
  have hb_symm_ij : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X Y = rkummerBiquad45 j i X Y := fun i j _ _ => by
    fin_cases i <;> fin_cases j <;> rfl
  have hb_scale_left : ∀ (i j : Fin 4) (c : ℚ) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j (fun t => c * X t) Y = c ^ 2 * rkummerBiquad45 i j X Y := by
    intro i j c X Y
    have hSym : ∀ a b c' d : Fin 4,
        rkummerSymPair45 (fun t => c * X t) Y a b c' d = c ^ 2 * rkummerSymPair45 X Y a b c' d :=
      fun _ _ _ _ => by dsimp only [rkummerSymPair45]; ring
    have hDiag : ∀ a b : Fin 4,
        rkummerDiagPair45 (fun t => c * X t) Y a b = c ^ 2 * rkummerDiagPair45 X Y a b :=
      fun _ _ => by dsimp only [rkummerDiagPair45]; ring
    have h11 : rkummerB11_45 (fun t => c * X t) Y = c ^ 2 * rkummerB11_45 X Y := by
      dsimp only [rkummerB11_45]; simp only [hSym, hDiag]; ring
    have h12 : rkummerB12_45 (fun t => c * X t) Y = c ^ 2 * rkummerB12_45 X Y := by
      dsimp only [rkummerB12_45]; simp only [hSym, hDiag]; ring
    have h13 : rkummerB13_45 (fun t => c * X t) Y = c ^ 2 * rkummerB13_45 X Y := by
      dsimp only [rkummerB13_45]; simp only [hSym, hDiag]; ring
    have h14 : rkummerB14_45 (fun t => c * X t) Y = c ^ 2 * rkummerB14_45 X Y := by
      dsimp only [rkummerB14_45]; simp only [hSym, hDiag]; ring
    have h22 : rkummerB22_45 (fun t => c * X t) Y = c ^ 2 * rkummerB22_45 X Y := by
      dsimp only [rkummerB22_45]; simp only [hSym, hDiag]; ring
    have h23 : rkummerB23_45 (fun t => c * X t) Y = c ^ 2 * rkummerB23_45 X Y := by
      dsimp only [rkummerB23_45]; simp only [hSym, hDiag]; ring
    have h24 : rkummerB24_45 (fun t => c * X t) Y = c ^ 2 * rkummerB24_45 X Y := by
      dsimp only [rkummerB24_45]; simp only [hSym, hDiag]; ring
    have h33 : rkummerB33_45 (fun t => c * X t) Y = c ^ 2 * rkummerB33_45 X Y := by
      dsimp only [rkummerB33_45]; simp only [hSym, hDiag]; ring
    have h34 : rkummerB34_45 (fun t => c * X t) Y = c ^ 2 * rkummerB34_45 X Y := by
      dsimp only [rkummerB34_45]; simp only [hSym, hDiag]; ring
    have h44 : rkummerB44_45 (fun t => c * X t) Y = c ^ 2 * rkummerB44_45 X Y := by
      dsimp only [rkummerB44_45]; simp only [hSym, hDiag]; ring
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, h11, h12, h13, h14, h22, h23, h24, h33, h34, h44]
  have ha1_exp : a₁ = Polynomial.X ^ 2 - Polynomial.C (u + v) * Polynomial.X +
      Polynomial.C (u * v) := by
    rw [ha1]; simp only [map_add, map_mul]; ring
  have hb1_exp : b₁ = Polynomial.C s * Polynomial.X + Polynomial.C (y₂ - s * v) := by
    rw [hb1_eq_L]; dsimp only [L]; simp only [map_sub, map_mul]; ring
  have ha1_c1 : a₁.coeff 1 = -(u + v) := by
    rw [ha1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have ha1_c0 : a₁.coeff 0 = u * v := by
    rw [ha1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hb1_c1 : b₁.coeff 1 = s := by
    rw [hb1_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  set p : ℚ := y₁ * y₂
  set F_u : ℚ := 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
  have hy1_Fu : y₁ ^ 2 = F_u := hy1.trans hFu_eq
  have hy2_Fv : y₂ ^ 2 = F_v := hy2
  have hp2 : p ^ 2 = F_u * F_v := by
    dsimp only [p]
    rw [mul_pow, hy1_Fu, hy2_Fv]
  have hX_scaled : (fun t => (u - v) ^ 2 * rkummerRat45 a₁ b₁ t) =
      ![(u - v) ^ 2, (u - v) ^ 2 * (u + v), (u - v) ^ 2 * (u * v),
        (F_u + F_v - 2 * p) / 5 - (u - v) ^ 2 * (u + v) * ((u + v) ^ 2 - u * v - 5)] := by
    have hd0 : a₁.natDegree ≠ 0 := by omega
    have hd1 : a₁.natDegree ≠ 1 := by omega
    have hrat : rkummerRat45 a₁ b₁ =
        ![1, u + v, u * v, (1 / 5 : ℚ) * s ^ 2 - (u + v) * ((u + v) ^ 2 - u * v - 5)] := by
      have hneg : -(-(u + v)) = u + v := by ring
      rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos hdeg1, ha1_c1, ha1_c0, hb1_c1, hneg]
    rw [hrat]
    have hcoord3 : (u - v) ^ 2 * ((1 / 5 : ℚ) * s ^ 2 - (u + v) * ((u + v) ^ 2 - u * v - 5)) =
        (F_u + F_v - 2 * p) / 5 - (u - v) ^ 2 * (u + v) * ((u + v) ^ 2 - u * v - 5) := by
      have hs2 : (u - v) ^ 2 * s ^ 2 = F_u + F_v - 2 * p := by
        have h1 : (u - v) ^ 2 * s ^ 2 = (y₁ - y₂) ^ 2 := by
          dsimp only [s]; field_simp [huv_ne]
        rw [h1]
        linear_combination hy1_Fu + hy2_Fv
      linear_combination (1 / 5 : ℚ) * hs2
    ext t
    fin_cases t
    · simp
    · simp
    · simp
    · simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hcoord3
  have hdsq_val : d_den ^ 2 = 4 * F_v * (u - v) ^ 4 := by
    dsimp only [d_den]; linear_combination 4 * (u - v) ^ 4 * hy2_Fv
  have hCB_p : C_B = 2 * p - 2 * F_v - F_v' * (u - v) := by
    dsimp only [C_B, p]; ring
  set Xsc : Fin 4 → ℚ :=
    ![(u - v) ^ 2, (u - v) ^ 2 * (u + v), (u - v) ^ 2 * (u * v),
      (F_u + F_v - 2 * p) / 5 - (u - v) ^ 2 * (u + v) * ((u + v) ^ 2 - u * v - 5)]
  have hbiquad_all : ∀ i j : Fin 4,
      z i * w j + z j * w i =
        2 * (25 * (u - v) ^ 4) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2] := by
    have hrew : ∀ i j : Fin 4,
        2 * (25 * (u - v) ^ 4) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2] =
          50 * rkummerBiquad45 i j Xsc ![0, 1, v, v ^ 2] := fun i j => by
      have hsc := hb_scale_left i j ((u - v) ^ 2) (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]
      rw [hX_scaled] at hsc
      calc 2 * (25 * (u - v) ^ 4) * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v, v ^ 2]
          = 50 * (((u - v) ^ 2) ^ 2 * rkummerBiquad45 i j (rkummerRat45 a₁ b₁) ![0, 1, v,
            v ^ 2]) := by ring
        _ = 50 * rkummerBiquad45 i j Xsc ![0, 1, v, v ^ 2] := by rw [← hsc]
    have h00 : z 0 * w 0 + z 0 * w 0 = 50 * rkummerBiquad45 0 0 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, rkummerBiquad45, rkummerB11_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have h01 : z 0 * w 1 + z 1 * w 0 = 50 * rkummerBiquad45 0 1 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, rkummerBiquad45, rkummerB12_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdsq_val, hFv_eq]; ring
    have h02 : z 0 * w 2 + z 2 * w 0 = 50 * rkummerBiquad45 0 2 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, rkummerBiquad45, rkummerB13_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdsq_val, hFv_eq]; ring
    have h03 : z 0 * w 3 + z 3 * w 0 = 50 * rkummerBiquad45 0 3 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, rkummerBiquad45, rkummerB14_45, rkummerSymPair45, rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdsq_val, hFv_eq]; ring
    have h11 : z 1 * w 1 + z 1 * w 1 = 50 * rkummerBiquad45 1 1 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, rkummerBiquad45, rkummerB22_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hCB_p, hdsq_val, hFv_eq, hFvp_eq]; dsimp only [F_u]; ring
    have h12 : z 1 * w 2 + z 2 * w 1 = 50 * rkummerBiquad45 1 2 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB23_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hc1_eq]; dsimp only [c₁']; rw [hCB_p, hdsq_val, hFv_eq,
          hFvp_eq]; dsimp only [F_u]; ring
    have h13 : z 1 * w 3 + z 3 * w 1 = 50 * rkummerBiquad45 1 3 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB24_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hc1_eq]; dsimp only [c₁']; rw [hCB_p, hdsq_val]
      have hp2' := hp2
      rw [hFv_eq] at hp2' ⊢; rw [hFvp_eq]; dsimp only [F_u] at hp2' ⊢
      linear_combination 4 * (u - v) ^ 2 * hp2'
    have h22 : z 2 * w 2 + z 2 * w 2 = 50 * rkummerBiquad45 2 2 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB33_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hc1_eq]; dsimp only [c₁']; rw [hCB_p, hdsq_val]
      have hp2' := hp2
      rw [hFv_eq] at hp2' ⊢; rw [hFvp_eq]; dsimp only [F_u] at hp2' ⊢
      linear_combination -8 * (u - v) ^ 2 * hp2'
    have h23 : z 2 * w 3 + z 3 * w 2 = 50 * rkummerBiquad45 2 3 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB34_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hc1_eq]; dsimp only [c₁']; rw [hCB_p, hdsq_val]
      have hp2' := hp2
      rw [hFv_eq] at hp2' ⊢; rw [hFvp_eq]; dsimp only [F_u] at hp2' ⊢
      linear_combination -4 * (u - v) ^ 2 * (u + 2 * v) * hp2'
    have h33 : z 3 * w 3 + z 3 * w 3 = 50 * rkummerBiquad45 3 3 Xsc ![0, 1, v, v ^ 2] := by
      dsimp only [z, w, Xsc, E₁, E₂, rkummerBiquad45, rkummerB44_45, rkummerSymPair45,
        rkummerDiagPair45,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hc2_eq, hc1_eq]; dsimp only [c₁']; rw [hCB_p, hdsq_val]
      have hp2' := hp2
      rw [hFv_eq] at hp2' ⊢; rw [hFvp_eq]; dsimp only [F_u] at hp2' ⊢
      linear_combination -8 * v * (u - v) ^ 2 * (2 * u + v) * hp2'
    intro i j
    rw [hrew i j]
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact h00
    · exact h01
    · exact h02
    · exact h03
    · rw [add_comm, hb_symm_ij]; exact h01
    · exact h11
    · exact h12
    · exact h13
    · rw [add_comm, hb_symm_ij]; exact h02
    · rw [add_comm, hb_symm_ij]; exact h12
    · exact h22
    · exact h23
    · rw [add_comm, hb_symm_ij]; exact h03
    · rw [add_comm, hb_symm_ij]; exact h13
    · rw [add_comm, hb_symm_ij]; exact h23
    · exact h33
  exact ⟨⟨hy1, hred_u⟩, ⟨hd_ne, ha1_mul⟩, hH_form, ⟨hdvd_4a, hdvd_4b, hdvd_4c⟩,
    ⟨hb1_dvd_v, hb1_mod_u⟩, hbiquad_all⟩

end SingmastersConjecture
