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

public import SingmastersConjecture.FourFive.Jacobian.Kummer.ScalePrimEquiv
public import SingmastersConjecture.FourFive.Jacobian.Kummer.IdealCompReduce
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.Coprime
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDistinctScaled
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BiquadDegLeOne.SharedDouble

@[expose] public section

namespace SingmastersConjecture

open Polynomial

private abbrev FI45 :=
  FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ)) (FractionRing (CoordRing45 ℚ))

private noncomputable abbrev mkCG (U : FI45ˣ) : J45 ℚ :=
  Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U)

private theorem mkCG_mul (U V : FI45ˣ) : mkCG (U * V) = mkCG U + mkCG V := by
  change Additive.ofMul (ClassGroup.mk _ (U * V)) =
    Additive.ofMul (ClassGroup.mk _ U * ClassGroup.mk _ V); rw [map_mul]

private theorem mkCG_zero {U : FI45ˣ} {r : CoordRing45 ℚ} (hr : r ≠ 0)
    (h : (U : FI45) = (Ideal.span {r} : FI45)) : mkCG U = 0 := by
  change Additive.ofMul (ClassGroup.mk _ U) = Additive.ofMul 1
  rw [(ClassGroup.mk_eq_one_of_coe_ideal h).mpr ⟨r, hr, rfl⟩]

private def deg3ZVec (d E₁ E₂ c₂ c₁ : ℚ) : Fin 4 → ℚ :=
  ![5 * d ^ 2, c₂ ^ 2 - 5 * d ^ 2 * E₁,
    -25 * d ^ 2 - 2 * c₂ * c₁ - E₁ * (c₂ ^ 2 - 5 * d ^ 2 * E₁) - 5 * d ^ 2 * E₂,
    5 * E₁ * E₂ * d ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2]

private theorem j45_pair_spec (h_mum : J45MumfordRep ℚ) (D : J45 ℚ) :
    IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
    j45ClassOfIdeal D (j45MumfordIdeal (j45MumfordPair45 h_mum D).1
      (j45MumfordPair45 h_mum D).2) :=
  Classical.choose_spec (h_mum.2.2.2 D).exists

private theorem j45_pair_eq (h_mum : J45MumfordRep ℚ) {D : J45 ℚ} {a b : Polynomial ℚ}
    (hred : IsReducedMumford45 a b) (hcls : j45ClassOfIdeal D (j45MumfordIdeal a b)) :
    j45MumfordPair45 h_mum D = (a, b) :=
  (h_mum.2.2.2 D).unique (j45_pair_spec h_mum D) ⟨hred, hcls⟩

private theorem mumford_unit (h_mum : J45MumfordRep ℚ) (a b : Polynomial ℚ) (ha : a.Monic)
    (hdiv : a ∣ curvePoly45 ℚ - b ^ 2) :
    ∃ U : FI45ˣ, (U : FI45) = (j45MumfordIdeal a b : FI45) := by
  have hα : algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ)) ⟨a, 0⟩ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      fun h => ha.ne_zero (congrArg QuadraticAlgebra.re h)
  exact ⟨Units.mkOfMulEqOne (j45MumfordIdeal a b : FI45)
    ((j45MumfordIdeal a (-b) : FI45) * FractionalIdeal.spanSingleton _
      (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ)) ⟨a, 0⟩)⁻¹)
    (by rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 a b ha hdiv,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ hα, FractionalIdeal.spanSingleton_one]), rfl⟩

private theorem j45_pair_neg (h_mum : J45MumfordRep ℚ) (D : J45 ℚ) :
    j45MumfordPair45 h_mum (-D) =
      ((j45MumfordPair45 h_mum D).1, -(j45MumfordPair45 h_mum D).2) := by
  have hspec := j45_pair_spec h_mum D
  have hred_neg : IsReducedMumford45 (j45MumfordPair45 h_mum D).1
      (-(j45MumfordPair45 h_mum D).2) :=
    ⟨hspec.1.1, hspec.1.2.1, by simpa [degree_neg] using hspec.1.2.2.1,
      by simpa [neg_sq] using hspec.1.2.2.2⟩
  obtain ⟨U_D, hU_D, hD_eq⟩ := hspec.2
  obtain ⟨U_neg, hU_neg⟩ := mumford_unit h_mum _ _ hred_neg.1 hred_neg.2.2.2
  have hz : mkCG (U_D * U_neg) = 0 := mkCG_zero
    (fun h => hspec.1.1.ne_zero (congrArg QuadraticAlgebra.re h))
    (by rw [Units.val_mul, hU_D, hU_neg, ← FractionalIdeal.coeIdeal_mul,
      h_mum.2.2.1 _ _ hspec.1.1 hspec.1.2.2.2])
  exact j45_pair_eq h_mum hred_neg
    ⟨U_neg, hU_neg, (eq_neg_of_add_eq_zero_right (by rw [hD_eq, ← mkCG_mul, hz])).symm⟩

private theorem j45_pair_comp (h_mum : J45MumfordRep ℚ) (D₁ D₂ : J45 ℚ) (A H : Polynomial ℚ)
    (hredA : IsReducedMumford45 A H)
    (hmul : (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 = A)
    (hdvd1 : (j45MumfordPair45 h_mum D₁).1 ∣ H - (j45MumfordPair45 h_mum D₁).2)
    (hdvd2 : (j45MumfordPair45 h_mum D₂).1 ∣ H - (j45MumfordPair45 h_mum D₂).2) :
    j45MumfordPair45 h_mum (D₁ + D₂) = (A, H) := by
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hcong, hcomp, _, _, _⟩
  have h1 := j45_pair_spec h_mum D₁; have h2 := j45_pair_spec h_mum D₂
  obtain ⟨U₁, hU₁, hD₁⟩ := h1.2; obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
  exact j45_pair_eq h_mum hredA ⟨U₁ * U₂, by
    rw [Units.val_mul, hU₁, hU₂, ← FractionalIdeal.coeIdeal_mul,
      hcong _ _ H (dvd_sub_comm.mp hdvd1), hcong _ _ H (dvd_sub_comm.mp hdvd2),
      hcomp _ _ H h1.1.1 h2.1.1 (hmul ▸ hredA.2.2.2), hmul],
    by rw [hD₁, hD₂]; exact (mkCG_mul U₁ U₂).symm⟩

private theorem j45_pair_sub (h_mum : J45MumfordRep ℚ) (D₁ D₂ : J45 ℚ) (a_rem : Polynomial ℚ)
    (ha_monic : a_rem.Monic) (ha_deg : a_rem.natDegree ≤ 2)
    (hmul : (j45MumfordPair45 h_mum D₁).1 = (j45MumfordPair45 h_mum D₂).1 * a_rem)
    (hdvd_sub : (j45MumfordPair45 h_mum D₂).1 ∣
      (j45MumfordPair45 h_mum D₁).2 - (j45MumfordPair45 h_mum D₂).2) :
    j45MumfordPair45 h_mum (D₁ - D₂) = (a_rem, (j45MumfordPair45 h_mum D₁).2 %ₘ a_rem) := by
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hcong, hcomp, _, _, _⟩
  let p₁ := j45MumfordPair45 h_mum D₁; let p₂ := j45MumfordPair45 h_mum D₂
  have h1 := j45_pair_spec h_mum D₁; have h2 := j45_pair_spec h_mum D₂
  have hdvd_rem : a_rem ∣ p₁.2 - p₁.2 %ₘ a_rem :=
    ⟨p₁.2 /ₘ a_rem, by linear_combination -(modByMonic_add_div p₁.2 a_rem)⟩
  have hred_rem : IsReducedMumford45 a_rem (p₁.2 %ₘ a_rem) :=
    ⟨ha_monic, ha_deg, degree_modByMonic_lt p₁.2 ha_monic,
      sub_add_sub_cancel (curvePoly45 ℚ) (p₁.2 ^ 2) ((p₁.2 %ₘ a_rem) ^ 2) ▸
        dvd_add (dvd_trans ⟨p₂.1, by rw [hmul, mul_comm]⟩ h1.1.2.2.2)
          (show a_rem ∣ p₁.2 ^ 2 - (p₁.2 %ₘ a_rem) ^ 2 by
            rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hdvd_rem _)⟩
  obtain ⟨U₁, hU₁, hD₁⟩ := h1.2; obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
  obtain ⟨U_rem, hU_rem⟩ := mumford_unit h_mum a_rem (p₁.2 %ₘ a_rem) ha_monic hred_rem.2.2.2
  have hU_eq : U₂ * U_rem = U₁ := Units.ext (by
    rw [Units.val_mul, hU₂, hU_rem, hU₁, ← FractionalIdeal.coeIdeal_mul,
      hcong p₂.1 p₂.2 p₁.2 (dvd_sub_comm.mp hdvd_sub),
      hcong a_rem _ p₁.2 (dvd_sub_comm.mp hdvd_rem),
      hcomp p₂.1 a_rem p₁.2 h2.1.1 ha_monic (hmul ▸ h1.1.2.2.2), ← hmul])
  exact j45_pair_eq h_mum hred_rem ⟨U_rem, hU_rem, eq_comm.mp (eq_sub_iff_add_eq.mpr (by
    rw [hD₁, hD₂, ← hU_eq, add_comm, ← mkCG_mul]))⟩

set_option maxHeartbeats 1500000 in
-- Degree-3 Cantor composition and reduction polynomial algebra.
private theorem j45_deg3_reduce (h_mum : J45MumfordRep ℚ) (D₁ D₂ : J45 ℚ)
    (A H_num : Polynomial ℚ) (E₁ E₂ E₃ c₂ c₁ c₀ d_den : ℚ)
    (hA : A = X ^ 3 - C E₁ * X ^ 2 + C E₂ * X - C E₃)
    (hH : H_num = C c₂ * X ^ 2 + C c₁ * X + C c₀) (hd_ne : d_den ≠ 0)
    (hmul : (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 = A)
    (hdvd1 : (j45MumfordPair45 h_mum D₁).1 ∣ H_num - C d_den * (j45MumfordPair45 h_mum D₁).2)
    (hdvd2 : (j45MumfordPair45 h_mum D₂).1 ∣ H_num - C d_den * (j45MumfordPair45 h_mum D₂).2)
    (hdvdA : A ∣ C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) :
    ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
      (rkummerMap45 h_mum (D₁ + D₂) i : ℚ) = α * deg3ZVec d_den E₁ E₂ c₂ c₁ i := by
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hcong, hcomp, hred_id_thm, _, _⟩
  let z₁ := 5 * d_den ^ 2; let z₂ := c₂ ^ 2 - 5 * d_den ^ 2 * E₁
  let z₃ := -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * z₂ - 5 * d_den ^ 2 * E₂
  let H : Polynomial ℚ := C d_den⁻¹ * H_num
  have hdvd_scale : ∀ a b : Polynomial ℚ, a ∣ H_num - C d_den * b → a ∣ H - b := by
    rintro a b ⟨q, hq⟩; refine ⟨C d_den⁻¹ * q, ?_⟩
    rw [show H - b = C d_den⁻¹ * (H_num - C d_den * b) by
      dsimp [H]; rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd_ne, C_1, one_mul], hq]; ring
  have hA_monic : A.Monic := by
    rw [hA, show X ^ 3 - C E₁ * X ^ 2 + C E₂ * X - C E₃ =
      X ^ 3 + (-C E₁ * X ^ 2 + C E₂ * X - C E₃) by ring]; exact monic_X_pow_add (by compute_degree!)
  have h_quot : C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 =
      A * (C z₁ * X ^ 2 - C z₂ * X + C z₃) := by
    have hdiff : (C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) -
        A * (C z₁ * X ^ 2 - C z₂ * X + C z₃) =
        C (E₁ * z₃ + E₂ * z₂ + E₃ * z₁ - 2 * c₂ * c₀ - c₁ ^ 2) * X ^ 2 +
        C (-E₂ * z₃ - E₃ * z₂ + 20 * d_den ^ 2 - 2 * c₁ * c₀) * X +
        C (E₃ * z₃ + 25 * d_den ^ 2 - c₀ ^ 2) := by
      rw [hA, hH]; dsimp only [z₁, z₂, z₃]
      simp only [curvePoly45, polyF45, C_mul, C_add, C_sub, C_neg, C_pow, map_ofNat]; ring
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_sub hdvdA (dvd_mul_right A _))
      (by rw [show A.degree = (3 : WithBot ℕ) by rw [hA]; compute_degree!, hdiff]; compute_degree!))
  have hz1_ne : z₁ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne)
  let s₁' := z₂ / z₁; let s₂' := z₃ / z₁; let a_red : Polynomial ℚ := X ^ 2 - C s₁' * X + C s₂'
  have ha_red_monic : a_red.Monic := by
    rw [show a_red = X ^ 2 + (-C s₁' * X + C s₂') by dsimp only [a_red]; ring]
    exact monic_X_pow_add (by compute_degree!)
  have ha_red_deg : a_red.degree = (2 : WithBot ℕ) := by dsimp only [a_red]; compute_degree!
  have h_red_id : H ^ 2 - curvePoly45 ℚ = A * (C (-5 : ℚ) * a_red) := by
    have hz1_a : C z₁ * a_red = C z₁ * X ^ 2 - C z₂ * X + C z₃ := by
      dsimp only [a_red, s₁', s₂']
      simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hz1_ne]
    calc H ^ 2 - curvePoly45 ℚ
        = -C (d_den⁻¹ ^ 2) * (C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) := by
          dsimp only [H]; rw [mul_pow, ← C_pow, mul_sub, neg_mul, neg_mul,
            ← mul_assoc (C (d_den⁻¹ ^ 2)), ← C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd_ne),
            C_1, one_mul]; ring
      _ = A * ((-C (d_den⁻¹ ^ 2) * C z₁) * a_red) := by rw [h_quot, ← hz1_a]; ring
      _ = A * (C (-5 : ℚ) * a_red) := by
          rw [neg_mul, ← C_mul, ← C_neg, show -(d_den⁻¹ ^ 2 * z₁) = -5 by
            dsimp only [z₁]; field_simp [hd_ne]]
  let b_red : Polynomial ℚ := (-H) %ₘ a_red
  have hdvd_bred : a_red ∣ (-H) - b_red :=
    ⟨(-H) /ₘ a_red, by linear_combination -(modByMonic_add_div (-H) a_red)⟩
  have ha_dvd_F : a_red ∣ curvePoly45 ℚ - H ^ 2 :=
    ⟨-(C (-5 : ℚ) * A), by linear_combination -h_red_id⟩
  have hred_bred : IsReducedMumford45 a_red b_red :=
    ⟨ha_red_monic, by rw [natDegree_eq_of_degree_eq_some ha_red_deg],
      degree_modByMonic_lt (-H) ha_red_monic,
      sub_add_sub_cancel (curvePoly45 ℚ) ((-H) ^ 2) (b_red ^ 2) ▸
        dvd_add (by simpa [neg_sq] using ha_dvd_F : a_red ∣ curvePoly45 ℚ - (-H) ^ 2)
          (show a_red ∣ (-H) ^ 2 - b_red ^ 2 by
            rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hdvd_bred _)⟩
  have hp_sum : j45MumfordPair45 h_mum (D₁ + D₂) = (a_red, b_red) := by
    have h1 := j45_pair_spec h_mum D₁; have h2 := j45_pair_spec h_mum D₂
    obtain ⟨U₁, hU₁, hD₁⟩ := h1.2; obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
    obtain ⟨U_pos, hU_pos⟩ := mumford_unit h_mum a_red H ha_red_monic ha_dvd_F
    obtain ⟨U_red, hU_red⟩ := mumford_unit h_mum a_red (-H) ha_red_monic
      (by simpa [neg_sq] using ha_dvd_F)
    have hmk1 : mkCG ((U₁ * U₂) * U_pos) = 0 := mkCG_zero
      (fun h => one_ne_zero (congrArg QuadraticAlgebra.im h))
      (by rw [Units.val_mul, Units.val_mul, hU₁, hU₂, hU_pos, ← FractionalIdeal.coeIdeal_mul,
        ← FractionalIdeal.coeIdeal_mul, hcong _ _ H (dvd_sub_comm.mp (hdvd_scale _ _ hdvd1)),
        hcong _ _ H (dvd_sub_comm.mp (hdvd_scale _ _ hdvd2)),
        hcomp _ _ H h1.1.1 h2.1.1 (hmul ▸ ⟨-(C (-5 : ℚ) * a_red), by linear_combination -h_red_id⟩),
        hmul, hred_id_thm A a_red H (-5) hA_monic ha_red_monic (by norm_num) h_red_id])
    have hmk2 : mkCG (U_pos * U_red) = 0 := mkCG_zero
      (fun h => ha_red_monic.ne_zero (congrArg QuadraticAlgebra.re h))
      (by rw [Units.val_mul, hU_pos, hU_red, ← FractionalIdeal.coeIdeal_mul,
        h_mum.2.2.1 a_red H ha_red_monic ha_dvd_F])
    rw [mkCG_mul, mkCG_mul] at hmk1; rw [mkCG_mul] at hmk2
    exact j45_pair_eq h_mum hred_bred ⟨U_red, by rw [hU_red, hcong a_red (-H) b_red hdvd_bred],
      by rw [hD₁, hD₂]; exact eq_of_sub_eq_zero (by
        rw [show mkCG U₁ + mkCG U₂ - mkCG U_red =
          (mkCG U₁ + mkCG U₂ + mkCG U_pos) - (mkCG U_pos + mkCG U_red) by abel,
          hmk1, hmk2, sub_self])⟩
  let r_H : Polynomial ℚ := C (-((c₂ * s₁' + c₁) / d_den)) * X + C (-((c₀ - c₂ * s₂') / d_den))
  have hbred_eq : b_red = r_H := by
    have hdiv : -H = a_red * (-C (c₂ / d_den)) + r_H := by
      dsimp only [H, a_red, r_H]; rw [hH]
      simp only [div_eq_mul_inv, C_add, C_sub, C_neg, C_mul]; ring
    exact (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt
      ((show r_H - b_red = ((-H) - b_red) - a_red * (-C (c₂ / d_den)) by rw [hdiv]; ring) ▸
        dvd_sub hdvd_bred (dvd_mul_right a_red _))
      (lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt (by rw [ha_red_deg]; dsimp only [r_H]; compute_degree!)
          (degree_modByMonic_lt (-H) ha_red_monic))))).symm
  let v : Fin 4 → ℚ := rkummerRat45 a_red r_H
  have hv_def : v = ![1, s₁', s₂',
      (1 / 5 : ℚ) * (-((c₂ * s₁' + c₁) / d_den)) ^ 2 - s₁' * (s₁' ^ 2 - s₂' - 5)] :=
    rkummerRat45_quad s₁' s₂' _ _
  have hz_match : ∀ i : Fin 4, z₁ * v i = deg3ZVec d_den E₁ E₂ c₂ c₁ i := fun i => by
    rw [hv_def]; fin_cases i <;>
      (dsimp only [deg3ZVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, s₁', s₂', z₁, z₂, z₃]
       field_simp [hd_ne])
    ring1
  obtain ⟨_, α', hα'_pos, hα'_eq⟩ := j45_kummer_scale_prim_equiv.1 v (fun h0 => by
    have := congrFun h0 0; rw [hv_def] at this; simp at this)
  refine ⟨α' / z₁, div_ne_zero hα'_pos.ne' hz1_ne, fun i => ?_⟩
  rw [show rkummerMap45 h_mum (D₁ + D₂) = rkummerScaleInt45 v by
    dsimp only [rkummerMap45]; rw [hp_sum, hbred_eq], hα'_eq i, ← hz_match i]
  field_simp [hz1_ne]

private theorem biquad_deg1_deg1_algebra (u₁ u₂ y₁ y₂ : ℚ) (hne : u₁ ≠ u₂)
    (hy₁ : y₁ ^ 2 = (curvePoly45 ℚ).eval u₁) (hy₂ : y₂ ^ 2 = (curvePoly45 ℚ).eval u₂) :
    let a₁ := X - C u₁; let a₂ := X - C u₂; let A := a₁ * a₂
    let H_p := C ((y₁ - y₂) / (u₁ - u₂)) * X + C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    let H_m := C ((y₁ + y₂) / (u₁ - u₂)) * X + C ((-u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    (IsReducedMumford45 A H_p ∧ IsReducedMumford45 A H_m) ∧
    (a₁ ∣ H_p - C y₁ ∧ a₂ ∣ H_p - C y₂ ∧ a₁ ∣ H_m - C y₁ ∧ a₂ ∣ H_m - (-C y₂)) ∧
    (∀ i j : Fin 4,
      rkummerRat45 A H_p i * rkummerRat45 A H_m j + rkummerRat45 A H_p j * rkummerRat45 A H_m i =
        2 * (1 / (u₁ - u₂) ^ 2) *
          rkummerBiquad45 i j (rkummerRat45 a₁ (C y₁)) (rkummerRat45 a₂ (C y₂))) := by
  intro a₁ a₂ A H_p H_m
  have hd : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hA_eq : A = X ^ 2 - C (u₁ + u₂) * X + C (u₁ * u₂) := by
    dsimp only [A, a₁, a₂]; simp only [map_add, map_mul]; ring
  have hA_monic : A.Monic := (monic_X_sub_C u₁).mul (monic_X_sub_C u₂)
  have hA_deg : A.natDegree = 2 := by rw [hA_eq]; compute_degree!
  have hH_all : ∀ σ : ℚ, σ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      let H := C ((y₁ - σ) / (u₁ - u₂)) * X + C ((u₁ * σ - u₂ * y₁) / (u₁ - u₂))
      IsReducedMumford45 A H ∧ a₁ ∣ H - C y₁ ∧ a₂ ∣ H - C σ := by
    intro σ hσ H
    have h1 : H.eval u₁ = y₁ := by
      simp only [H, eval_add, eval_mul, eval_C, eval_X]; field_simp [hd]; ring
    have h2 : H.eval u₂ = σ := by
      simp only [H, eval_add, eval_mul, eval_C, eval_X]; field_simp [hd]; ring
    refine ⟨⟨hA_monic, by omega, by
        rw [degree_eq_natDegree hA_monic.ne_zero, hA_deg]; dsimp only [H]; compute_degree!,
        (isCoprime_X_sub_C hne.symm).mul_dvd
          (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, h1, hy₁, sub_self])
          (by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, h2, hσ, sub_self])⟩,
      by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, h1, sub_self],
      by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, h2, sub_self]⟩
  obtain ⟨hred_p, hd1p, hd2p⟩ := hH_all y₂ hy₂
  obtain ⟨hred_m, hd1m, hd2m⟩ := hH_all (-y₂) (by rw [neg_sq]; exact hy₂)
  have hHm_eq : C ((y₁ - -y₂) / (u₁ - u₂)) * X + C ((u₁ * -y₂ - u₂ * y₁) / (u₁ - u₂)) = H_m := by
    dsimp only [H_m]
    rw [show y₁ - -y₂ = y₁ + y₂ by ring, show u₁ * -y₂ - u₂ * y₁ = -u₁ * y₂ - u₂ * y₁ by ring]
  rw [hHm_eq] at hred_m hd1m hd2m; rw [map_neg] at hd2m
  refine ⟨⟨hred_p, hred_m⟩, ⟨hd1p, hd2p, hd1m, hd2m⟩, ?_⟩
  let s₁ := u₁ + u₂; let s₂ := u₁ * u₂; let c := s₁ * (s₁ ^ 2 - s₂ - 5)
  let z₃ := (1 / 5 : ℚ) * ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - c
  let w₃ := (1 / 5 : ℚ) * ((y₁ + y₂) / (u₁ - u₂)) ^ 2 - c
  let F1 := 5 * (u₁ ^ 5 - 5 * u₁ ^ 3 + 4 * u₁ + 5)
  let F2 := 5 * (u₂ ^ 5 - 5 * u₂ ^ 3 + 4 * u₂ + 5)
  have hy₁' : y₁ ^ 2 = F1 := hy₁.trans (curvePoly45_eval u₁)
  have hy₂' : y₂ ^ 2 = F2 := hy₂.trans (curvePoly45_eval u₂)
  have hz3w3_sum : z₃ + w₃ = (2 * (F1 + F2) - 10 * (u₁ - u₂) ^ 2 * c) / (5 * (u₁ - u₂) ^ 2) := by
    rw [← hy₁', ← hy₂']; dsimp only [z₃, w₃]; field_simp [hd]; ring
  have hz3w3_prod : z₃ * w₃ = ((F1 - F2) ^ 2 - 10 * (u₁ - u₂) ^ 2 * c * (F1 + F2) +
      25 * (u₁ - u₂) ^ 4 * c ^ 2) / (25 * (u₁ - u₂) ^ 4) := by
    rw [← hy₁', ← hy₂']; dsimp only [z₃, w₃]; field_simp [hd]; ring
  have h10 : ∀ i j : Fin 4, i ≤ j →
      (![1, s₁, s₂, z₃] : Fin 4 → ℚ) i * ![1, s₁, s₂, w₃] j +
      (![1, s₁, s₂, z₃] : Fin 4 → ℚ) j * ![1, s₁, s₂, w₃] i =
        2 * (1 / (u₁ - u₂) ^ 2) *
          rkummerBiquad45 i j ![0, 1, u₁, u₁ ^ 2] ![0, 1, u₂, u₂ ^ 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    all_goals
      dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45, rkummerB14_45,
        rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45, rkummerB34_45, rkummerB44_45,
        rkummerSymPair45, rkummerDiagPair45, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      try rw [show 1 * w₃ + z₃ * 1 = z₃ + w₃ by ring, hz3w3_sum]
      try rw [show s₁ * w₃ + z₃ * s₁ = s₁ * (z₃ + w₃) by ring, hz3w3_sum]
      try rw [show s₂ * w₃ + z₃ * s₂ = s₂ * (z₃ + w₃) by ring, hz3w3_sum]
      try rw [show z₃ * w₃ + z₃ * w₃ = 2 * (z₃ * w₃) by ring, hz3w3_prod]
      try dsimp only [F1, F2, c, s₁, s₂]
      field_simp [hd]; ring1
  intro i j
  rw [rkummerRat45_deg1, rkummerRat45_deg1, hA_eq, rkummerRat45_quad, rkummerRat45_quad]
  exact biquad45_symm_zw h10 i j

set_option maxHeartbeats 2000000 in
-- Main dispatch combining degree <= 1, shared-root, and coprime biquadratic cases.
theorem j45_kummer_biquadratic_deg_le_one (h_mum : J45MumfordRep ℚ)
    (hirred : Irreducible (polyF45 ℚ))
    (h_quartic : ∀ D : J45 ℚ, rkummerQuartic45 (rkummerMap45 h_mum D) = 0)
    (h_zero : ∀ D : J45 ℚ,
      (rkummerMap45 h_mum D = ![0, 0, 0, 1] ∨ rkummerMap45 h_mum D = -![0, 0, 0, 1]) ↔ D = 0)
    (h_neg : ∀ D : J45 ℚ, rkummerMap45 h_mum (-D) = rkummerMap45 h_mum D)
    (h_dup : ∀ D : J45 ℚ,
      rkummerMap45 h_mum ((2 : ℕ) • D) = rkummerPrimDouble45 (rkummerMap45 h_mum D) ∨
      rkummerMap45 h_mum ((2 : ℕ) • D) = -rkummerPrimDouble45 (rkummerMap45 h_mum D))
    (D₁ D₂ : J45 ℚ)
    (hcase : (j45MumfordPair45 h_mum D₁).1.natDegree ≤ 1 ∨
             (j45MumfordPair45 h_mum D₂).1.natDegree ≤ 1 ∨
             D₁ = D₂ ∨ D₁ = -D₂) :
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (D₁ + D₂) i : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) j : ℚ) +
       (rkummerMap45 h_mum (D₁ + D₂) j : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum D₁ t : ℚ))
          (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) := by
  let Target : J45 ℚ → J45 ℚ → Prop := fun A B =>
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (A + B) i : ℚ) * (rkummerMap45 h_mum (A - B) j : ℚ) +
       (rkummerMap45 h_mum (A + B) j : ℚ) * (rkummerMap45 h_mum (A - B) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum A t : ℚ))
          (fun t => (rkummerMap45 h_mum B t : ℚ))
  have htarget_symm : ∀ A B, Target B A → Target A B := fun A B ⟨lam, hlam⟩ => ⟨lam, fun i j => by
    rw [add_comm A B, show A - B = -(B - A) by abel, h_neg, biquad45_comm_xy]; exact hlam i j⟩
  have htarget_neg_right : ∀ A B, Target A (-B) → Target A B := fun A B ⟨lam, hlam⟩ =>
    ⟨lam, fun i j => by
      have h := hlam i j
      rw [show A + -B = A - B by abel, show A - -B = A + B by abel, h_neg B] at h; rw [← h]; ring⟩
  have htarget_of_scaled : ∀ (A B : J45 ℚ) (x y z w : Fin 4 → ℚ) (αx αy αz αw lam0 : ℚ),
      αx ≠ 0 → αy ≠ 0 →
      (∀ t, (rkummerMap45 h_mum A t : ℚ) = αx * x t) →
      (∀ t, (rkummerMap45 h_mum B t : ℚ) = αy * y t) →
      (∀ t, (rkummerMap45 h_mum (A + B) t : ℚ) = αz * z t) →
      (∀ t, (rkummerMap45 h_mum (A - B) t : ℚ) = αw * w t) →
      (∀ i j, z i * w j + z j * w i = 2 * lam0 * rkummerBiquad45 i j x y) → Target A B := by
    intro A B x y z w αx αy αz αw lam0 hαx hαy hx hy hz hw hid
    refine ⟨(αz * αw * lam0) / (αx ^ 2 * αy ^ 2), fun i j => ?_⟩
    rw [hz i, hw j, hz j, hw i, funext hx, funext hy, biquad45_scale,
      show (αz * z i) * (αw * w j) + (αz * z j) * (αw * w i) =
        αz * αw * (z i * w j + z j * w i) by ring, hid i j]
    field_simp [hαx, hαy]
  have hdiag_zero : ∀ A B : J45 ℚ, A = 0 ∨ B = 0 ∨ A = B ∨ A = -B → Target A B := by
    let e3Q : Fin 4 → ℚ := ![0, 0, 0, 1]
    have h0_sign : ∃ σ : ℚ, σ ^ 2 = 1 ∧ ∀ t, (rkummerMap45 h_mum 0 t : ℚ) = σ * e3Q t := by
      rcases (h_zero 0).mpr rfl with h | h
      · exact ⟨1, by norm_num, fun t => by rw [h, one_mul]; fin_cases t <;> simp [e3Q]⟩
      · exact ⟨-1, by norm_num, fun t => by rw [h]; fin_cases t <;> simp [e3Q]⟩
    have hzero_r : ∀ A : J45 ℚ, Target A 0 := fun A => by
      rcases h0_sign with ⟨σ, hσ, h0⟩
      refine ⟨1, fun i j => ?_⟩; rw [add_zero, sub_zero, funext h0]
      have hsc := biquad45_scale i j 1 σ (fun t => (rkummerMap45 h_mum A t : ℚ)) e3Q
      simp only [one_mul, one_pow, hσ, mul_one] at hsc; rw [hsc, biquad45_e3]; ring
    have hdiag : ∀ D : J45 ℚ, Target D D := fun D => by
      set k := rkummerMap45 h_mum D; set d := rkummerDelta45 k; set g := rkummerGcd45 d
      rcases h0_sign with ⟨σw, _, hw0⟩
      have hw : ∀ t, (rkummerMap45 h_mum (D - D) t : ℚ) = σw * e3Q t := by rw [sub_self]; exact hw0
      have hz_s : ∃ σz : ℚ, ∀ t,
          (rkummerMap45 h_mum (D + D) t : ℚ) = σz * (rkummerPrimDouble45 k t : ℚ) := by
        rw [← two_nsmul]; rcases h_dup D with h | h
        · exact ⟨1, fun t => by rw [h, one_mul]⟩
        · exact ⟨-1, fun t => by rw [h, Pi.neg_apply, Int.cast_neg]; ring⟩
      rcases hz_s with ⟨σz, hz⟩
      by_cases hg0 : g = 0
      · refine ⟨0, fun i j => ?_⟩
        rw [hz i, hz j, show rkummerPrimDouble45 k = 0 by
          simp only [rkummerPrimDouble45]; change (if g = 0 then (0 : Fin 4 → ℤ) else _) = 0
          rw [if_pos hg0]]; simp
      · have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
        have hprim : ∀ t, (rkummerPrimDouble45 k t : ℚ) = (d t : ℚ) / (g : ℚ) := fun t => by
          have hdvd : (g : ℤ) ∣ d t := Int.ofNat_dvd_left.mpr (by
            dsimp only [g, rkummerGcd45]; fin_cases t <;> first
              | exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
              | exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
              | exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
              | exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
          rw [show rkummerPrimDouble45 k t = d t / (g : ℤ) by
            simp only [rkummerPrimDouble45]
            change (if g = 0 then (0 : Fin 4 → ℤ) else fun i => d i / (g : ℤ)) t = _
            rw [if_neg hg0]]
          exact (eq_div_iff hgq).mpr (by rw [mul_comm]; exact_mod_cast Int.mul_ediv_cancel' hdvd)
        have hKQ : rkummerQuarticR45 (fun t => (k t : ℚ)) = 0 := by
          rw [show rkummerQuarticR45 (fun t => (k t : ℚ)) = (rkummerQuartic45 k : ℚ) by
            dsimp only [rkummerQuarticR45, rkummerQuartic45]; push_cast; rfl,
            h_quartic D, Int.cast_zero]
        dsimp only [rkummerQuarticR45] at hKQ
        have h10 : ∀ a b : Fin 4, a ≤ b → ((d a : ℚ) * e3Q b + (d b : ℚ) * e3Q a) =
            2 * rkummerBiquad45 a b (fun t => (k t : ℚ)) (fun t => (k t : ℚ)) := by
          intro a b hab; fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
          all_goals
            dsimp only [d, rkummerDelta45, rkummerDelta1_45, rkummerDelta2_45, rkummerDelta3_45,
              rkummerDelta4_45, rkummerBiquad45, rkummerB11_45, rkummerB12_45, rkummerB13_45,
              rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
              rkummerB34_45, rkummerB44_45, rkummerSymPair45, rkummerDiagPair45, e3Q,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            push_cast
          all_goals try ring1
          · linear_combination 2 * hKQ
          · linear_combination -4 * hKQ
          · linear_combination 10 * hKQ
        refine ⟨(σz * σw) / (g : ℚ), fun i j => ?_⟩
        rw [hz i, hz j, hprim i, hprim j, hw i, hw j]
        linear_combination ((σz * σw) / (g : ℚ)) * biquad45_symm_zw h10 i j
    intro A B h; rcases h with h | h | h | h
    · rw [h]; exact htarget_symm 0 B (hzero_r B)
    · rw [h]; exact hzero_r A
    · rw [h]; exact hdiag B
    · rw [h]; exact htarget_neg_right (-B) B (hdiag (-B))
  have hy_ne_zero : ∀ v y : ℚ, y ^ 2 = (curvePoly45 ℚ).eval v → y ≠ 0 := by
    intro v y hy hy0
    have hF0 : (polyF45 ℚ).eval v = 0 := by
      have : (curvePoly45 ℚ).eval v = 5 * (polyF45 ℚ).eval v := by simp [curvePoly45]
      rw [hy0, zero_pow (by norm_num)] at hy; linarith
    rcases dvd_iff_isRoot.mpr hF0 with ⟨q, hq⟩
    rcases hirred.isUnit_or_isUnit hq with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at this; omega
    · have hd := congrArg natDegree hq
      rw [show (polyF45 ℚ).natDegree = 5 by simp only [polyF45]; compute_degree!,
        natDegree_mul (X_sub_C_ne_zero v) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu] at hd; omega
  have hdeg0_eq_zero : ∀ D : J45 ℚ, (j45MumfordPair45 h_mum D).1.natDegree = 0 → D = 0 := by
    intro D h0
    have hrat : rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        fun i => ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℚ) := by
      ext i; simp only [rkummerRat45, h0, ↓reduceIte]; fin_cases i <;> rfl
    refine (h_zero D).mp (Or.inl ?_)
    simp only [rkummerMap45, hrat, rkummerScaleInt45, Rat.den_intCast, Rat.num_intCast, mul_one,
      Nat.div_one, Nat.cast_one, show rkummerGcd45 ![0, 0, 0, 1] = 1 by decide, one_ne_zero,
      ↓reduceIte, Int.ediv_one]
  have hdeg1_unpack : ∀ (p : Polynomial ℚ × Polynomial ℚ),
      IsReducedMumford45 p.1 p.2 → p.1.natDegree = 1 →
      let u := -p.1.coeff 0; let y := p.2.coeff 0
      p.1 = X - C u ∧ p.2 = C y ∧ y ^ 2 = (curvePoly45 ℚ).eval u ∧
      rkummerRat45 p.1 p.2 = ![0, 1, u, u ^ 2] := fun p hred hdeg1 => by
    have hp1 : p.1 = X - C (-p.1.coeff 0) := by rw [Monic.eq_X_add_C hred.1 hdeg1]; simp
    have hp2 : p.2 = C (p.2.coeff 0) := poly_deg_lt1_eq
      (by have := hred.2.2.1; rwa [degree_eq_natDegree hred.1.ne_zero, hdeg1] at this)
    have hy : (p.2.coeff 0) ^ 2 = (curvePoly45 ℚ).eval (-p.1.coeff 0) := by
      have hr := dvd_iff_isRoot.mp (hp1 ▸ hred.2.2.2)
      rw [IsRoot.def, hp2, eval_sub, eval_pow, eval_C] at hr; linarith
    exact ⟨hp1, hp2, hy, by simp only [rkummerRat45, hdeg1, one_ne_zero, ↓reduceIte]⟩
  have hk_scale : ∀ D : J45 ℚ, ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
      (rkummerMap45 h_mum D i : ℚ) =
        α * rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 i := fun D => by
    have hne : rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ≠ 0 := by
      have hle := (j45_pair_spec h_mum D).1.2.1; dsimp only [rkummerRat45]
      interval_cases (j45MumfordPair45 h_mum D).1.natDegree <;> intro h0
      · simpa using congrFun h0 3
      · simpa using congrFun h0 1
      · simpa using congrFun h0 0
    obtain ⟨_, α, hα, heq⟩ := j45_kummer_scale_prim_equiv.1 _ hne
    exact ⟨α, hα.ne', heq⟩
  have hsolve : ∀ (A B : J45 ℚ), A ≠ B → A ≠ -B →
      (j45MumfordPair45 h_mum B).1.natDegree ≤ 1 → Target A B := by
    intro A B hAB_ne hAB_neg hB_le1
    set pA := j45MumfordPair45 h_mum A; set pB := j45MumfordPair45 h_mum B
    have hA_red : IsReducedMumford45 pA.1 pA.2 := (j45_pair_spec h_mum A).1
    have hB_red : IsReducedMumford45 pB.1 pB.2 := (j45_pair_spec h_mum B).1
    by_cases hA0 : pA.1.natDegree = 0
    · exact hdiag_zero A B (Or.inl (hdeg0_eq_zero A hA0))
    by_cases hB0 : pB.1.natDegree = 0
    · exact hdiag_zero A B (Or.inr (Or.inl (hdeg0_eq_zero B hB0)))
    have hB_deg1 : pB.1.natDegree = 1 := by omega
    rcases hdeg1_unpack pB hB_red hB_deg1 with ⟨hpB_1, hpB_2, hy₂, hratB⟩
    set v := -pB.1.coeff 0; set y₂ := pB.2.coeff 0
    have hy₂_ne : y₂ ≠ 0 := hy_ne_zero v y₂ hy₂
    have hA_cases : pA.1.natDegree = 1 ∨ pA.1.natDegree = 2 := by have := hA_red.2.1; omega
    rcases hA_cases with hA_deg1 | hA_deg2
    · rcases hdeg1_unpack pA hA_red hA_deg1 with ⟨hpA_1, hpA_2, hy₁, hratA⟩
      set u₁ := -pA.1.coeff 0; set y₁ := pA.2.coeff 0
      have huv_ne : u₁ ≠ v := fun huv => by
        have hinj : ∀ X Y : J45 ℚ, j45MumfordPair45 h_mum X = j45MumfordPair45 h_mum Y → X = Y := by
          intro X Y hp; obtain ⟨U₁, hU₁, hX⟩ := (j45_pair_spec h_mum X).2
          obtain ⟨U₂, hU₂, hY⟩ := (j45_pair_spec h_mum Y).2
          have hU : U₁ = U₂ := Units.ext (by rw [hU₁, hU₂, hp]); rw [hX, hY, hU]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hy₁, huv, hy₂] : y₁ ^ 2 = y₂ ^ 2) with h | h
        · exact hAB_ne (hinj A B (Prod.ext (by rw [hpA_1, hpB_1, huv]) (by rw [hpA_2, hpB_2, h])))
        · exact hAB_neg (hinj A (-B) (by
            rw [j45_pair_neg]
            exact Prod.ext (by rw [hpA_1, hpB_1, huv]) (by rw [hpA_2, hpB_2, h, map_neg])))
      rcases biquad_deg1_deg1_algebra u₁ v y₁ y₂ huv_ne hy₁ hy₂ with
        ⟨⟨hred_p, hred_m⟩, ⟨hd1p, hd2p, hd1m, hd2m⟩, hid⟩
      have hpair_add := j45_pair_comp h_mum A B _ _ hred_p (by rw [hpA_1, hpB_1])
        (by rw [hpA_1, hpA_2]; exact hd1p) (by rw [hpB_1, hpB_2]; exact hd2p)
      have hpair_sub := (sub_eq_add_neg A B).symm ▸ j45_pair_comp h_mum A (-B) _ _ hred_m
        (by rw [hpA_1, j45_pair_neg]; dsimp only; rw [hpB_1]) (by rw [hpA_1, hpA_2]; exact hd1m)
        (by rw [j45_pair_neg]; dsimp only; rw [hpB_1, hpB_2]; exact hd2m)
      rcases hk_scale A with ⟨αx, hαx, hx⟩; rcases hk_scale B with ⟨αy, hαy, hy⟩
      rcases hk_scale (A + B) with ⟨αz, _, hz⟩; rcases hk_scale (A - B) with ⟨αw, _, hw⟩
      rw [hratA] at hx; rw [hratB] at hy; rw [hpair_add] at hz; rw [hpair_sub] at hw
      rw [rkummerRat45_deg1, rkummerRat45_deg1] at hid
      exact htarget_of_scaled A B _ _ _ _ αx αy αz αw (1 / (u₁ - v) ^ 2) hαx hαy hx hy hz hw hid
    · by_cases hav : pA.1.eval v = 0
      · have hpA_q := poly_monic_deg2_eq hA_red.1 hA_deg2
        let u : ℚ := -pA.1.coeff 1 - v
        have hpA_fac : pA.1 = (X - C v) * (X - C u) := by
          have hs2 : pA.1.coeff 0 = v * u := by
            have := hav; rw [hpA_q] at this
            simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
            dsimp only [u]; linarith
          rw [hpA_q, hs2, show -pA.1.coeff 1 = v + u by dsimp only [u]; ring, C_add, C_mul]; ring
        have hpA_v_sq : (pA.2.eval v) ^ 2 = y₂ ^ 2 := by
          have hr := dvd_iff_isRoot.mp (dvd_trans ⟨X - C u, hpA_fac⟩ hA_red.2.2.2)
          rw [IsRoot.def, eval_sub, eval_pow] at hr; linarith
        have hshared : ∀ (B' : J45 ℚ) (y₂' : ℚ), (j45MumfordPair45 h_mum B').1 = X - C v →
            (j45MumfordPair45 h_mum B').2 = C y₂' → y₂' ^ 2 = (curvePoly45 ℚ).eval v →
            y₂' ≠ 0 → pA.2.eval v = y₂' → Target A B' := by
          intro B' y₂' hpB'1 hpB'2 hy₂' hy₂'_ne hb1_v
          rcases hk_scale A with ⟨αx, hαx, hx⟩; rcases hk_scale B' with ⟨αy, hαy, hy⟩
          rcases hk_scale (A - B') with ⟨αw, _, hw⟩
          have hsub := j45_pair_sub h_mum A B' (X - C u) (monic_X_sub_C u)
            (by rw [natDegree_X_sub_C]; omega) (by rw [hpB'1]; exact hpA_fac)
            (by rw [hpB'1, hpB'2, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hb1_v, sub_self])
          rw [hpB'1, hpB'2, rkummerRat45_deg1] at hy
          rw [hsub] at hw; dsimp only at hw
          rw [modByMonic_X_sub_C_eq_C_eval, rkummerRat45_deg1] at hw
          by_cases huv : u = v
          · rcases j45_biquad_deg2_deg1_shared_double_algebra pA.1 pA.2 hA_red hA_deg2 v y₂'
                hy₂' hy₂'_ne (by rw [hpA_fac, huv, sq]) hb1_v with
              ⟨_, ⟨hd_ne, hAc⟩, hH, ⟨hd1, hd2, hdA⟩, _, hid⟩
            rcases j45_deg3_reduce h_mum A B' _ _ _ _ _ _ _ _ _ hAc hH hd_ne (by rw [hpB'1])
              hd1 (by rw [hpB'1, hpB'2]; exact hd2) hdA with ⟨αz, _, hz⟩
            rw [huv] at hw
            exact htarget_of_scaled A B' _ _ _ _ αx αy αz αw _ hαx hαy hx hy hz hw hid
          · rcases j45_biquad_deg2_deg1_shared_distinct_scaled_algebra pA.1 pA.2 hA_red hA_deg2
                u v y₂' huv hy₂' hy₂'_ne hpA_fac hb1_v with
              ⟨_, ⟨hd_ne, hAc⟩, hH, ⟨hd1, hd2, hdA⟩, _, hid⟩
            rcases j45_deg3_reduce h_mum A B' _ _ _ _ _ _ _ _ _ hAc hH hd_ne (by rw [hpB'1])
              hd1 (by rw [hpB'1, hpB'2]; exact hd2) hdA with ⟨αz, _, hz⟩
            exact htarget_of_scaled A B' _ _ _ _ αx αy αz αw _ hαx hαy hx hy hz hw hid
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpA_v_sq with hpos | hneg
        · exact hshared B y₂ hpB_1 hpB_2 hy₂ hy₂_ne hpos
        · exact htarget_neg_right A B (hshared (-B) (-y₂) (by rw [j45_pair_neg]; exact hpB_1)
            (by rw [j45_pair_neg, hpB_2, map_neg]) (by rw [neg_sq]; exact hy₂)
            (neg_ne_zero.mpr hy₂_ne) hneg)
      · rcases j45_biquad_deg2_deg1_coprime_algebra pA.1 pA.2 hA_red hA_deg2 v y₂ hy₂ hav with
          ⟨hA_cub, ⟨hHp, hHm⟩, ⟨hd1p, hd2p, hdAp⟩, ⟨hd1m, hd2m, hdAm⟩, hid⟩
        rcases j45_deg3_reduce h_mum A B _ _ _ _ _ _ _ _ _ hA_cub hHp hav
          (by rw [hpB_1]) hd1p (by rw [hpB_1, hpB_2]; exact hd2p) hdAp with ⟨αz, _, hz⟩
        have hsub := j45_deg3_reduce h_mum A (-B) _ _ _ _ _ _ _ _ _ hA_cub hHm hav
          (by rw [j45_pair_neg]; dsimp only; rw [hpB_1]) hd1m
          (by rw [j45_pair_neg]; dsimp only; rw [hpB_1, hpB_2]; exact hd2m) hdAm
        rw [← sub_eq_add_neg] at hsub; rcases hsub with ⟨αw, _, hw⟩
        rcases hk_scale A with ⟨αx, hαx, hx⟩; rcases hk_scale B with ⟨αy, hαy, hy⟩
        rw [hratB] at hy
        exact htarget_of_scaled A B _ _ _ _ αx αy αz αw _ hαx hαy hx hy hz hw hid
  by_cases hdiag : D₁ = D₂ ∨ D₁ = -D₂
  · exact hdiag_zero D₁ D₂ (Or.inr (Or.inr hdiag))
  · push Not at hdiag
    rcases hcase with h1 | h2 | h3 | h4
    · exact htarget_symm D₁ D₂ (hsolve D₂ D₁ hdiag.1.symm
        (fun h => hdiag.2 (by rw [h, neg_neg])) h1)
    · exact hsolve D₁ D₂ hdiag.1 hdiag.2 h2
    · exact absurd h3 hdiag.1
    · exact absurd h4 hdiag.2

end SingmastersConjecture
