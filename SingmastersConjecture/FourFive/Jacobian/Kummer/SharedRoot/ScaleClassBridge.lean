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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs

@[expose] public section

namespace SingmastersConjecture

section Helpers
open Polynomial
private lemma scb_class_of_mul_span {D : J45 ℚ} {I J : Ideal (CoordRing45 ℚ)} {x : CoordRing45 ℚ}
    (hx : x ≠ 0) (hI : j45ClassOfIdeal D I) (hprod : I * J = Ideal.span {x}) :
    j45ClassOfIdeal (-D) J := by
  rcases hI with ⟨U, hU, rfl⟩
  let S := nonZeroDivisors (CoordRing45 ℚ); let K := FractionRing (CoordRing45 ℚ)
  have hmul : (J : FractionalIdeal S K) * ((U : FractionalIdeal S K) *
      FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K x)⁻¹) = 1 := by
    rw [← mul_assoc, mul_comm (J : FractionalIdeal S K), hU, ← FractionalIdeal.coeIdeal_mul, hprod,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx),
      FractionalIdeal.spanSingleton_one]
  let V : (FractionalIdeal S K)ˣ := Units.mkOfMulEqOne _ _ hmul
  have hcoe : ((U * V : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
      ((Ideal.span {x} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
    rw [Units.val_mul, hU]; change (I : FractionalIdeal S K) * (J : FractionalIdeal S K) = _
    rw [← FractionalIdeal.coeIdeal_mul, hprod]
  refine ⟨V, rfl, (eq_neg_of_add_eq_zero_right ?_).symm⟩
  rw [← ofMul_mul, ← map_mul, (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨x, hx, rfl⟩, ofMul_one]
private lemma scb_mumfordIdeal_le {a b₁ b₂ : Polynomial ℚ} (h : a ∣ b₁ - b₂) :
    j45MumfordIdeal a b₁ ≤ j45MumfordIdeal a b₂ := by
  rcases h with ⟨q, hq⟩; rw [j45MumfordIdeal, Ideal.span_le]; rintro z (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · have hsub : (⟨-b₂, 1⟩ : CoordRing45 ℚ) - ⟨a, 0⟩ * ⟨q, 0⟩ ∈ j45MumfordIdeal a b₂ :=
      Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _ (Ideal.subset_span (by simp)))
    rwa [show (⟨-b₂, 1⟩ : CoordRing45 ℚ) - ⟨a, 0⟩ * ⟨q, 0⟩ = ⟨-b₁, 1⟩ from QuadraticAlgebra.ext
      (by simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, add_zero]
          linear_combination hq) (by simp)] at hsub
private lemma scb_rkummerRat45_quad (r₁ r₂ m c : ℚ) :
    rkummerRat45 ((X - C r₁) * (X - C r₂)) (C m * (X - C r₁) + C c) =
      ![1, r₁ + r₂, r₁ * r₂, (1 / 5 : ℚ) * m ^ 2 - (r₁ + r₂) * ((r₁ + r₂) ^ 2 - r₁ * r₂ - 5)] := by
  set a : Polynomial ℚ := (X - C r₁) * (X - C r₂); set b : Polynomial ℚ := C m * (X - C r₁) + C c
  have hdeg : a.natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have ha_exp : a = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    simp only [a, map_add, map_mul]; ring
  rw [rkummerRat45, if_neg (by omega), if_neg (by omega), if_pos hdeg,
    show a.coeff 1 = -(r₁ + r₂) by rw [ha_exp]; simp [coeff_X_pow],
    show a.coeff 0 = r₁ * r₂ by rw [ha_exp]; simp [coeff_X_pow, coeff_C],
    show b.coeff 1 = m by simp [b, coeff_X], neg_neg]
private lemma scb_deg_lin_lt2 (m c r : ℚ) : (C m * (X - C r) + C c).degree < (2 : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ 2).mpr fun k hk => by
    simp [coeff_X, coeff_C, show 1 ≠ k by omega, show k ≠ 0 by omega]
private lemma scb_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => by fin_cases i <;> assumption
private lemma scb_v (a b c d : ℚ) : ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧
    ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d := ⟨rfl, rfl, rfl, rfl⟩
end Helpers

theorem j45_kummer_biquad_scale_and_class_bridge (h_mum : J45MumfordRep ℚ) :
    (∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X Y = rkummerBiquad45 j i X Y) ∧
    (∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X Y = rkummerBiquad45 i j Y X) ∧
    (∀ (i j : Fin 4) (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y) ∧
    (∀ (c : ℚ) (X : Fin 4 → ℚ),
      rkummerQuarticR45 (fun t => c * X t) = c ^ 4 * rkummerQuarticR45 X) ∧
    (∀ (x₀ y₀ z₀ w₀ : Fin 4 → ℚ) (κX κY κZ κW : Fin 4 → ℤ)
      (cX cY cZ cW lam₀ : ℚ),
      cX ≠ 0 → cY ≠ 0 →
      (∀ t : Fin 4, (κX t : ℚ) = cX * x₀ t) →
      (∀ t : Fin 4, (κY t : ℚ) = cY * y₀ t) →
      (∀ t : Fin 4, (κZ t : ℚ) = cZ * z₀ t) →
      (∀ t : Fin 4, (κW t : ℚ) = cW * w₀ t) →
      (∀ i j : Fin 4, z₀ i * w₀ j + z₀ j * w₀ i = 2 * lam₀ * rkummerBiquad45 i j x₀ y₀) →
      ∃ lam : ℚ, ∀ i j : Fin 4,
        (κZ i : ℚ) * (κW j : ℚ) + (κZ j : ℚ) * (κW i : ℚ) =
          2 * lam * rkummerBiquad45 i j (fun t => (κX t : ℚ)) (fun t => (κY t : ℚ))) ∧
    (∀ D : J45 ℚ,
      IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
      j45ClassOfIdeal D
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2) ∧
      rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ≠ 0) ∧
    (∀ (D₁ D₂ : J45 ℚ) (I : Ideal (CoordRing45 ℚ)),
      j45ClassOfIdeal D₁ I → j45ClassOfIdeal D₂ I → D₁ = D₂) ∧
    (∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal a b) →
      j45ClassOfIdeal (-D) (j45MumfordIdeal a (-b))) ∧
    (∀ (D₁ D₂ : J45 ℚ) (I₁ I₂ : Ideal (CoordRing45 ℚ)),
      j45ClassOfIdeal D₁ I₁ → j45ClassOfIdeal D₂ I₂ →
      j45ClassOfIdeal (D₁ + D₂) (I₁ * I₂)) ∧
    (∀ (D : J45 ℚ) (I : Ideal (CoordRing45 ℚ)) (c : CoordRing45 ℚ),
      c ≠ 0 → j45ClassOfIdeal D (I * Ideal.span {c}) → j45ClassOfIdeal D I) ∧
    (∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      IsReducedMumford45 a b → j45ClassOfIdeal D (j45MumfordIdeal a b) →
      j45MumfordPair45 h_mum D = (a, b)) ∧
    (∀ (D : J45 ℚ) (I : Ideal (CoordRing45 ℚ)) (a_red H : Polynomial ℚ),
      j45ClassOfIdeal D I → a_red.Monic → a_red.natDegree ≤ 2 →
      a_red ∣ curvePoly45 ℚ - H ^ 2 →
      I * j45MumfordIdeal a_red H = Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} →
      j45MumfordPair45 h_mum D = (a_red, (-H) %ₘ a_red)) ∧
    (∀ (r u y_r y_u : ℚ), r ≠ u →
      y_r ^ 2 = (curvePoly45 ℚ).eval r → y_u ^ 2 = (curvePoly45 ℚ).eval u →
      let a := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)
      let b := Polynomial.C ((y_u - y_r) / (u - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C y_r
      IsReducedMumford45 a b ∧ b.eval r = y_r ∧ b.eval u = y_u ∧
      rkummerRat45 a b =
        ![1, r + u, r * u, ((y_u - y_r) / (u - r)) ^ 2 / 5 - (r + u) * ((r + u) ^ 2 - r * u - 5)]) ∧
    (∀ (r y_r : ℚ), y_r ≠ 0 → y_r ^ 2 = (curvePoly45 ℚ).eval r →
      let a := (Polynomial.X - Polynomial.C r) ^ 2
      let b := Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) *
        (Polynomial.X - Polynomial.C r) + Polynomial.C y_r
      IsReducedMumford45 a b ∧ b.eval r = y_r ∧ Polynomial.X - Polynomial.C r ∣ b -
        Polynomial.C y_r ∧
      rkummerRat45 a b =
        ![1, 2 * r, r ^ 2,
          ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] ∧
      ∀ i : Fin 4, rkummerDeltaR45 ![0, 1, r, r ^ 2] i =
        4 * (polyF45 ℚ).eval r * rkummerRat45 a b i) := by
  have hb_scale : ∀ (i j : Fin 4) (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := fun i j c₁ c₂ X Y => by
    have hS : ∀ a b c d, rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c d =
        c₁ ^ 2 * c₂ ^ 2 * rkummerSymPair45 X Y a b c d := fun _ _ _ _ => by
      dsimp only [rkummerSymPair45]; ring
    have hD : ∀ a b, rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
        c₁ ^ 2 * c₂ ^ 2 * rkummerDiagPair45 X Y a b := fun _ _ => by
      dsimp only [rkummerDiagPair45]; ring
    have hm : ∀ a b : ℚ, a * (c₁ ^ 2 * c₂ ^ 2 * b) = c₁ ^ 2 * c₂ ^ 2 * (a * b) := fun _ _ => by ring
    fin_cases i <;> fin_cases j <;> dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45,
      rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
      rkummerB34_45, rkummerB44_45] <;> simp only [hS, hD, hm, ← mul_add, ← mul_sub]
  have hcls_neg : ∀ (D : J45 ℚ) (a b : Polynomial ℚ), a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal a b) → j45ClassOfIdeal (-D) (j45MumfordIdeal a (-b)) :=
    fun _ _ _ ha hdiv hD => scb_class_of_mul_span
      (fun h0 => ha.ne_zero (congrArg QuadraticAlgebra.re h0)) hD (h_mum.2.2.1 _ _ ha hdiv)
  have hpair_of_cls : ∀ (D : J45 ℚ) (a b : Polynomial ℚ), IsReducedMumford45 a b →
      j45ClassOfIdeal D (j45MumfordIdeal a b) → j45MumfordPair45 h_mum D = (a, b) :=
    fun D _ _ hr hc =>
      (h_mum.2.2.2 D).unique (Classical.choose_spec (h_mum.2.2.2 D).exists) ⟨hr, hc⟩
  refine ⟨fun i j _ _ => by fin_cases i <;> fin_cases j <;> rfl, ?_, hb_scale,
    fun _ _ => by dsimp only [rkummerQuarticR45]; ring, ?_, ?_,
    fun _ _ _ ⟨U₁, hU₁, h1⟩ ⟨U₂, hU₂, h2⟩ =>
      h1.trans (by rw [Units.ext (hU₁.trans hU₂.symm)]; exact h2.symm),
    hcls_neg,
    fun _ _ _ _ ⟨U₁, h₁, hD₁⟩ ⟨U₂, h₂, hD₂⟩ => ⟨U₁ * U₂,
      by rw [Units.val_mul, h₁, h₂, FractionalIdeal.coeIdeal_mul],
      by rw [hD₁, hD₂, map_mul, ofMul_mul]⟩,
    ?_, hpair_of_cls, ?_, ?_, ?_⟩
  · intro i j X Y
    have hS : ∀ a b c d, rkummerSymPair45 X Y a b c d = rkummerSymPair45 Y X a b c d :=
      fun _ _ _ _ => by dsimp only [rkummerSymPair45]; ring
    have hD : ∀ a b, rkummerDiagPair45 X Y a b = rkummerDiagPair45 Y X a b :=
      fun _ _ => by dsimp only [rkummerDiagPair45]; ring
    fin_cases i <;> fin_cases j <;> dsimp only [rkummerBiquad45, rkummerB11_45, rkummerB12_45,
      rkummerB13_45, rkummerB14_45, rkummerB22_45, rkummerB23_45, rkummerB24_45, rkummerB33_45,
      rkummerB34_45, rkummerB44_45] <;> simp only [hS, hD]
  · intro x₀ y₀ z₀ w₀ κX κY κZ κW cX cY cZ cW lam₀ hcX hcY hX hY hZ hW hrel
    refine ⟨lam₀ * cZ * cW / (cX ^ 2 * cY ^ 2), fun i j => ?_⟩
    rw [show (fun t => (κX t : ℚ)) = fun t => cX * x₀ t from funext hX,
      show (fun t => (κY t : ℚ)) = fun t => cY * y₀ t from funext hY,
      hb_scale, hZ i, hZ j, hW i, hW j]
    have hden : cX ^ 2 * cY ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcX) (pow_ne_zero 2 hcY)
    field_simp [hden]; linear_combination cZ * cW * hrel i j
  · intro D
    have hspec := Classical.choose_spec (h_mum.2.2.2 D).exists
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hdeg : (j45MumfordPair45 h_mum D).1.natDegree ≤ 2 := hspec.1.2.1
    interval_cases hd : (j45MumfordPair45 h_mum D).1.natDegree
    · simpa [rkummerRat45, hd] using congrFun h0 3
    · simpa [rkummerRat45, hd] using congrFun h0 1
    · simpa [rkummerRat45, hd] using congrFun h0 0
  · rintro D I c hc ⟨U, hU, rfl⟩
    let S := nonZeroDivisors (CoordRing45 ℚ); let K := FractionRing (CoordRing45 ℚ)
    let γ : K := algebraMap (CoordRing45 ℚ) K c
    have hmul : FractionalIdeal.spanSingleton S γ * FractionalIdeal.spanSingleton S γ⁻¹ = 1 := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc),
        FractionalIdeal.spanSingleton_one]
    let Vc : (FractionalIdeal S K)ˣ := Units.mkOfMulEqOne _ _ hmul
    refine ⟨U * Vc⁻¹, ?_, by rw [map_mul, map_inv, show ClassGroup.mk K Vc = 1 from
      (ClassGroup.mk_eq_one_of_coe_ideal (FractionalIdeal.coeIdeal_span_singleton c).symm).mpr
        ⟨c, hc, rfl⟩, inv_one, mul_one]⟩
    rw [Units.val_mul, hU, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    change (I : FractionalIdeal S K) * FractionalIdeal.spanSingleton S γ *
      FractionalIdeal.spanSingleton S γ⁻¹ = _; rw [mul_assoc, hmul, mul_one]
  · intro D I a_red H hI hm hdeg hdiv hprod
    let b_red := (-H) %ₘ a_red
    have hrem : a_red ∣ (-H) - b_red :=
      ⟨(-H) /ₘ a_red, by linear_combination -(Polynomial.modByMonic_add_div (-H) a_red)⟩
    have hred : IsReducedMumford45 a_red b_red := ⟨hm, hdeg, Polynomial.degree_modByMonic_lt _ hm,
      (by ring : curvePoly45 ℚ - b_red ^ 2 = (curvePoly45 ℚ - H ^ 2) + (H ^ 2 - b_red ^ 2)) ▸
        dvd_add hdiv (by rw [← neg_sq H, sq_sub_sq]; exact dvd_mul_of_dvd_right hrem _)⟩
    have hcls := hcls_neg (-D) a_red H hm hdiv
      (scb_class_of_mul_span (fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0)) hI hprod)
    rw [neg_neg, le_antisymm (scb_mumfordIdeal_le hrem)
      (scb_mumfordIdeal_le (by simpa [neg_sub] using hrem.neg_right))] at hcls
    exact hpair_of_cls D a_red b_red hred hcls
  · open Polynomial in
    intro r u y_r y_u hru hyr hyu; dsimp only
    set s := (y_u - y_r) / (u - r); set a := (X - C r) * (X - C u); set b := C s * (X - C r) + C y_r
    have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
    have hbr : b.eval r = y_r := by simp [b]
    have hbu : b.eval u = y_u := by
      simp only [b, eval_add, eval_mul, eval_sub, eval_X, eval_C, s]; field_simp [hur]; ring
    have ha_m : a.Monic := (monic_X_sub_C r).mul (monic_X_sub_C u)
    have ha_deg : a.natDegree = 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero u),
        natDegree_X_sub_C, natDegree_X_sub_C]
    have hcop : IsCoprime (X - C r) (X - C u) := ⟨C (u - r)⁻¹, -C (u - r)⁻¹, by
      rw [← (by rw [← map_mul, inv_mul_cancel₀ hur, map_one] :
        C (u - r)⁻¹ * C (u - r) = (1 : Polynomial ℚ)), map_sub]; ring⟩
    refine ⟨⟨ha_m, ha_deg.le, by rw [degree_eq_natDegree ha_m.ne_zero, ha_deg]
                                 exact scb_deg_lin_lt2 s y_r r,
      hcop.mul_dvd (dvd_iff_isRoot.mpr (by simp [hbr, hyr]))
        (dvd_iff_isRoot.mpr (by simp [hbu, hyu]))⟩, hbr, hbu, ?_⟩
    convert scb_rkummerRat45_quad r u s y_r using 1; ext i; (fin_cases i <;> simp [s]); ring
  · open Polynomial in
    intro r y_r hyr hFr; dsimp only
    set Fpr := (curvePoly45 ℚ).derivative.eval r; set s := Fpr / (2 * y_r)
    set a := (X - C r) ^ 2; set b := C s * (X - C r) + C y_r
    have ha_m : a.Monic := (monic_X_sub_C r).pow 2; have ha_deg : a.natDegree = 2 := by simp [a]
    have hf_eval : (polyF45 ℚ).eval r = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := by simp [polyF45]
    have hF_eval : (curvePoly45 ℚ).eval r = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) := by
      simp [curvePoly45, hf_eval]
    have hFpr_eq : Fpr = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
      dsimp only [Fpr]
      rw [show (curvePoly45 ℚ).derivative = C 5 * (5 * X ^ 4 - 15 * X ^ 2 + 4) by
        simp [curvePoly45, polyF45, map_ofNat]; ring]; simp
    have hdvd_a : a ∣ curvePoly45 ℚ - b ^ 2 := by
      refine ⟨C 5 * (X ^ 3 + C (2 * r) * X ^ 2 + C (3 * r ^ 2 - 5) * X + C (4 * r ^ 3 - 10 * r)) -
        C (s ^ 2), ?_⟩
      simp only [curvePoly45, polyF45, a, b]
      rw [show (C s * (X - C r) + C y_r) ^ 2 = C (s ^ 2) * (X - C r) ^ 2 +
            C (2 * y_r * s) * (X - C r) + C (y_r ^ 2) by
          simp only [map_mul, map_pow, map_ofNat]; ring,
        show 2 * y_r * s = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) by
          rw [mul_div_cancel₀ Fpr (mul_ne_zero (by norm_num) hyr), hFpr_eq], hFr.trans hF_eval]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    have hrat : rkummerRat45 a b = ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] := by
      rw [show a = (X - C r) * (X - C r) by dsimp only [a]; rw [sq], scb_rkummerRat45_quad]
      ext i; fin_cases i <;> simp <;> ring
    refine ⟨⟨ha_m, ha_deg.le, by rw [degree_eq_natDegree ha_m.ne_zero, ha_deg]
                                 exact scb_deg_lin_lt2 s y_r r, hdvd_a⟩,
      by simp [b], ⟨C s, by dsimp only [b]; ring⟩, hrat, fun i => ?_⟩
    rw [hrat]; have hy2 : y_r ^ 2 = 5 * (polyF45 ℚ).eval r := by rw [hFr, hF_eval, hf_eval]
    have hf_ne : (polyF45 ℚ).eval r ≠ 0 := fun h0 =>
      hyr (eq_zero_of_pow_eq_zero (by rw [hy2, h0]; ring))
    revert i; refine scb_fin4 ?_ ?_ ?_ ?_
    · change rkummerDelta1R45 _ = _; simp only [rkummerDelta1R45, scb_v, hf_eval]; ring
    · change rkummerDelta2R45 _ = _; simp only [rkummerDelta2R45, scb_v, hf_eval]; ring
    · change rkummerDelta3R45 _ = _; simp only [rkummerDelta3R45, scb_v, hf_eval]; ring
    · have hterm : 4 * (polyF45 ℚ).eval r * (s ^ 2 / 5) = (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 := by
        rw [show s ^ 2 / 5 = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 / (4 * y_r ^ 2) by
          dsimp only [s]; rw [hFpr_eq]; ring, hy2]; field_simp [hf_ne]
      change rkummerDelta4R45 _ = _; simp only [rkummerDelta4R45, scb_v]
      linear_combination -hterm + 4 * (2 * r * (3 * r ^ 2 - 5)) * hf_eval

end SingmastersConjecture
