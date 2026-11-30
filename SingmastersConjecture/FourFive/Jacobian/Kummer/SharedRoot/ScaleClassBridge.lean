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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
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
        4 * (polyF45 ℚ).eval r * rkummerRat45 a b i) :=
by
  have hb_symm_ij : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X Y = rkummerBiquad45 j i X Y := by
    intro i j X Y
    fin_cases i <;> fin_cases j <;> rfl
  have hb_symm_xy : ∀ (i j : Fin 4) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j X Y = rkummerBiquad45 i j Y X := by
    intro i j X Y
    have hSym : ∀ a b c d : Fin 4,
        rkummerSymPair45 X Y a b c d = rkummerSymPair45 Y X a b c d := fun _ _ _ _ => by
      dsimp only [rkummerSymPair45]; ring
    have hDiag : ∀ a b : Fin 4,
        rkummerDiagPair45 X Y a b = rkummerDiagPair45 Y X a b := fun _ _ => by
      dsimp only [rkummerDiagPair45]; ring
    have h11 : rkummerB11_45 X Y = rkummerB11_45 Y X := by
      dsimp only [rkummerB11_45]; simp only [hSym, hDiag]
    have h12 : rkummerB12_45 X Y = rkummerB12_45 Y X := by
      dsimp only [rkummerB12_45]; simp only [hSym, hDiag]
    have h13 : rkummerB13_45 X Y = rkummerB13_45 Y X := by
      dsimp only [rkummerB13_45]; simp only [hSym, hDiag]
    have h14 : rkummerB14_45 X Y = rkummerB14_45 Y X := by
      dsimp only [rkummerB14_45]; simp only [hSym, hDiag]
    have h22 : rkummerB22_45 X Y = rkummerB22_45 Y X := by
      dsimp only [rkummerB22_45]; simp only [hSym, hDiag]
    have h23 : rkummerB23_45 X Y = rkummerB23_45 Y X := by
      dsimp only [rkummerB23_45]; simp only [hSym, hDiag]
    have h24 : rkummerB24_45 X Y = rkummerB24_45 Y X := by
      dsimp only [rkummerB24_45]; simp only [hSym, hDiag]
    have h33 : rkummerB33_45 X Y = rkummerB33_45 Y X := by
      dsimp only [rkummerB33_45]; simp only [hSym, hDiag]
    have h34 : rkummerB34_45 X Y = rkummerB34_45 Y X := by
      dsimp only [rkummerB34_45]; simp only [hSym, hDiag]
    have h44 : rkummerB44_45 X Y = rkummerB44_45 Y X := by
      dsimp only [rkummerB44_45]; simp only [hSym, hDiag]
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, h11, h12, h13, h14, h22, h23, h24, h33, h34, h44]
  have hb_scale : ∀ (i j : Fin 4) (c₁ c₂ : ℚ) (X Y : Fin 4 → ℚ),
      rkummerBiquad45 i j (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerBiquad45 i j X Y := by
    intro i j c₁ c₂ X Y
    have hSym : ∀ a b c d : Fin 4,
        rkummerSymPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b c d =
          c₁ ^ 2 * c₂ ^ 2 * rkummerSymPair45 X Y a b c d := fun _ _ _ _ => by
      dsimp only [rkummerSymPair45]; ring
    have hDiag : ∀ a b : Fin 4,
        rkummerDiagPair45 (fun t => c₁ * X t) (fun t => c₂ * Y t) a b =
          c₁ ^ 2 * c₂ ^ 2 * rkummerDiagPair45 X Y a b := fun _ _ => by
      dsimp only [rkummerDiagPair45]; ring
    have h11 : rkummerB11_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB11_45 X Y := by
      dsimp only [rkummerB11_45]; simp only [hSym, hDiag]; ring
    have h12 : rkummerB12_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB12_45 X Y := by
      dsimp only [rkummerB12_45]; simp only [hSym, hDiag]; ring
    have h13 : rkummerB13_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB13_45 X Y := by
      dsimp only [rkummerB13_45]; simp only [hSym, hDiag]; ring
    have h14 : rkummerB14_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB14_45 X Y := by
      dsimp only [rkummerB14_45]; simp only [hSym, hDiag]; ring
    have h22 : rkummerB22_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB22_45 X Y := by
      dsimp only [rkummerB22_45]; simp only [hSym, hDiag]; ring
    have h23 : rkummerB23_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB23_45 X Y := by
      dsimp only [rkummerB23_45]; simp only [hSym, hDiag]; ring
    have h24 : rkummerB24_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB24_45 X Y := by
      dsimp only [rkummerB24_45]; simp only [hSym, hDiag]; ring
    have h33 : rkummerB33_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB33_45 X Y := by
      dsimp only [rkummerB33_45]; simp only [hSym, hDiag]; ring
    have h34 : rkummerB34_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB34_45 X Y := by
      dsimp only [rkummerB34_45]; simp only [hSym, hDiag]; ring
    have h44 : rkummerB44_45 (fun t => c₁ * X t) (fun t => c₂ * Y t) =
        c₁ ^ 2 * c₂ ^ 2 * rkummerB44_45 X Y := by
      dsimp only [rkummerB44_45]; simp only [hSym, hDiag]; ring
    fin_cases i <;> fin_cases j <;>
      simp only [rkummerBiquad45, h11, h12, h13, h14, h22, h23, h24, h33, h34, h44]
  have hq_hom : ∀ (c : ℚ) (X : Fin 4 → ℚ),
      rkummerQuarticR45 (fun t => c * X t) = c ^ 4 * rkummerQuarticR45 X := by
    intro c X
    dsimp only [rkummerQuarticR45]
    ring
  have hb_transfer : ∀ (x₀ y₀ z₀ w₀ : Fin 4 → ℚ) (κX κY κZ κW : Fin 4 → ℤ)
      (cX cY cZ cW lam₀ : ℚ),
      cX ≠ 0 → cY ≠ 0 →
      (∀ t : Fin 4, (κX t : ℚ) = cX * x₀ t) →
      (∀ t : Fin 4, (κY t : ℚ) = cY * y₀ t) →
      (∀ t : Fin 4, (κZ t : ℚ) = cZ * z₀ t) →
      (∀ t : Fin 4, (κW t : ℚ) = cW * w₀ t) →
      (∀ i j : Fin 4, z₀ i * w₀ j + z₀ j * w₀ i = 2 * lam₀ * rkummerBiquad45 i j x₀ y₀) →
      ∃ lam : ℚ, ∀ i j : Fin 4,
        (κZ i : ℚ) * (κW j : ℚ) + (κZ j : ℚ) * (κW i : ℚ) =
          2 * lam * rkummerBiquad45 i j (fun t => (κX t : ℚ)) (fun t => (κY t : ℚ)) := by
    intro x₀ y₀ z₀ w₀ κX κY κZ κW cX cY cZ cW lam₀ hcX hcY hX hY hZ hW hrel
    refine ⟨lam₀ * cZ * cW / (cX ^ 2 * cY ^ 2), fun i j => ?_⟩
    have hfX : (fun t => (κX t : ℚ)) = fun t => cX * x₀ t := funext hX
    have hfY : (fun t => (κY t : ℚ)) = fun t => cY * y₀ t := funext hY
    rw [hfX, hfY, hb_scale i j cX cY x₀ y₀, hZ i, hZ j, hW i, hW j]
    have hmul : (cZ * z₀ i) * (cW * w₀ j) + (cZ * z₀ j) * (cW * w₀ i) =
        cZ * cW * (z₀ i * w₀ j + z₀ j * w₀ i) := by ring
    rw [hmul, hrel i j]
    have hden : cX ^ 2 * cY ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcX) (pow_ne_zero 2 hcY)
    field_simp [hden]
  have hpair_spec : ∀ D : J45 ℚ,
      IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
      j45ClassOfIdeal D
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2) ∧
      rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ≠ 0 := by
    intro D
    have hspec := Classical.choose_spec (h_mum.2.2.2 D).exists
    change IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
      j45ClassOfIdeal D
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2) at hspec
    refine ⟨hspec.1, hspec.2, ?_⟩
    intro h0
    have hdeg : (j45MumfordPair45 h_mum D).1.natDegree ≤ 2 := hspec.1.2.1
    interval_cases hd : (j45MumfordPair45 h_mum D).1.natDegree
    · have h3 := congrFun h0 3
      simp [rkummerRat45, hd] at h3
    · have h1 := congrFun h0 1
      simp [rkummerRat45, hd] at h1
    · have h0' := congrFun h0 0
      simp [rkummerRat45, hd] at h0'
  have hcls_inj : ∀ (D₁ D₂ : J45 ℚ) (I : Ideal (CoordRing45 ℚ)),
      j45ClassOfIdeal D₁ I → j45ClassOfIdeal D₂ I → D₁ = D₂ := by
    rintro D₁ D₂ I ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩
    have hU : U₁ = U₂ := Units.ext (hU₁.trans hU₂.symm)
    rw [hU]
  have hcls_neg : ∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal a b) →
      j45ClassOfIdeal (-D) (j45MumfordIdeal a (-b)) := by
    rintro D a b ha hdiv ⟨U, hU, rfl⟩
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    let xEl : CoordRing45 ℚ := ⟨a, 0⟩
    have hxne : xEl ≠ 0 := fun h0 => ha.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hxmap : algebraMap (CoordRing45 ℚ) K xEl ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
    have hprod : j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {xEl} :=
      h_mum.2.2.1 a b ha hdiv
    have hmul_val :
        (j45MumfordIdeal a (-b) : FractionalIdeal S K) *
          ((U : FractionalIdeal S K) *
            FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹) = 1 := by
      rw [← mul_assoc, mul_comm (j45MumfordIdeal a (-b) : FractionalIdeal S K), hU,
        ← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hxmap,
        FractionalIdeal.spanSingleton_one]
    let V : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (j45MumfordIdeal a (-b) : FractionalIdeal S K)
        ((U : FractionalIdeal S K) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹)
        hmul_val
    have hcoe : ((U * V : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ideal.span {xEl} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
      rw [Units.val_mul, hU]
      change (j45MumfordIdeal a b : FractionalIdeal S K) *
          (j45MumfordIdeal a (-b) : FractionalIdeal S K) = _
      rw [← FractionalIdeal.coeIdeal_mul, hprod]
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U * V) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨xEl, hxne, rfl⟩
    have hadd0 : Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U) +
        Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) V) = 0 := by
      rw [← ofMul_mul, ← map_mul, hmk1, ofMul_one]
    exact ⟨V, rfl, (eq_neg_of_add_eq_zero_right hadd0).symm⟩
  have hcls_add : ∀ (D₁ D₂ : J45 ℚ) (I₁ I₂ : Ideal (CoordRing45 ℚ)),
      j45ClassOfIdeal D₁ I₁ → j45ClassOfIdeal D₂ I₂ →
      j45ClassOfIdeal (D₁ + D₂) (I₁ * I₂) := by
    rintro D₁ D₂ I₁ I₂ ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩
    refine ⟨U₁ * U₂, ?_, ?_⟩
    · rw [Units.val_mul, hU₁, hU₂, FractionalIdeal.coeIdeal_mul]
    · rw [map_mul, ofMul_mul]
  have hcls_strip : ∀ (D : J45 ℚ) (I : Ideal (CoordRing45 ℚ)) (c : CoordRing45 ℚ),
      c ≠ 0 → j45ClassOfIdeal D (I * Ideal.span {c}) → j45ClassOfIdeal D I := by
    rintro D I c hc ⟨U, hU, rfl⟩
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    let γ : K := algebraMap (CoordRing45 ℚ) K c
    have hγ : γ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
    have hmul_inv : FractionalIdeal.spanSingleton S γ⁻¹ * FractionalIdeal.spanSingleton S γ = 1 :=
        by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hγ,
        FractionalIdeal.spanSingleton_one]
    have hmul_val : FractionalIdeal.spanSingleton S γ * FractionalIdeal.spanSingleton S γ⁻¹ = 1 :=
        by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hγ,
        FractionalIdeal.spanSingleton_one]
    let Wc : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (FractionalIdeal.spanSingleton S γ⁻¹) (FractionalIdeal.spanSingleton S γ)
        hmul_inv
    let Vc : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (FractionalIdeal.spanSingleton S γ) (FractionalIdeal.spanSingleton S γ⁻¹)
        hmul_val
    have hVc_coe : (Vc : FractionalIdeal S K) =
        ((Ideal.span {c} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) :=
      (FractionalIdeal.coeIdeal_span_singleton c).symm
    have hVc_mk : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Vc = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hVc_coe).mpr ⟨c, hc, rfl⟩
    have hWV : Wc * Vc = 1 := by
      apply Units.ext
      change FractionalIdeal.spanSingleton S γ⁻¹ * FractionalIdeal.spanSingleton S γ = 1
      exact hmul_inv
    have hWc_mk : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Wc = 1 := by
      calc ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Wc =
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Wc * 1 := (mul_one _).symm
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Wc *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Vc := by rw [hVc_mk]
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (Wc * Vc) := (map_mul _ _ _).symm
        _ = 1 := by rw [hWV, map_one]
    refine ⟨U * Wc, ?_, ?_⟩
    · rw [Units.val_mul, hU, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
      change (I : FractionalIdeal S K) * FractionalIdeal.spanSingleton S γ *
          FractionalIdeal.spanSingleton S γ⁻¹ = _
      rw [mul_assoc, hmul_val, mul_one]
    · rw [map_mul, hWc_mk, mul_one]
  have hpair_of_cls : ∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      IsReducedMumford45 a b → j45ClassOfIdeal D (j45MumfordIdeal a b) →
      j45MumfordPair45 h_mum D = (a, b) := by
    intro D a b hred hcls
    exact (h_mum.2.2.2 D).unique (Classical.choose_spec (h_mum.2.2.2 D).exists) ⟨hred, hcls⟩
  have hpair_of_red : ∀ (D : J45 ℚ) (I : Ideal (CoordRing45 ℚ)) (a_red H : Polynomial ℚ),
      j45ClassOfIdeal D I → a_red.Monic → a_red.natDegree ≤ 2 →
      a_red ∣ curvePoly45 ℚ - H ^ 2 →
      I * j45MumfordIdeal a_red H = Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} →
      j45MumfordPair45 h_mum D = (a_red, (-H) %ₘ a_red) := by
    rintro D I a_red H ⟨U, hU, hD⟩ hm hdeg hdiv hprod
    let b_red : Polynomial ℚ := (-H) %ₘ a_red
    have hrem : b_red + a_red * ((-H) /ₘ a_red) = -H := Polynomial.modByMonic_add_div (-H) a_red
    have hdvd_rem : a_red ∣ (-H) - b_red := ⟨(-H) /ₘ a_red, by linear_combination -hrem⟩
    have hred : IsReducedMumford45 a_red b_red := by
      refine ⟨hm, hdeg, Polynomial.degree_modByMonic_lt (-H) hm, ?_⟩
      have hdvd_sq : a_red ∣ H ^ 2 - b_red ^ 2 := by
        rw [← neg_sq H, sq_sub_sq]
        exact dvd_mul_of_dvd_right hdvd_rem _
      have heq : curvePoly45 ℚ - b_red ^ 2 = (curvePoly45 ℚ - H ^ 2) + (H ^ 2 - b_red ^ 2) := by
        ring
      rw [heq]
      exact dvd_add hdiv hdvd_sq
    have hcong : j45MumfordIdeal a_red (-H) = j45MumfordIdeal a_red b_red := by
      rcases hdvd_rem with ⟨q, hq⟩
      apply le_antisymm <;> rw [j45MumfordIdeal, Ideal.span_le] <;> rintro z (rfl | rfl) <;>
          rw [SetLike.mem_coe]
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hsub := Ideal.sub_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a_red,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-b_red, 1⟩)))
          (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
            (Ideal.subset_span (Set.mem_insert (⟨a_red, 0⟩ : CoordRing45 ℚ) {⟨-b_red, 1⟩})))
        have heq : (⟨-b_red, 1⟩ : CoordRing45 ℚ) - ⟨a_red, 0⟩ * ⟨q, 0⟩ = ⟨-(-H), 1⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, add_zero]
            linear_combination hq
          · simp
        rwa [heq] at hsub
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hadd := Ideal.add_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a_red,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-(-H), 1⟩)))
          (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
            (Ideal.subset_span (Set.mem_insert (⟨a_red, 0⟩ : CoordRing45 ℚ) {⟨-(-H), 1⟩})))
        have heq : (⟨-(-H), 1⟩ : CoordRing45 ℚ) + ⟨a_red, 0⟩ * ⟨q, 0⟩ = ⟨-b_red, 1⟩ := by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
            linear_combination -hq
          · simp
        rwa [heq] at hadd
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    let yEl : CoordRing45 ℚ := ⟨-H, 1⟩
    let xEl : CoordRing45 ℚ := ⟨a_red, 0⟩
    have hyne : yEl ≠ 0 := fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0)
    have hxne : xEl ≠ 0 := fun h0 => hm.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hymap : algebraMap (CoordRing45 ℚ) K yEl ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hyne
    have hxmap : algebraMap (CoordRing45 ℚ) K xEl ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
    have hmul_UH : (j45MumfordIdeal a_red H : FractionalIdeal S K) *
        ((U : FractionalIdeal S K) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K yEl)⁻¹) = 1 := by
      rw [← mul_assoc, mul_comm (j45MumfordIdeal a_red H : FractionalIdeal S K), hU,
        ← FractionalIdeal.coeIdeal_mul, hprod, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hymap,
        FractionalIdeal.spanSingleton_one]
    let UH : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (j45MumfordIdeal a_red H : FractionalIdeal S K)
        ((U : FractionalIdeal S K) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K yEl)⁻¹)
        hmul_UH
    have hcanc : j45MumfordIdeal a_red H * j45MumfordIdeal a_red (-H) = Ideal.span {xEl} :=
      h_mum.2.2.1 a_red H hm hdiv
    have hmul_Ured : (j45MumfordIdeal a_red (-H) : FractionalIdeal S K) *
        ((UH : FractionalIdeal S K) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹) = 1 := by
      rw [← mul_assoc, mul_comm (j45MumfordIdeal a_red (-H) : FractionalIdeal S K)]
      change ((j45MumfordIdeal a_red H : FractionalIdeal S K) *
          (j45MumfordIdeal a_red (-H) : FractionalIdeal S K)) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹ = 1
      rw [← FractionalIdeal.coeIdeal_mul, hcanc, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hxmap,
        FractionalIdeal.spanSingleton_one]
    let Ured : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (j45MumfordIdeal a_red (-H) : FractionalIdeal S K)
        ((UH : FractionalIdeal S K) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹)
        hmul_Ured
    have hcoe_UH : ((U * UH : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ideal.span {yEl} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
      rw [Units.val_mul, hU]
      change (I : FractionalIdeal S K) * (j45MumfordIdeal a_red H : FractionalIdeal S K) = _
      rw [← FractionalIdeal.coeIdeal_mul, hprod]
    have hcoe_Ured : ((UH * Ured : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ideal.span {xEl} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
      rw [Units.val_mul]
      change (j45MumfordIdeal a_red H : FractionalIdeal S K) *
          (j45MumfordIdeal a_red (-H) : FractionalIdeal S K) = _
      rw [← FractionalIdeal.coeIdeal_mul, hcanc]
    have hmk_UH : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U * UH) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe_UH).mpr ⟨yEl, hyne, rfl⟩
    have hmk_Ured : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (UH * Ured) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe_Ured).mpr ⟨xEl, hxne, rfl⟩
    have hmk_eq : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U =
        ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured := by
      calc ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U =
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U * 1 := (mul_one _).symm
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (UH * Ured) := by rw [hmk_Ured]
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U *
          (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) UH *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured) := by rw [map_mul]
        _ = (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) UH) *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured := (mul_assoc _ _ _).symm
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U * UH) *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured := by rw [← map_mul]
        _ = 1 * ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured := by rw [hmk_UH]
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Ured := one_mul _
    have hcls_red : j45ClassOfIdeal D (j45MumfordIdeal a_red b_red) := by
      refine ⟨Ured, ?_, by rw [hD, hmk_eq]⟩
      change (j45MumfordIdeal a_red (-H) : FractionalIdeal S K) = _
      rw [hcong]
    exact hpair_of_cls D a_red b_red hred hcls_red
  have hrat_dist : ∀ (r u y_r y_u : ℚ), r ≠ u →
      y_r ^ 2 = (curvePoly45 ℚ).eval r → y_u ^ 2 = (curvePoly45 ℚ).eval u →
      let a := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)
      let b := Polynomial.C ((y_u - y_r) / (u - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C y_r
      IsReducedMumford45 a b ∧ b.eval r = y_r ∧ b.eval u = y_u ∧
      rkummerRat45 a b =
        ![1, r + u, r * u, ((y_u - y_r) / (u - r)) ^ 2 / 5 - (r + u) * ((r +
          u) ^ 2 - r * u - 5)] := by
    intro r u y_r y_u hru hyr hyu
    dsimp only
    set s : ℚ := (y_u - y_r) / (u - r)
    let a : Polynomial ℚ := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u)
    let b : Polynomial ℚ := Polynomial.C s * (Polynomial.X - Polynomial.C r) + Polynomial.C y_r
    have hur : u - r ≠ 0 := sub_ne_zero.mpr hru.symm
    have hbr : b.eval r = y_r := by simp [b]
    have hbu : b.eval u = y_u := by
      simp only [b, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, s]
      field_simp [hur]
      ring
    have ha_m : a.Monic := (Polynomial.monic_X_sub_C r).mul (Polynomial.monic_X_sub_C u)
    have ha_deg : a.natDegree = 2 := by
      dsimp only [a]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_sub_C_ne_zero u),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hb_deg : b.degree < a.degree := by
      rw [Polynomial.degree_eq_natDegree ha_m.ne_zero, ha_deg]
      refine (Polynomial.degree_lt_iff_coeff_zero b 2).mpr (fun m hm => ?_)
      dsimp only [b]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ m by omega, show m ≠ 0 by omega,
        ↓reduceIte, sub_zero, mul_zero, add_zero]
    have hcop : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u) := by
      refine ⟨Polynomial.C (u - r)⁻¹, -Polynomial.C (u - r)⁻¹, ?_⟩
      have hcc : Polynomial.C (u - r)⁻¹ * Polynomial.C (u - r) = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ hur, map_one]
      calc Polynomial.C (u - r)⁻¹ * (Polynomial.X - Polynomial.C r) +
            (-Polynomial.C (u - r)⁻¹) * (Polynomial.X - Polynomial.C u)
          = Polynomial.C (u - r)⁻¹ * (Polynomial.C u - Polynomial.C r) := by ring
        _ = Polynomial.C (u - r)⁻¹ * Polynomial.C (u - r) := by rw [map_sub]
        _ = 1 := hcc
    have hdvd_r : Polynomial.X - Polynomial.C r ∣ curvePoly45 ℚ - b ^ 2 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hbr, hyr, sub_self]
    have hdvd_u : Polynomial.X - Polynomial.C u ∣ curvePoly45 ℚ - b ^ 2 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, hbu, hyu, sub_self]
    have hdvd_a : a ∣ curvePoly45 ℚ - b ^ 2 := hcop.mul_dvd hdvd_r hdvd_u
    have ha_exp : a = Polynomial.X ^ 2 - Polynomial.C (r + u) * Polynomial.X +
        Polynomial.C (r * u) := by
      dsimp only [a]; rw [map_add, map_mul]; ring
    have hb_exp : b = Polynomial.C s * Polynomial.X + Polynomial.C (y_r - s * r) := by
      dsimp only [b]; rw [map_sub, map_mul]; ring
    have ha1 : a.coeff 1 = -(r + u) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha0 : a.coeff 0 = r * u := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hb1 : b.coeff 1 = s := by
      rw [hb_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
      norm_num
    have hrat_eq : rkummerRat45 a b =
        ![1, r + u, r * u, ((y_u - y_r) / (u - r)) ^ 2 / 5 - (r + u) * ((r +
          u) ^ 2 - r * u - 5)] := by
      have hd0 : a.natDegree ≠ 0 := by omega
      have hd1 : a.natDegree ≠ 1 := by omega
      have h1' : -(-(r + u)) = r + u := by ring
      have h3' : 1 / 5 * s ^ 2 - (r + u) * ((r + u) ^ 2 - r * u - 5) =
          ((y_u - y_r) / (u - r)) ^ 2 / 5 - (r + u) * ((r + u) ^ 2 - r * u - 5) := by
        dsimp only [s]; ring
      rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos ha_deg, ha1, ha0, hb1, h1']
      dsimp only
      rw [h3']
    exact ⟨⟨ha_m, ha_deg.le, hb_deg, hdvd_a⟩, hbr, hbu, hrat_eq⟩
  have hrat_dbl : ∀ (r y_r : ℚ), y_r ≠ 0 → y_r ^ 2 = (curvePoly45 ℚ).eval r →
      let a := (Polynomial.X - Polynomial.C r) ^ 2
      let b := Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) *
        (Polynomial.X - Polynomial.C r) + Polynomial.C y_r
      IsReducedMumford45 a b ∧ b.eval r = y_r ∧ Polynomial.X - Polynomial.C r ∣ b -
        Polynomial.C y_r ∧
      rkummerRat45 a b =
        ![1, 2 * r, r ^ 2,
          ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] ∧
      ∀ i : Fin 4, rkummerDeltaR45 ![0, 1, r, r ^ 2] i =
        4 * (polyF45 ℚ).eval r * rkummerRat45 a b i := by
    intro r y_r hyr hFr
    dsimp only
    let Fpr : ℚ := (curvePoly45 ℚ).derivative.eval r
    let s : ℚ := Fpr / (2 * y_r)
    let a : Polynomial ℚ := (Polynomial.X - Polynomial.C r) ^ 2
    let b : Polynomial ℚ := Polynomial.C s * (Polynomial.X - Polynomial.C r) + Polynomial.C y_r
    have h2yr : 2 * y_r ≠ 0 := mul_ne_zero (by norm_num) hyr
    have hbr : b.eval r = y_r := by simp [b]
    have hdvd_lin : Polynomial.X - Polynomial.C r ∣ b - Polynomial.C y_r :=
      ⟨Polynomial.C s, by dsimp only [b]; ring⟩
    have ha_m : a.Monic := (Polynomial.monic_X_sub_C r).pow 2
    have ha_deg : a.natDegree = 2 := by
      dsimp only [a]; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hb_deg : b.degree < a.degree := by
      rw [Polynomial.degree_eq_natDegree ha_m.ne_zero, ha_deg]
      refine (Polynomial.degree_lt_iff_coeff_zero b 2).mpr (fun m hm => ?_)
      dsimp only [b]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ m by omega, show m ≠ 0 by omega,
        ↓reduceIte, sub_zero, mul_zero, add_zero]
    have hF_eval : (curvePoly45 ℚ).eval r = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) := by
      simp [curvePoly45, polyF45]
    have hF_deriv_poly : (curvePoly45 ℚ).derivative =
        Polynomial.C 5 * (5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4) := by
      simp [curvePoly45, polyF45, map_ofNat]
      ring
    have hFpr_eq : Fpr = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) := by
      dsimp only [Fpr]
      rw [hF_deriv_poly]
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow]
    have hdvd_a : a ∣ curvePoly45 ℚ - b ^ 2 := by
      let Qtay : Polynomial ℚ :=
        Polynomial.C 5 * (Polynomial.X ^ 3 + Polynomial.C (2 * r) * Polynomial.X ^ 2 +
          Polynomial.C (3 * r ^ 2 - 5) * Polynomial.X + Polynomial.C (4 * r ^ 3 - 10 * r))
      refine ⟨Qtay - Polynomial.C (s ^ 2), ?_⟩
      have hFtay : curvePoly45 ℚ =
          Polynomial.C ((curvePoly45 ℚ).eval r) + Polynomial.C Fpr * (Polynomial.X -
            Polynomial.C r) +
            a * Qtay := by
        rw [hF_eval, hFpr_eq]
        simp only [curvePoly45, polyF45, a, Qtay, map_mul, map_add, map_sub, map_pow, map_ofNat]
        ring
      have h2ys : 2 * y_r * s = Fpr := mul_div_cancel₀ Fpr h2yr
      have hbsq : b ^ 2 = Polynomial.C (y_r ^ 2) + Polynomial.C Fpr * (Polynomial.X -
          Polynomial.C r) +
          a * Polynomial.C (s ^ 2) := by
        calc b ^ 2
            = Polynomial.C (s ^ 2) * a + Polynomial.C (2 * y_r * s) * (Polynomial.X -
              Polynomial.C r) +
                Polynomial.C (y_r ^ 2) := by
              dsimp only [a, b]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = Polynomial.C (y_r ^ 2) + Polynomial.C Fpr * (Polynomial.X - Polynomial.C r) +
                a * Polynomial.C (s ^ 2) := by rw [h2ys]; ring
      rw [hFtay, hbsq, hFr]
      ring
    have ha_exp : a = Polynomial.X ^ 2 - Polynomial.C (2 * r) * Polynomial.X +
        Polynomial.C (r ^ 2) := by
      dsimp only [a]; rw [map_mul, map_pow, map_ofNat]; ring
    have hb_exp : b = Polynomial.C s * Polynomial.X + Polynomial.C (y_r - s * r) := by
      dsimp only [b]; rw [map_sub, map_mul]; ring
    have ha1 : a.coeff 1 = -(2 * r) := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have ha0 : a.coeff 0 = r ^ 2 := by
      rw [ha_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hb1 : b.coeff 1 = s := by
      rw [hb_exp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
      norm_num
    have hrat_eq : rkummerRat45 a b =
        ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] := by
      have hd0 : a.natDegree ≠ 0 := by omega
      have hd1 : a.natDegree ≠ 1 := by omega
      have h1' : -(-(2 * r)) = 2 * r := by ring
      have h3' : 1 / 5 * s ^ 2 - (2 * r) * ((2 * r) ^ 2 - r ^ 2 - 5) =
          s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5) := by ring
      rw [rkummerRat45, if_neg hd0, if_neg hd1, if_pos ha_deg, ha1, ha0, hb1, h1']
      dsimp only
      rw [h3']
    refine ⟨⟨ha_m, ha_deg.le, hb_deg, hdvd_a⟩, hbr, hdvd_lin, hrat_eq, fun i => ?_⟩
    rw [hrat_eq]
    have hf_eval : (polyF45 ℚ).eval r = r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := by
      simp [polyF45]
    have h0 : rkummerDeltaR45 ![0, 1, r, r ^ 2] 0 =
        4 * (polyF45 ℚ).eval r * ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] 0 := by
      dsimp only [rkummerDeltaR45, rkummerDelta1R45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hf_eval]; ring
    have h1 : rkummerDeltaR45 ![0, 1, r, r ^ 2] 1 =
        4 * (polyF45 ℚ).eval r * ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] 1 := by
      dsimp only [rkummerDeltaR45, rkummerDelta2R45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hf_eval]; ring
    have h2 : rkummerDeltaR45 ![0, 1, r, r ^ 2] 2 =
        4 * (polyF45 ℚ).eval r * ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] 2 := by
      dsimp only [rkummerDeltaR45, rkummerDelta3R45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hf_eval]; ring
    have h3 : rkummerDeltaR45 ![0, 1, r, r ^ 2] 3 =
        4 * (polyF45 ℚ).eval r * ![1, 2 * r, r ^ 2, s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)] 3 := by
      have hf_ne : (polyF45 ℚ).eval r ≠ 0 := by
        intro h0
        apply hyr
        have : y_r ^ 2 = 0 := by rw [hFr, hF_eval, ← hf_eval, h0, mul_zero]
        exact eq_zero_of_pow_eq_zero this
      have hy2 : y_r ^ 2 = 5 * (polyF45 ℚ).eval r := by rw [hFr, hF_eval, hf_eval]
      have hterm : 4 * (polyF45 ℚ).eval r * (s ^ 2 / 5) = (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 := by
        have h_eq : s ^ 2 / 5 = 5 * (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 / (4 * y_r ^ 2) := by
          dsimp only [s]; rw [hFpr_eq]; ring
        rw [h_eq, hy2]
        field_simp [hf_ne]
      dsimp only [rkummerDeltaR45, rkummerDelta4R45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      calc 2272 * 0 ^ 4 + 1600 * 0 ^ 3 * 1 + 1120 * 0 ^ 3 * r - 1000 * 0 ^ 3 * r ^ 2 +
            560 * 0 ^ 2 * 1 ^ 2 + 1320 * 0 ^ 2 * 1 * r - 192 * 0 ^ 2 * 1 * r ^ 2 +
            192 * 0 ^ 2 * r ^ 2 - 400 * 0 ^ 2 * r * r ^ 2 + 40 * 0 ^ 2 * (r ^ 2) ^ 2 -
            200 * 0 * 1 ^ 2 * r ^ 2 + 200 * 0 * 1 * r ^ 2 - 80 * 0 * 1 * r * r ^ 2 +
            40 * 0 * 1 * (r ^ 2) ^ 2 + 80 * 0 * r ^ 3 - 40 * 0 * r ^ 2 * r ^ 2 +
            16 * 1 ^ 4 + 200 * 1 ^ 3 * r + 40 * 1 ^ 2 * r ^ 2 -
            80 * 1 ^ 2 * r * r ^ 2 - 40 * 1 * r ^ 3 - 48 * 1 * r ^ 2 * r ^ 2 +
            17 * r ^ 4 + 10 * r ^ 2 * (r ^ 2) ^ 2 + (r ^ 2) ^ 4
          = (5 * r ^ 4 - 15 * r ^ 2 + 4) ^ 2 -
              4 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) * (2 * r * (3 * r ^ 2 - 5)) := by ring
        _ = 4 * (polyF45 ℚ).eval r * (s ^ 2 / 5) -
              4 * (polyF45 ℚ).eval r * (2 * r * (3 * r ^ 2 - 5)) := by rw [hterm, hf_eval]
        _ = 4 * (polyF45 ℚ).eval r * (s ^ 2 / 5 - 2 * r * (3 * r ^ 2 - 5)) := by ring
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact ⟨hb_symm_ij, hb_symm_xy, hb_scale, hq_hom, hb_transfer, hpair_spec,
    hcls_inj, hcls_neg, hcls_add, hcls_strip, hpair_of_cls, hpair_of_red, hrat_dist, hrat_dbl⟩

end SingmastersConjecture
