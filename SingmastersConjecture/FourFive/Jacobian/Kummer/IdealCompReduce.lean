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
theorem j45_mumford_ideal_comp_and_reduce (h_mum : J45MumfordRep ℚ) :
    (∀ a h₁ h₂ : Polynomial ℚ, a ∣ h₁ - h₂ →
      j45MumfordIdeal a h₁ = j45MumfordIdeal a h₂) ∧
    (∀ a₁ a₂ H : Polynomial ℚ, a₁.Monic → a₂.Monic →
      a₁ * a₂ ∣ curvePoly45 ℚ - H ^ 2 →
      j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H = j45MumfordIdeal (a₁ * a₂) H) ∧
    (∀ (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → ℓ ≠ 0 →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordIdeal A H * j45MumfordIdeal a_red H =
        Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)}) ∧
    (∀ (D : J45 ℚ) (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → a_red.natDegree ≤ 2 → ℓ ≠ 0 →
      j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 *
        j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        j45MumfordIdeal A H →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordPair45 h_mum ((2 : ℕ) • D) = (a_red, (-H) %ₘ a_red)) ∧
    (∀ (D : J45 ℚ) (A H : Polynomial ℚ),
      IsReducedMumford45 A H →
      j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 *
        j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        j45MumfordIdeal A H →
      j45MumfordPair45 h_mum ((2 : ℕ) • D) = (A, H)) :=
by
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let K := FractionRing (CoordRing45 ℚ)
  have h_cong : ∀ a h₁ h₂ : Polynomial ℚ, a ∣ h₁ - h₂ →
      j45MumfordIdeal a h₁ = j45MumfordIdeal a h₂ := by
    intro a h₁ h₂ hdvd
    rcases hdvd with ⟨q, hq⟩
    apply le_antisymm <;> rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_le] <;>
      rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hmem := Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
          (Set.mem_singleton (⟨-h₂, 1⟩ : CoordRing45 ℚ))))
        (Ideal.mul_mem_left _ (⟨q, 0⟩ : CoordRing45 ℚ)
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₂, 1⟩})))
      convert hmem using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination -hq
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
          sub_zero]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hmem := Ideal.add_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
          (Set.mem_singleton (⟨-h₁, 1⟩ : CoordRing45 ℚ))))
        (Ideal.mul_mem_left _ (⟨q, 0⟩ : CoordRing45 ℚ)
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₁, 1⟩})))
      convert hmem using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination hq
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
  have hunit : ∀ a b : Polynomial ℚ, a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      ∃ U : (FractionalIdeal S K)ˣ,
        (U : FractionalIdeal S K) = (j45MumfordIdeal a b : FractionalIdeal S K) := by
    intro a b ha hdiv
    have hane : (⟨a, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact ha.ne_zero (congrArg QuadraticAlgebra.re h0)
    set α : K := algebraMap (CoordRing45 ℚ) K ⟨a, 0⟩
    have hα : α ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
    let u_val : FractionalIdeal S K := (j45MumfordIdeal a b : FractionalIdeal S K)
    let u_inv : FractionalIdeal S K :=
      (j45MumfordIdeal a (-b) : FractionalIdeal S K) * FractionalIdeal.spanSingleton S α⁻¹
    have hmul : u_val * u_inv = 1 := by
      dsimp only [u_val, u_inv]
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 a b ha hdiv,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hα, FractionalIdeal.spanSingleton_one]
    exact ⟨Units.mkOfMulEqOne u_val u_inv hmul, rfl⟩
  have hsqueeze : ∀ (L₁ L₂ R₁ R₂ : Ideal (CoordRing45 ℚ)) (r : CoordRing45 ℚ),
      r ≠ 0 → L₁ ≤ R₁ → L₂ ≤ R₂ → R₁ * R₂ = Ideal.span {r} → L₁ * L₂ = Ideal.span {r} →
      L₁ = R₁ := by
    intro L₁ L₂ R₁ R₂ r hr_ne hL₁ hL₂ hR hL
    set ρ : K := algebraMap (CoordRing45 ℚ) K r
    have hρ : ρ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hr_ne
    set invρ : FractionalIdeal S K := FractionalIdeal.spanSingleton S ρ⁻¹
    have hR12 : (R₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ) = 1 := by
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hR,
        FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hρ, FractionalIdeal.spanSingleton_one]
    have hR21_ideal : R₂ * R₁ = Ideal.span {r} := by
      rw [@Ideal.mul_comm _ _ R₂ R₁, hR]
    have hR21 : (R₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ) = 1 := by
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hR21_ideal,
        FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hρ, FractionalIdeal.spanSingleton_one]
    have hL12 : (L₁ : FractionalIdeal S K) * ((L₂ : FractionalIdeal S K) * invρ) = 1 := by
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hL,
        FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        mul_inv_cancel₀ hρ, FractionalIdeal.spanSingleton_one]
    set X₁ : FractionalIdeal S K := (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ)
    set X₂ : FractionalIdeal S K := (L₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ)
    have hX₁_le : X₁ ≤ 1 := by
      calc X₁ = (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ) := rfl
        _ ≤ (R₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ) :=
            mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₁) _
        _ = 1 := hR12
    have hX₂_le : X₂ ≤ 1 := by
      calc X₂ = (L₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ) := rfl
        _ ≤ (R₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ) :=
            mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₂) _
        _ = 1 := hR21
    have hX12 : X₁ * X₂ = 1 := by
      have hcomm : X₁ * X₂ =
          ((L₁ : FractionalIdeal S K) * ((L₂ : FractionalIdeal S K) * invρ)) *
          ((R₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ)) := by
        dsimp only [X₁, X₂]
        ac_rfl
      rw [hcomm, hL12, hR12, one_mul]
    have hX₁_ge : 1 ≤ X₁ := by
      calc (1 : FractionalIdeal S K) = X₁ * X₂ := hX12.symm
        _ ≤ X₁ := mul_le_of_le_one_right (FractionalIdeal.zero_le X₁) hX₂_le
    have hX₁_eq : X₁ = 1 := le_antisymm hX₁_le hX₁_ge
    have hcoe_eq : (L₁ : FractionalIdeal S K) = (R₁ : FractionalIdeal S K) := by
      calc (L₁ : FractionalIdeal S K)
          = (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) *
            ((R₁ : FractionalIdeal S K) * invρ)) := by
            rw [hR21, mul_one]
        _ = X₁ * (R₁ : FractionalIdeal S K) := by
            dsimp only [X₁]
            ac_rfl
        _ = 1 * (R₁ : FractionalIdeal S K) := by rw [hX₁_eq]
        _ = (R₁ : FractionalIdeal S K) := one_mul _
    exact FractionalIdeal.coeIdeal_injective hcoe_eq
  have h_comp_le : ∀ p₁ p₂ h : Polynomial ℚ, p₁ * p₂ ∣ curvePoly45 ℚ - h ^ 2 →
      j45MumfordIdeal p₁ h * j45MumfordIdeal p₂ h ≤ j45MumfordIdeal (p₁ * p₂) h := by
    intro p₁ p₂ h hdiv
    rcases hdiv with ⟨q, hq⟩
    rw [j45MumfordIdeal, j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe]
    dsimp only
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have : (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = ⟨p₁ * p₂, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [this]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · have hmem := Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨q, 0⟩ : CoordRing45 ℚ)
          (Ideal.subset_span (Set.mem_insert (⟨p₁ * p₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩})))
        (Ideal.mul_mem_left _ (⟨-2 * h, 0⟩ : CoordRing45 ℚ)
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨p₁ * p₂, 0⟩ : CoordRing45 ℚ)
            (Set.mem_singleton (⟨-h, 1⟩ : CoordRing45 ℚ)))))
      convert hmem using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero,
          mul_one, add_zero]
        linear_combination hq
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
          mul_one, one_mul, add_zero]
        ring
  have h_comp : ∀ a₁ a₂ H : Polynomial ℚ, a₁.Monic → a₂.Monic →
      a₁ * a₂ ∣ curvePoly45 ℚ - H ^ 2 →
      j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H = j45MumfordIdeal (a₁ * a₂) H := by
    intro a₁ a₂ H ha₁ ha₂ hdiv
    have hdiv_neg : a₁ * a₂ ∣ curvePoly45 ℚ - (-H) ^ 2 := by simpa [neg_sq] using hdiv
    have hdiv₁ : a₁ ∣ curvePoly45 ℚ - H ^ 2 := dvd_trans (dvd_mul_right a₁ a₂) hdiv
    have hdiv₂ : a₂ ∣ curvePoly45 ℚ - H ^ 2 := dvd_trans (dvd_mul_left a₂ a₁) hdiv
    have hr_ne : (⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact (ha₁.mul ha₂).ne_zero (congrArg QuadraticAlgebra.re h0)
    have hL : (j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H) *
        (j45MumfordIdeal a₁ (-H) * j45MumfordIdeal a₂ (-H)) =
        Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := by
      let I₁ := j45MumfordIdeal a₁ H
      let I₂ := j45MumfordIdeal a₂ H
      let J₁ := j45MumfordIdeal a₁ (-H)
      let J₂ := j45MumfordIdeal a₂ (-H)
      have hreassoc : (I₁ * I₂) * (J₁ * J₂) = (I₁ * J₁) * (I₂ * J₂) := by
        calc (I₁ * I₂) * (J₁ * J₂)
            = I₁ * (I₂ * (J₁ * J₂)) := @Ideal.mul_assoc _ _ I₁ I₂ (J₁ * J₂)
          _ = I₁ * ((I₂ * J₁) * J₂) := by rw [← @Ideal.mul_assoc _ _ I₂ J₁ J₂]
          _ = I₁ * ((J₁ * I₂) * J₂) := by rw [@Ideal.mul_comm _ _ I₂ J₁]
          _ = I₁ * (J₁ * (I₂ * J₂)) := by rw [@Ideal.mul_assoc _ _ J₁ I₂ J₂]
          _ = (I₁ * J₁) * (I₂ * J₂) := (@Ideal.mul_assoc _ _ I₁ J₁ (I₂ * J₂)).symm
      have hprod_el : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hreassoc, h_mum.2.2.1 a₁ H ha₁ hdiv₁, h_mum.2.2.1 a₂ H ha₂ hdiv₂,
        Ideal.span_singleton_mul_span_singleton, hprod_el]
    exact hsqueeze _ _ _ _ ⟨a₁ * a₂, 0⟩ hr_ne
      (h_comp_le a₁ a₂ H hdiv) (h_comp_le a₁ a₂ (-H) hdiv_neg)
      (h_mum.2.2.1 (a₁ * a₂) H (ha₁.mul ha₂) hdiv) hL
  have h_red_le : ∀ (p₁ p₂ h : Polynomial ℚ) (w : CoordRing45 ℚ),
      (⟨-h, 1⟩ : CoordRing45 ℚ) * w = ⟨p₁ * p₂, 0⟩ →
      j45MumfordIdeal p₁ h * j45MumfordIdeal p₂ h ≤ Ideal.span {(⟨-h, 1⟩ : CoordRing45 ℚ)} := by
    intro p₁ p₂ h w hw
    rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe]
    dsimp only
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · have hprod : (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = w * ⟨-h, 1⟩ := by
        calc (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = ⟨p₁ * p₂, 0⟩ := by
              apply QuadraticAlgebra.ext <;> simp
          _ = ⟨-h, 1⟩ * w := hw.symm
          _ = w * ⟨-h, 1⟩ := mul_comm _ _
      rw [hprod]
      exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h_red : ∀ (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → ℓ ≠ 0 →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordIdeal A H * j45MumfordIdeal a_red H =
        Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} := by
    intro A a_red H ℓ hA ha_red hℓ hEq
    let z : CoordRing45 ℚ := ⟨-(Polynomial.C ℓ⁻¹ * H), -Polynomial.C ℓ⁻¹⟩
    let z' : CoordRing45 ℚ := ⟨-(Polynomial.C ℓ⁻¹ * (-H)), -Polynomial.C ℓ⁻¹⟩
    have hc_inv : Polynomial.C ℓ⁻¹ * Polynomial.C ℓ = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hℓ, map_one]
    have hc_mul_inv : Polynomial.C ℓ * Polynomial.C ℓ⁻¹ = (1 : Polynomial ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hℓ, map_one]
    have hz : (⟨-H, 1⟩ : CoordRing45 ℚ) * z = ⟨A * a_red, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, z]
        calc (-H) * -(Polynomial.C ℓ⁻¹ * H) + curvePoly45 ℚ * 1 * -Polynomial.C ℓ⁻¹
            = Polynomial.C ℓ⁻¹ * (H ^ 2 - curvePoly45 ℚ) := by ring
          _ = Polynomial.C ℓ⁻¹ * (A * (Polynomial.C ℓ * a_red)) := by rw [hEq]
          _ = (Polynomial.C ℓ⁻¹ * Polynomial.C ℓ) * (A * a_red) := by ring
          _ = A * a_red := by rw [hc_inv, one_mul]
      · simp only [QuadraticAlgebra.im_mul, z]; ring
    have hz' : (⟨-(-H), 1⟩ : CoordRing45 ℚ) * z' = ⟨A * a_red, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, z']
        calc (- -H) * -(Polynomial.C ℓ⁻¹ * -H) + curvePoly45 ℚ * 1 * -Polynomial.C ℓ⁻¹
            = Polynomial.C ℓ⁻¹ * (H ^ 2 - curvePoly45 ℚ) := by ring
          _ = Polynomial.C ℓ⁻¹ * (A * (Polynomial.C ℓ * a_red)) := by rw [hEq]
          _ = (Polynomial.C ℓ⁻¹ * Polynomial.C ℓ) * (A * a_red) := by ring
          _ = A * a_red := by rw [hc_inv, one_mul]
      · simp only [QuadraticAlgebra.im_mul, z']; ring
    have hH_eq : (⟨-(-H), 1⟩ : CoordRing45 ℚ) = ⟨-Polynomial.C ℓ, 0⟩ * z := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, z]
        calc - -H = (Polynomial.C ℓ * Polynomial.C ℓ⁻¹) * H := by rw [hc_mul_inv, one_mul, neg_neg]
          _ = (-Polynomial.C ℓ) * -(Polynomial.C ℓ⁻¹ * H) +
              curvePoly45 ℚ * 0 * -Polynomial.C ℓ⁻¹ := by ring
      · simp only [QuadraticAlgebra.im_mul, z]
        calc (1 : Polynomial ℚ) = Polynomial.C ℓ * Polynomial.C ℓ⁻¹ := hc_mul_inv.symm
          _ = (-Polynomial.C ℓ) * -Polynomial.C ℓ⁻¹ +
              0 * -(Polynomial.C ℓ⁻¹ * H) + 0 * 0 * -Polynomial.C ℓ⁻¹ := by ring
    have hL₂ : j45MumfordIdeal A (-H) * j45MumfordIdeal a_red (-H) ≤ Ideal.span {z} := by
      refine le_trans (h_red_le A a_red (-H) z' hz') ?_
      rw [Ideal.span_singleton_le_iff_mem, hH_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hR : Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} * Ideal.span {z} =
        Ideal.span {(⟨A * a_red, 0⟩ : CoordRing45 ℚ)} := by
      rw [Ideal.span_singleton_mul_span_singleton, hz]
    have hdivA : A ∣ curvePoly45 ℚ - H ^ 2 := ⟨-(Polynomial.C ℓ * a_red),
        by linear_combination -hEq⟩
    have hdiv_red : a_red ∣ curvePoly45 ℚ - H ^ 2 := ⟨-(Polynomial.C ℓ * A),
        by linear_combination -hEq⟩
    have hr_ne : (⟨A * a_red, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact (hA.mul ha_red).ne_zero (congrArg QuadraticAlgebra.re h0)
    have hL : (j45MumfordIdeal A H * j45MumfordIdeal a_red H) *
        (j45MumfordIdeal A (-H) * j45MumfordIdeal a_red (-H)) =
        Ideal.span {(⟨A * a_red, 0⟩ : CoordRing45 ℚ)} := by
      let I₁ := j45MumfordIdeal A H
      let I₂ := j45MumfordIdeal a_red H
      let J₁ := j45MumfordIdeal A (-H)
      let J₂ := j45MumfordIdeal a_red (-H)
      have hreassoc : (I₁ * I₂) * (J₁ * J₂) = (I₁ * J₁) * (I₂ * J₂) := by
        calc (I₁ * I₂) * (J₁ * J₂)
            = I₁ * (I₂ * (J₁ * J₂)) := @Ideal.mul_assoc _ _ I₁ I₂ (J₁ * J₂)
          _ = I₁ * ((I₂ * J₁) * J₂) := by rw [← @Ideal.mul_assoc _ _ I₂ J₁ J₂]
          _ = I₁ * ((J₁ * I₂) * J₂) := by rw [@Ideal.mul_comm _ _ I₂ J₁]
          _ = I₁ * (J₁ * (I₂ * J₂)) := by rw [@Ideal.mul_assoc _ _ J₁ I₂ J₂]
          _ = (I₁ * J₁) * (I₂ * J₂) := (@Ideal.mul_assoc _ _ I₁ J₁ (I₂ * J₂)).symm
      have hprod_el : (⟨A, 0⟩ : CoordRing45 ℚ) * ⟨a_red, 0⟩ = ⟨A * a_red, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rw [hreassoc, h_mum.2.2.1 A H hA hdivA, h_mum.2.2.1 a_red H ha_red hdiv_red,
        Ideal.span_singleton_mul_span_singleton, hprod_el]
    exact hsqueeze _ _ _ _ ⟨A * a_red, 0⟩ hr_ne
      (h_red_le A a_red H z hz) hL₂ hR hL
  have h_double_self : ∀ (D : J45 ℚ) (A H : Polynomial ℚ),
      IsReducedMumford45 A H →
      j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 *
        j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        j45MumfordIdeal A H →
      j45MumfordPair45 h_mum ((2 : ℕ) • D) = (A, H) := by
    intro D A H hred hsq
    rcases (Classical.choose_spec (h_mum.2.2.2 D).exists).2 with ⟨U_D, hU_D, hD⟩
    have hU_D' : (U_D : FractionalIdeal S K) =
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 :
          FractionalIdeal S K) := hU_D
    have h2D : (2 : ℕ) • D = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_D *
        U_D)) := by
      rw [two_nsmul, hD, ← ofMul_mul, ← map_mul]
    have hU2 : ((U_D * U_D : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        (j45MumfordIdeal A H : FractionalIdeal S K) := by
      rw [Units.val_mul, hU_D', ← FractionalIdeal.coeIdeal_mul, hsq]
    have hcls : j45ClassOfIdeal ((2 : ℕ) • D) (j45MumfordIdeal A H) := ⟨U_D * U_D, hU2, h2D⟩
    have hspec2 := Classical.choose_spec (h_mum.2.2.2 ((2 : ℕ) • D)).exists
    exact (h_mum.2.2.2 ((2 : ℕ) • D)).unique hspec2 ⟨hred, hcls⟩
  have h_double_red : ∀ (D : J45 ℚ) (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → a_red.natDegree ≤ 2 → ℓ ≠ 0 →
      j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 *
        j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 =
        j45MumfordIdeal A H →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordPair45 h_mum ((2 : ℕ) • D) = (a_red, (-H) %ₘ a_red) := by
    intro D A a_red H ℓ hA ha_red hdeg hℓ hsq hEq
    set b_red : Polynomial ℚ := (-H) %ₘ a_red
    have hdiv_pos : a_red ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C ℓ * A), by linear_combination -hEq⟩
    have hdiv_neg : a_red ∣ curvePoly45 ℚ - (-H) ^ 2 := by simpa [neg_sq] using hdiv_pos
    have hdvd_rem : a_red ∣ (-H) - b_red := by
      refine ⟨(-H) /ₘ a_red, ?_⟩
      have hdiv_eq := Polynomial.modByMonic_add_div (-H) a_red
      linear_combination -hdiv_eq
    have hred_pair : IsReducedMumford45 a_red b_red := by
      refine ⟨ha_red, hdeg, Polynomial.degree_modByMonic_lt (-H) ha_red, ?_⟩
      have hsq_diff : (-H) ^ 2 - b_red ^ 2 = (-H + b_red) * (-H - b_red) := sq_sub_sq (-H) b_red
      have hdvd_sq : a_red ∣ (-H) ^ 2 - b_red ^ 2 := by
        rw [hsq_diff]
        exact dvd_mul_of_dvd_right hdvd_rem _
      have heq_f : curvePoly45 ℚ - b_red ^ 2 =
          (curvePoly45 ℚ - (-H) ^ 2) + ((-H) ^ 2 - b_red ^ 2) := by
        ring
      rw [heq_f]
      exact dvd_add hdiv_neg hdvd_sq
    rcases (Classical.choose_spec (h_mum.2.2.2 D).exists).2 with ⟨U_D, hU_D, hD⟩
    have hU_D' : (U_D : FractionalIdeal S K) =
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 :
          FractionalIdeal S K) := hU_D
    rcases hunit a_red H ha_red hdiv_pos with ⟨U_pos, hU_pos⟩
    rcases hunit a_red (-H) ha_red hdiv_neg with ⟨U_red, hU_red⟩
    have hcoe_2D_pos : (((U_D * U_D) * U_pos : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S K) := by
      rw [Units.val_mul, Units.val_mul, hU_D', hU_pos, ← FractionalIdeal.coeIdeal_mul,
        ← FractionalIdeal.coeIdeal_mul, hsq, h_red A a_red H ℓ hA ha_red hℓ hEq]
    have hHne : (⟨-H, 1⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact one_ne_zero (congrArg QuadraticAlgebra.im h0)
    have hmk_2D_pos : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) ((U_D * U_D) * U_pos) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe_2D_pos).mpr ⟨⟨-H, 1⟩, hHne, rfl⟩
    have hmk_2D : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_D * U_D) =
        (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_pos)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      exact hmk_2D_pos
    have hcoe_pos_red : ((U_pos * U_red : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((Ideal.span {(⟨a_red, 0⟩ : CoordRing45 ℚ)} : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S K) := by
      rw [Units.val_mul, hU_pos, hU_red, ← FractionalIdeal.coeIdeal_mul,
        h_mum.2.2.1 a_red H ha_red hdiv_pos]
    have ha_ne : (⟨a_red, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h0
      exact ha_red.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hmk_pos_red : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_pos * U_red) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe_pos_red).mpr ⟨⟨a_red, 0⟩, ha_ne, rfl⟩
    have hmk_red : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red =
        (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_pos)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul]
      exact hmk_pos_red
    have h2D : (2 : ℕ) • D = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red) :=
        by
      rw [two_nsmul, hD, ← ofMul_mul, ← map_mul, hmk_2D, hmk_red]
    have hU_red_eq : (U_red : FractionalIdeal S K) =
        (j45MumfordIdeal a_red b_red : FractionalIdeal S K) := by
      rw [hU_red, h_cong a_red (-H) b_red hdvd_rem]
    have hcls : j45ClassOfIdeal ((2 : ℕ) • D) (j45MumfordIdeal a_red b_red) :=
      ⟨U_red, hU_red_eq, h2D⟩
    have hspec2 := Classical.choose_spec (h_mum.2.2.2 ((2 : ℕ) • D)).exists
    exact (h_mum.2.2.2 ((2 : ℕ) • D)).unique hspec2 ⟨hred_pair, hcls⟩
  exact ⟨h_cong, h_comp, h_red, h_double_red, h_double_self⟩

end SingmastersConjecture
