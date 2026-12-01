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
-- Mumford ideal congruence, composition, Cantor reduction, and doubling rules.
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
      j45MumfordPair45 h_mum ((2 : ℕ) • D) = (A, H)) := by
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let K := FractionRing (CoordRing45 ℚ)
  have h_cong_le : ∀ a h₁ h₂ : Polynomial ℚ, a ∣ h₁ - h₂ →
      j45MumfordIdeal a h₁ ≤ j45MumfordIdeal a h₂ := fun a h₁ h₂ ⟨q, hq⟩ => by
    rw [j45MumfordIdeal, Ideal.span_le]; rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have h1 : (⟨-h₂, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a h₂ :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h2 : (⟨a, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a h₂ :=
        Ideal.subset_span (Set.mem_insert _ _)
      convert Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ (⟨q, 0⟩ : CoordRing45 ℚ) h2) using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, add_zero]
        linear_combination -hq
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero,
          sub_zero]
  have h_cong : ∀ a h₁ h₂ : Polynomial ℚ, a ∣ h₁ - h₂ →
      j45MumfordIdeal a h₁ = j45MumfordIdeal a h₂ := fun a h₁ h₂ hd =>
    le_antisymm (h_cong_le a h₁ h₂ hd) (h_cong_le a h₂ h₁ (by simpa using dvd_neg.mpr hd))
  have hunit : ∀ a b : Polynomial ℚ, a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      ∃ U : (FractionalIdeal S K)ˣ,
        (U : FractionalIdeal S K) = (j45MumfordIdeal a b : FractionalIdeal S K) := by
    intro a b ha hdiv
    have hα : algebraMap (CoordRing45 ℚ) K ⟨a, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 =>
        ha.ne_zero (congrArg QuadraticAlgebra.re h0)
    refine ⟨Units.mkOfMulEqOne (j45MumfordIdeal a b : FractionalIdeal S K)
      ((j45MumfordIdeal a (-b) : FractionalIdeal S K) *
        FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K ⟨a, 0⟩)⁻¹) ?_, rfl⟩
    rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 a b ha hdiv,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ hα, FractionalIdeal.spanSingleton_one]
  have hsqueeze : ∀ (L₁ L₂ R₁ R₂ : Ideal (CoordRing45 ℚ)) (r : CoordRing45 ℚ),
      r ≠ 0 → L₁ ≤ R₁ → L₂ ≤ R₂ → R₁ * R₂ = Ideal.span {r} → L₁ * L₂ = Ideal.span {r} →
      L₁ = R₁ := by
    intro L₁ L₂ R₁ R₂ r hr_ne hL₁ hL₂ hR hL
    have hρ : algebraMap (CoordRing45 ℚ) K r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hr_ne
    set invρ : FractionalIdeal S K := FractionalIdeal.spanSingleton S
      (algebraMap (CoordRing45 ℚ) K r)⁻¹
    have hmul1 : ∀ A B : Ideal (CoordRing45 ℚ), A * B = Ideal.span {r} →
        (A : FractionalIdeal S K) * ((B : FractionalIdeal S K) * invρ) = 1 := fun A B hAB => by
      rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hAB, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hρ,
        FractionalIdeal.spanSingleton_one]
    have hR12 := hmul1 R₁ R₂ hR
    have hR21 := hmul1 R₂ R₁ (by rw [mul_comm, hR])
    have hL12 := hmul1 L₁ L₂ hL
    set X₁ : FractionalIdeal S K := (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ)
    set X₂ : FractionalIdeal S K := (L₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ)
    have hX₁_le : X₁ ≤ 1 :=
      hR12 ▸ mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₁) _
    have hX₂_le : X₂ ≤ 1 :=
      hR21 ▸ mul_le_mul_left ((FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₂) _
    have hX12 : X₁ * X₂ = 1 := by
      have : X₁ * X₂ = ((L₁ : FractionalIdeal S K) * ((L₂ : FractionalIdeal S K) * invρ)) *
          ((R₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ)) := by
        dsimp only [X₁, X₂]; ac_rfl
      rw [this, hL12, hR12, one_mul]
    have hX₁_eq : X₁ = 1 := le_antisymm hX₁_le
      (hX12 ▸ mul_le_of_le_one_right (FractionalIdeal.zero_le X₁) hX₂_le)
    have hcoe_eq : (L₁ : FractionalIdeal S K) = (R₁ : FractionalIdeal S K) :=
      calc (L₁ : FractionalIdeal S K)
          = (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) *
              ((R₁ : FractionalIdeal S K) * invρ)) := by rw [hR21, mul_one]
        _ = X₁ * (R₁ : FractionalIdeal S K) := by dsimp only [X₁]; ac_rfl
        _ = (R₁ : FractionalIdeal S K) := by rw [hX₁_eq, one_mul]
    exact FractionalIdeal.coeIdeal_injective hcoe_eq
  have hprod_pair : ∀ (a₁ a₂ H : Polynomial ℚ), a₁.Monic → a₂.Monic →
      a₁ ∣ curvePoly45 ℚ - H ^ 2 → a₂ ∣ curvePoly45 ℚ - H ^ 2 →
      (j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H) *
        (j45MumfordIdeal a₁ (-H) * j45MumfordIdeal a₂ (-H)) =
        Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := fun a₁ a₂ H ha₁ ha₂ hd₁ hd₂ => by
    have hre : (j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H) *
        (j45MumfordIdeal a₁ (-H) * j45MumfordIdeal a₂ (-H)) =
        (j45MumfordIdeal a₁ H * j45MumfordIdeal a₁ (-H)) *
        (j45MumfordIdeal a₂ H * j45MumfordIdeal a₂ (-H)) := by ac_rfl
    rw [hre, h_mum.2.2.1 a₁ H ha₁ hd₁, h_mum.2.2.1 a₂ H ha₂ hd₂,
      Ideal.span_singleton_mul_span_singleton,
      show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
        apply QuadraticAlgebra.ext <;> simp]
  have h_comp : ∀ a₁ a₂ H : Polynomial ℚ, a₁.Monic → a₂.Monic →
      a₁ * a₂ ∣ curvePoly45 ℚ - H ^ 2 →
      j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H = j45MumfordIdeal (a₁ * a₂) H := by
    have hle : ∀ p₁ p₂ h : Polynomial ℚ, p₁ * p₂ ∣ curvePoly45 ℚ - h ^ 2 →
        j45MumfordIdeal p₁ h * j45MumfordIdeal p₂ h ≤ j45MumfordIdeal (p₁ * p₂) h := by
      rintro p₁ p₂ h ⟨q, hq⟩
      rw [j45MumfordIdeal, j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]; dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [show (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = ⟨p₁ * p₂, 0⟩ by
          apply QuadraticAlgebra.ext <;> simp]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · exact Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · have h1 : (⟨p₁ * p₂, 0⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨p₁ * p₂, 0⟩ : CoordRing45 ℚ),
            ⟨-h, 1⟩} := Ideal.subset_span (Set.mem_insert _ _)
        have h2 : (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨p₁ * p₂, 0⟩ : CoordRing45 ℚ),
            ⟨-h, 1⟩} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        convert Ideal.add_mem _ (Ideal.mul_mem_left _ (⟨q, 0⟩ : CoordRing45 ℚ) h1)
          (Ideal.mul_mem_left _ (⟨-2 * h, 0⟩ : CoordRing45 ℚ) h2) using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, mul_one, add_zero]
          linear_combination hq
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul, mul_one,
            one_mul, add_zero]; ring
    intro a₁ a₂ H ha₁ ha₂ hdiv
    exact hsqueeze _ _ _ _ ⟨a₁ * a₂, 0⟩
      (fun h0 => (ha₁.mul ha₂).ne_zero (congrArg QuadraticAlgebra.re h0))
      (hle a₁ a₂ H hdiv) (hle a₁ a₂ (-H) (by simpa [neg_sq] using hdiv))
      (h_mum.2.2.1 (a₁ * a₂) H (ha₁.mul ha₂) hdiv)
      (hprod_pair a₁ a₂ H ha₁ ha₂ (dvd_trans (dvd_mul_right a₁ a₂) hdiv)
        (dvd_trans (dvd_mul_left a₂ a₁) hdiv))
  have h_red : ∀ (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → ℓ ≠ 0 →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordIdeal A H * j45MumfordIdeal a_red H =
        Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} := by
    have hle : ∀ (p₁ p₂ h : Polynomial ℚ) (w : CoordRing45 ℚ),
        (⟨-h, 1⟩ : CoordRing45 ℚ) * w = ⟨p₁ * p₂, 0⟩ →
        j45MumfordIdeal p₁ h * j45MumfordIdeal p₂ h ≤ Ideal.span {(⟨-h, 1⟩ : CoordRing45 ℚ)} := by
      intro p₁ p₂ h w hw
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]; dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [show (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = w * ⟨-h, 1⟩ by
          rw [mul_comm w, hw]; apply QuadraticAlgebra.ext <;> simp]
        exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    intro A a_red H ℓ hA ha_red hℓ hEq
    have hc_inv : Polynomial.C ℓ⁻¹ * Polynomial.C ℓ = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hℓ, map_one]
    have hmul_z : ∀ s : Polynomial ℚ, s ^ 2 = H ^ 2 →
        (⟨-s, 1⟩ : CoordRing45 ℚ) * ⟨-(Polynomial.C ℓ⁻¹ * s), -Polynomial.C ℓ⁻¹⟩ =
          ⟨A * a_red, 0⟩ := fun s hs => by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul]
        linear_combination Polynomial.C ℓ⁻¹ * (hs + hEq) + A * a_red * hc_inv
      · simp only [QuadraticAlgebra.im_mul]; ring
    let z : CoordRing45 ℚ := ⟨-(Polynomial.C ℓ⁻¹ * H), -Polynomial.C ℓ⁻¹⟩
    have hz : (⟨-H, 1⟩ : CoordRing45 ℚ) * z = ⟨A * a_red, 0⟩ := hmul_z H rfl
    have hL₂ : j45MumfordIdeal A (-H) * j45MumfordIdeal a_red (-H) ≤ Ideal.span {z} := by
      refine le_trans (hle A a_red (-H) _ (hmul_z (-H) (neg_sq H))) ?_
      rw [Ideal.span_singleton_le_iff_mem, show (⟨-(-H), 1⟩ : CoordRing45 ℚ) =
        ⟨-Polynomial.C ℓ, 0⟩ * z by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, z]; linear_combination -H * hc_inv
          · simp only [QuadraticAlgebra.im_mul, z]; linear_combination -hc_inv]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact hsqueeze _ _ _ _ ⟨A * a_red, 0⟩
      (fun h0 => (hA.mul ha_red).ne_zero (congrArg QuadraticAlgebra.re h0))
      (hle A a_red H z hz) hL₂ (by rw [Ideal.span_singleton_mul_span_singleton, hz])
      (hprod_pair A a_red H hA ha_red ⟨-(Polynomial.C ℓ * a_red), by linear_combination -hEq⟩
        ⟨-(Polynomial.C ℓ * A), by linear_combination -hEq⟩)
  refine ⟨h_cong, h_comp, h_red, ?_, ?_⟩
  · intro D A a_red H ℓ hA ha_red hdeg hℓ hsq hEq
    set b_red : Polynomial ℚ := (-H) %ₘ a_red
    have hdiv_pos : a_red ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C ℓ * A), by linear_combination -hEq⟩
    have hdiv_neg : a_red ∣ curvePoly45 ℚ - (-H) ^ 2 := by simpa [neg_sq] using hdiv_pos
    have hdvd_rem : a_red ∣ (-H) - b_red :=
      ⟨(-H) /ₘ a_red, by linear_combination -(Polynomial.modByMonic_add_div (-H) a_red)⟩
    have hred_pair : IsReducedMumford45 a_red b_red :=
      ⟨ha_red, hdeg, Polynomial.degree_modByMonic_lt (-H) ha_red, by
        have hsq' : a_red ∣ (-H) ^ 2 - b_red ^ 2 := by
          rw [sq_sub_sq]; exact dvd_mul_of_dvd_right hdvd_rem _
        simpa [sub_add_sub_cancel] using dvd_add hdiv_neg hsq'⟩
    rcases (Classical.choose_spec (h_mum.2.2.2 D).exists).2 with ⟨U_D, hU_D, hD⟩
    have hU_D' : (U_D : FractionalIdeal S K) =
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 :
          FractionalIdeal S K) := hU_D
    rcases hunit a_red H ha_red hdiv_pos with ⟨U_pos, hU_pos⟩
    rcases hunit a_red (-H) ha_red hdiv_neg with ⟨U_red, hU_red⟩
    have hmk1 : ∀ (X : (FractionalIdeal S K)ˣ) (x : CoordRing45 ℚ), x ≠ 0 →
        (X : FractionalIdeal S K) =
          ((Ideal.span {x} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) →
        ClassGroup.mk K X = 1 := fun X x hx hX =>
      (ClassGroup.mk_eq_one_of_coe_ideal hX).mpr ⟨x, hx, rfl⟩
    have hmk_2D : ClassGroup.mk K (U_D * U_D) = (ClassGroup.mk K U_pos)⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [← map_mul]
        exact hmk1 ((U_D * U_D) * U_pos) ⟨-H, 1⟩
          (fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0)) (by
            rw [Units.val_mul, Units.val_mul, hU_D', hU_pos, ← FractionalIdeal.coeIdeal_mul,
              ← FractionalIdeal.coeIdeal_mul, hsq, h_red A a_red H ℓ hA ha_red hℓ hEq])
    have hmk_red : ClassGroup.mk K U_red = (ClassGroup.mk K U_pos)⁻¹ :=
      eq_inv_of_mul_eq_one_right <| by
        rw [← map_mul]
        exact hmk1 (U_pos * U_red) ⟨a_red, 0⟩
          (fun h0 => ha_red.ne_zero (congrArg QuadraticAlgebra.re h0)) (by
            rw [Units.val_mul, hU_pos, hU_red, ← FractionalIdeal.coeIdeal_mul,
              h_mum.2.2.1 a_red H ha_red hdiv_pos])
    exact (h_mum.2.2.2 ((2 : ℕ) • D)).unique (Classical.choose_spec (h_mum.2.2.2 _).exists)
      ⟨hred_pair, ⟨U_red, by rw [hU_red, h_cong a_red (-H) b_red hdvd_rem],
        by rw [two_nsmul, hD, ← ofMul_mul, ← map_mul, hmk_2D, hmk_red]⟩⟩
  · intro D A H hred hsq
    rcases (Classical.choose_spec (h_mum.2.2.2 D).exists).2 with ⟨U_D, hU_D, hD⟩
    have hU_D' : (U_D : FractionalIdeal S K) =
        (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 :
          FractionalIdeal S K) := hU_D
    exact (h_mum.2.2.2 ((2 : ℕ) • D)).unique (Classical.choose_spec (h_mum.2.2.2 _).exists)
      ⟨hred, ⟨U_D * U_D, by rw [Units.val_mul, hU_D', ← FractionalIdeal.coeIdeal_mul, hsq],
        by rw [two_nsmul, hD, ← ofMul_mul, ← map_mul]⟩⟩

end SingmastersConjecture
