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

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem j45_cassels_halving_of_sq (h_mum : J45MumfordRep ℚ)
    [Fact (Irreducible (polyF45 ℚ))]
    (D : J45 ℚ) (a b : Polynomial ℚ)
    (hred : IsReducedMumford45 a b)
    (hcls : j45ClassOfIdeal D (j45MumfordIdeal a b))
    (hsq : ∃ γ : K45, (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a = γ ^ 2) :
    ∃ E : J45 ℚ, D = (2 : ℤ) • E :=
by
  rcases hred with ⟨ha_mon, ha_le2, hb_deg, hdvd⟩
  rcases hsq with ⟨γ, hγ⟩
  by_cases h0 : a.natDegree = 0
  · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha_mon h0
    rcases hcls with ⟨U_D, hU_D, hD⟩
    have h1_mem : (1 : CoordRing45 ℚ) ∈ j45MumfordIdeal a b := by
      have h1eq : (1 : CoordRing45 ℚ) = ⟨1, 0⟩ := QuadraticAlgebra.ext rfl rfl
      rw [h1eq, ha1]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hI_eq : j45MumfordIdeal a b = Ideal.span {(1 : CoordRing45 ℚ)} := by
      rw [Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one, Ideal.span_singleton_one]
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_D = 1 := by
      rw [ClassGroup.mk_eq_one_of_coe_ideal hU_D]
      exact ⟨1, one_ne_zero, hI_eq⟩
    refine ⟨0, ?_⟩
    rw [hD, hmk1, smul_zero]
    rfl
  have hhalve :
      ((∃ L : Polynomial ℚ, L.Monic ∧ a = L ^ 2) → ∃ E : J45 ℚ, D = (2 : ℤ) • E) ∧
      ((∃ (A₀ h : Polynomial ℚ) (c : ℚ),
          A₀.Monic ∧ c ≠ 0 ∧ a ∣ h + b ∧ curvePoly45 ℚ - h ^ 2 = Polynomial.C c * (A₀ ^ 2 * a)) →
        ∃ E : J45 ℚ, D = (2 : ℤ) • E) := by
    clear γ hγ hb_deg ha_le2 h0
    have hirred : Irreducible (polyF45 ℚ) := Fact.out
    have hsq_F : Squarefree (curvePoly45 ℚ) := by
      intro g hg
      apply hirred.squarefree g
      rcases hg with ⟨r, hr⟩
      refine ⟨Polynomial.C (5 : ℚ)⁻¹ * r, ?_⟩
      have hc5 : Polynomial.C (5 : ℚ)⁻¹ * (5 : Polynomial ℚ) = 1 := by
        rw [show (5 : Polynomial ℚ) = Polynomial.C (5 : ℚ) from rfl, ← map_mul]
        norm_num
      calc polyF45 ℚ = Polynomial.C (5 : ℚ)⁻¹ * (5 * polyF45 ℚ) := by
            rw [← mul_assoc, hc5, one_mul]
        _ = Polynomial.C (5 : ℚ)⁻¹ * (g * g * r) := by rw [← curvePoly45, hr]
        _ = g * g * (Polynomial.C (5 : ℚ)⁻¹ * r) := by ring
    have hmkUnit : ∀ (u h : Polynomial ℚ), u.Monic → u ∣ curvePoly45 ℚ - h ^ 2 →
        ∃ U : (FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
            (FractionRing (CoordRing45 ℚ)))ˣ,
          (U : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
            (FractionRing (CoordRing45 ℚ))) =
            (j45MumfordIdeal u h : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
              (FractionRing (CoordRing45 ℚ))) := by
      intro u h hu hdiv
      let xEl : CoordRing45 ℚ := ⟨u, 0⟩
      have hxne : xEl ≠ 0 := fun h0 => hu.ne_zero (congrArg QuadraticAlgebra.re h0)
      have hxmap : algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ)) xEl ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
      have hprod : j45MumfordIdeal u h * j45MumfordIdeal u (-h) = Ideal.span {xEl} :=
        h_mum.2.2.1 u h hu hdiv
      refine ⟨Units.mkOfMulEqOne
        (j45MumfordIdeal u h : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ)))
        (FractionalIdeal.spanSingleton (nonZeroDivisors (CoordRing45 ℚ))
            (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ)) xEl)⁻¹ *
          (j45MumfordIdeal u (-h) : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
            (FractionRing (CoordRing45 ℚ))))
        (by
          rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hprod,
            FractionalIdeal.coeIdeal_span_singleton,
              FractionalIdeal.spanSingleton_mul_spanSingleton,
            inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one]), rfl⟩
    have hmul_same_h : ∀ (u₁ u₂ h : Polynomial ℚ), u₁ * u₂ ∣ curvePoly45 ℚ - h ^ 2 →
        j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h = j45MumfordIdeal (u₁ * u₂) h := by
      intro u₁ u₂ h hdiv
      rcases hdiv with ⟨Q, hQ⟩
      apply le_antisymm
      · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [SetLike.mem_coe]
        dsimp only
        have h12 : (⟨u₁ * u₂, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal (u₁ * u₂) h :=
          Ideal.subset_span (Set.mem_insert _ _)
        have hh : (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal (u₁ * u₂) h :=
          Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · have : (⟨u₁, 0⟩ : CoordRing45 ℚ) * ⟨u₂, 0⟩ = ⟨u₁ * u₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [this]; exact h12
        · exact Ideal.mul_mem_left _ _ hh
        · exact Ideal.mul_mem_right _ _ hh
        · have hmem := Ideal.sub_mem (j45MumfordIdeal (u₁ * u₂) h)
            (Ideal.mul_mem_left _ (⟨Q, 0⟩ : CoordRing45 ℚ) h12)
            (Ideal.mul_mem_left _ (⟨2 * h, 0⟩ : CoordRing45 ℚ) hh)
          convert hmem using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub,
              mul_one, mul_zero, add_zero]
            linear_combination hQ
          · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub,
              mul_one, one_mul, mul_zero, zero_mul, add_zero]
            ring
      · rw [j45MumfordIdeal, Ideal.span_le]
        rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
        · have hprod := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert (⟨u₁, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
            (Ideal.subset_span (Set.mem_insert (⟨u₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
          have heq : (⟨u₁ * u₂, 0⟩ : CoordRing45 ℚ) = ⟨u₁, 0⟩ * ⟨u₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rwa [heq]
        · let J : Ideal (Polynomial ℚ) := Ideal.span ({u₁, u₂, 2 * h} : Set (Polynomial ℚ))
          have : J.IsPrincipal := IsPrincipalIdealRing.principal J
          let g : Polynomial ℚ := Submodule.IsPrincipal.generator J
          have hgen : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
          have hg_u₁ : g ∣ u₁ := Ideal.mem_span_singleton.mp (by
            rw [hgen]; exact Ideal.subset_span (Set.mem_insert _ _))
          have hg_u₂ : g ∣ u₂ := Ideal.mem_span_singleton.mp (by
            rw [hgen]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          have hg_2h : g ∣ 2 * h := Ideal.mem_span_singleton.mp (by
            rw [hgen]
            exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                (Set.mem_singleton _))))
          have hg_h : g ∣ h := by
            rcases hg_2h with ⟨k, hk⟩
            refine ⟨Polynomial.C (2 : ℚ)⁻¹ * k, ?_⟩
            have hc2 : Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) = 1 := by
              rw [show (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) from rfl, ← map_mul]
              norm_num
            calc h = Polynomial.C (2 : ℚ)⁻¹ * (2 * h) := by rw [← mul_assoc, hc2, one_mul]
              _ = Polynomial.C (2 : ℚ)⁻¹ * (g * k) := by rw [hk]
              _ = g * (Polynomial.C (2 : ℚ)⁻¹ * k) := by ring
          have hg2_F : g * g ∣ curvePoly45 ℚ := by
            have h1 : g * g ∣ curvePoly45 ℚ - h ^ 2 :=
              dvd_trans (mul_dvd_mul hg_u₁ hg_u₂) ⟨Q, hQ⟩
            have h2 : g * g ∣ h ^ 2 := by rw [sq]; exact mul_dvd_mul hg_h hg_h
            have hadd := dvd_add h1 h2
            rwa [sub_add_cancel] at hadd
          have hg_unit : IsUnit g := hsq_F g hg2_F
          have hJ_top : J = ⊤ := by rw [← hgen, Ideal.span_singleton_eq_top]; exact hg_unit
          have h1_mem : (1 : Polynomial ℚ) ∈
              Submodule.span (Polynomial ℚ) (insert u₁ ({u₂, 2 * h} : Set (Polynomial ℚ))) := by
            change (1 : Polynomial ℚ) ∈ J; rw [hJ_top]; trivial
          rw [Submodule.mem_span_insert] at h1_mem
          rcases h1_mem with ⟨α, w, hw, hαw⟩
          change w ∈ Ideal.span ({u₂, 2 * h} : Set (Polynomial ℚ)) at hw
          rw [Ideal.mem_span_pair] at hw
          rcases hw with ⟨β, δ, hβδ⟩
          have hbez : α * u₁ + β * u₂ + δ * (2 * h) = 1 := by
            rw [smul_eq_mul, ← hβδ] at hαw
            linear_combination -hαw
          have hu₁_mem : (⟨u₁, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₁ h :=
            Ideal.subset_span (Set.mem_insert _ _)
          have hh₁_mem : (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₁ h :=
            Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have hu₂_mem : (⟨u₂, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₂ h :=
            Ideal.subset_span (Set.mem_insert _ _)
          have hh₂_mem : (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₂ h :=
            Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have he1 : (⟨u₁, 0⟩ : CoordRing45 ℚ) * ⟨-h, 1⟩ ∈
              j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h := Ideal.mul_mem_mul hu₁_mem hh₂_mem
          have he2 : (⟨-h, 1⟩ : CoordRing45 ℚ) * ⟨u₂, 0⟩ ∈
              j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h := Ideal.mul_mem_mul hh₁_mem hu₂_mem
          have he0 : (⟨u₁, 0⟩ : CoordRing45 ℚ) * ⟨u₂, 0⟩ ∈
              j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h := Ideal.mul_mem_mul hu₁_mem hu₂_mem
          have he4 : (⟨-h, 1⟩ : CoordRing45 ℚ) * ⟨-h, 1⟩ ∈
              j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h := Ideal.mul_mem_mul hh₁_mem hh₂_mem
          have he3 := Ideal.sub_mem (j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h)
            (Ideal.mul_mem_left _ (⟨Q, 0⟩ : CoordRing45 ℚ) he0) he4
          have hcomb := Ideal.add_mem (j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h)
            (Ideal.add_mem _
              (Ideal.mul_mem_left _ (⟨α, 0⟩ : CoordRing45 ℚ) he1)
              (Ideal.mul_mem_left _ (⟨β, 0⟩ : CoordRing45 ℚ) he2))
            (Ideal.mul_mem_left _ (⟨δ, 0⟩ : CoordRing45 ℚ) he3)
          convert hcomb using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
              mul_one, mul_zero, zero_mul, add_zero]
            linear_combination h * hbez + δ * hQ
          · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
              mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
            linear_combination -hbez
    have hcong : ∀ (u h₁ b₁ : Polynomial ℚ), u ∣ h₁ + b₁ →
        j45MumfordIdeal u (-b₁) = j45MumfordIdeal u h₁ := by
      intro u h₁ b₁ hdiv
      rcases hdiv with ⟨t, ht⟩
      apply le_antisymm <;> rw [j45MumfordIdeal, Ideal.span_le] <;>
        rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hmem := Ideal.add_mem (j45MumfordIdeal u h₁)
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨u, 0⟩ : CoordRing45 ℚ)
            (Set.mem_singleton (⟨-h₁, 1⟩ : CoordRing45 ℚ))))
          (Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ)
            (Ideal.subset_span (Set.mem_insert (⟨u, 0⟩ : CoordRing45 ℚ) {⟨-h₁, 1⟩})))
        convert hmem using 1
        apply QuadraticAlgebra.ext <;> simp
        linear_combination ht
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hmem := Ideal.sub_mem (j45MumfordIdeal u (-b₁))
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨u, 0⟩ : CoordRing45 ℚ)
            (Set.mem_singleton (⟨-(-b₁), 1⟩ : CoordRing45 ℚ))))
          (Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ)
            (Ideal.subset_span (Set.mem_insert (⟨u, 0⟩ : CoordRing45 ℚ) {⟨-(-b₁), 1⟩})))
        convert hmem using 1
        apply QuadraticAlgebra.ext <;> simp
        linear_combination -ht
    have hprinc : ∀ (u h₁ : Polynomial ℚ) (c : ℚ), c ≠ 0 →
        curvePoly45 ℚ - h₁ ^ 2 = Polynomial.C c * u →
        j45MumfordIdeal u h₁ = Ideal.span {(⟨-h₁, 1⟩ : CoordRing45 ℚ)} := by
      intro u h₁ c hc hF
      apply le_antisymm
      · rw [j45MumfordIdeal, Ideal.span_le]
        rintro z (rfl | rfl)
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          refine ⟨⟨Polynomial.C c⁻¹ * h₁, Polynomial.C c⁻¹⟩, ?_⟩
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, neg_mul, mul_one]
            have hc1 : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial ℚ) := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one]
            calc u = Polynomial.C c⁻¹ * Polynomial.C c * u := by rw [hc1, one_mul]
              _ = Polynomial.C c⁻¹ * (curvePoly45 ℚ - h₁ ^ 2) := by rw [mul_assoc, hF]
              _ = -(h₁ * (Polynomial.C c⁻¹ * h₁)) + curvePoly45 ℚ * Polynomial.C c⁻¹ := by ring
          · simp only [QuadraticAlgebra.im_mul, one_mul, neg_mul]; ring
        · exact Ideal.subset_span (Set.mem_singleton _)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    constructor
    · rintro ⟨L, hL_mon, ha_sq⟩
      rcases hcls with ⟨U_D, hU_D, hD⟩
      have hL2_dvd : L * L ∣ curvePoly45 ℚ - b ^ 2 := by rwa [← sq, ← ha_sq]
      have hL_dvd : L ∣ curvePoly45 ℚ - b ^ 2 := dvd_trans (dvd_mul_right L L) hL2_dvd
      rcases hmkUnit L b hL_mon hL_dvd with ⟨U_E, hU_E⟩
      have hprod_I : j45MumfordIdeal L b * j45MumfordIdeal L b = j45MumfordIdeal a b := by
        rw [hmul_same_h L L b hL2_dvd, ← sq, ← ha_sq]
      have hU_eq : U_E * U_E = U_D := by
        apply Units.ext
        rw [Units.val_mul, hU_E, ← FractionalIdeal.coeIdeal_mul, hprod_I, ← hU_D]
      refine ⟨Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E), ?_⟩
      rw [hD, ← hU_eq, map_mul, two_zsmul]
      rfl
    · rintro ⟨A₀, h, c, hA₀_mon, hc, hdiv_hb, hF⟩
      rcases hcls with ⟨U_D, hU_D, hD⟩
      have hA2a_dvd : A₀ * A₀ * a ∣ curvePoly45 ℚ - h ^ 2 :=
        ⟨Polynomial.C c, by rw [hF, sq]; ring⟩
      have hA2_dvd : A₀ * A₀ ∣ curvePoly45 ℚ - h ^ 2 := dvd_trans (dvd_mul_right _ _) hA2a_dvd
      have hA_dvd : A₀ ∣ curvePoly45 ℚ - h ^ 2 := dvd_trans (dvd_mul_right _ _) hA2_dvd
      have ha_dvd_neg : a ∣ curvePoly45 ℚ - (-b) ^ 2 := by simpa [neg_sq] using hdvd
      rcases hmkUnit A₀ h hA₀_mon hA_dvd with ⟨U_E, hU_E⟩
      rcases hmkUnit a (-b) ha_mon ha_dvd_neg with ⟨U_Dbar, hU_Dbar⟩
      have hDDbar : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_D * U_Dbar) = 1 := by
        have hcoe : ((U_D * U_Dbar :
            (FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
              (FractionRing (CoordRing45 ℚ)))ˣ) :
              FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
                (FractionRing (CoordRing45 ℚ))) =
            ((j45MumfordIdeal a b * j45MumfordIdeal a (-b) : Ideal (CoordRing45 ℚ)) :
              FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
                (FractionRing (CoordRing45 ℚ))) := by
          rw [Units.val_mul, hU_D, hU_Dbar, FractionalIdeal.coeIdeal_mul]
        rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
        exact ⟨⟨a, 0⟩, fun h0 => ha_mon.ne_zero (congrArg QuadraticAlgebra.re h0),
          h_mum.2.2.1 a b ha_mon hdvd⟩
      have hEEDbar : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_E * U_E * U_Dbar) = 1 := by
        have hcoe : ((U_E * U_E * U_Dbar :
            (FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
              (FractionRing (CoordRing45 ℚ)))ˣ) :
              FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
                (FractionRing (CoordRing45 ℚ))) =
            ((j45MumfordIdeal A₀ h * j45MumfordIdeal A₀ h * j45MumfordIdeal a (-b) :
              Ideal (CoordRing45 ℚ)) :
              FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
                (FractionRing (CoordRing45 ℚ))) := by
          rw [Units.val_mul, Units.val_mul, hU_E, hU_Dbar,
            FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
        rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
        refine ⟨⟨-h, 1⟩, fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0), ?_⟩
        rw [hmul_same_h A₀ A₀ h hA2_dvd, hcong a h b hdiv_hb, hmul_same_h (A₀ * A₀) a h hA2a_dvd,
          ← sq, hprinc (A₀ ^ 2 * a) h c hc hF]
      rw [map_mul] at hDDbar
      rw [map_mul, map_mul] at hEEDbar
      have hmk_eq : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_D =
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E :=
        mul_right_cancel (hDDbar.trans hEEDbar.symm)
      refine ⟨Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E), ?_⟩
      rw [hD, hmk_eq, two_zsmul]
      rfl
  have h12 : a.natDegree = 1 ∨ a.natDegree = 2 := by omega
  rcases h12 with h1 | h2
  · rw [h1, pow_one] at hγ
    apply hhalve.2
    clear h_mum D hcls hhalve ha_le2 h0
    have hirred : Irreducible (polyF45 ℚ) := Fact.out
    have hdeg_f : (polyF45 ℚ).natDegree = 5 := by
      have hX5 : (Polynomial.X ^ 5 : Polynomial ℚ).natDegree = 5 := Polynomial.natDegree_X_pow 5
      have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 :=
          by
        compute_degree!
      have heq : polyF45 ℚ =
          Polynomial.X ^ 5 + (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
      exact hX5
    have hf_ne : polyF45 ℚ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega
    have hdeg_F : (curvePoly45 ℚ).natDegree = 5 := by
      have heq : curvePoly45 ℚ = Polynomial.C (5 : ℚ) * polyF45 ℚ := by
        simp only [curvePoly45, map_ofNat]
      rw [heq, Polynomial.natDegree_C_mul (by norm_num), hdeg_f]
    have hnot_sq_F : ∀ r : Polynomial ℚ, r ^ 2 ≠ curvePoly45 ℚ := by
      intro r hr
      have h := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_pow, hdeg_F] at h
      omega
    have hcop_f : IsCoprime a (polyF45 ℚ) := by
      have hndvd : ¬ (polyF45 ℚ ∣ a) := by
        intro hd; have := Polynomial.natDegree_le_of_dvd hd ha_mon.ne_zero; omega
      exact (hirred.coprime_iff_not_dvd.mpr hndvd).symm
    let pb := AdjoinRoot.powerBasis hf_ne
    have : Module.Finite ℚ K45 := pb.finite
    have : Module.Free ℚ K45 := Module.Free.of_basis pb.basis
    have hfinrank_K45 : Module.finrank ℚ K45 = 5 := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg_f]
    have haeval_zero : ∀ H : Polynomial ℚ, Polynomial.aeval theta45 H = 0 ↔ polyF45 ℚ ∣ H := by
      intro H
      have hmk : Polynomial.aeval theta45 H = AdjoinRoot.mk (polyF45 ℚ) H := by
        rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def]
        exact congrArg (fun f => Polynomial.eval₂ f (AdjoinRoot.root (polyF45 ℚ)) H)
          (RingHom.ext_rat _ _)
      rw [hmk, AdjoinRoot.mk_eq_zero]
    have haeval_F : Polynomial.aeval theta45 (curvePoly45 ℚ) = 0 := by
      have hf0 : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := (haeval_zero _).mpr dvd_rfl
      simp [curvePoly45, hf0]
    let u : ℚ := -a.coeff 0
    let y₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X - Polynomial.C u := by
      ext n
      rcases n with _ | _ | n
      · simp [u]
      · have hc1 : a.coeff 1 = 1 := by rw [← h1]; exact ha_mon.coeff_natDegree
        simp [hc1]
      · have hcn : a.coeff (n + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hcn, Polynomial.coeff_X]
    have hb_eq : b = Polynomial.C y₀ := by
      have ha_deg_eq : a.degree = (1 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, h1]; rfl
      rw [ha_deg_eq] at hb_deg
      ext n
      rcases n with _ | n
      · simp [y₀]
      · have hcn : b.coeff (n + 1) = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero b 1).mp hb_deg (n + 1) (by omega)
        simp [hcn]
    let polyA : (Fin 3 → ℚ) → Polynomial ℚ := fun α =>
      Polynomial.C (α 0) + Polynomial.C (α 1) * Polynomial.X + Polynomial.C (α 2) * Polynomial.X ^ 2
    let polyP : (Fin 3 → ℚ) → Polynomial ℚ := fun β =>
      Polynomial.C (β 0) + Polynomial.C (β 1) * Polynomial.X + Polynomial.C (β 2) * Polynomial.X ^ 2
    let L₁ : ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) →ₗ[ℚ] (K45 × ℚ) :=
      { toFun := fun x =>
          (Polynomial.aeval theta45 (polyP x.2.1) - γ * Polynomial.aeval theta45 (polyA x.1),
           x.2.1 0 + u * x.2.1 1 + u ^ 2 * x.2.1 2 - y₀ * x.2.2)
        map_add' := fun x y => by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.snd_add, polyA, polyP, Pi.add_apply,
              map_add, map_mul, map_pow]
            ring
          · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' := fun r x => by
          apply Prod.ext
          · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, polyA, polyP, Pi.smul_apply,
              smul_eq_mul, map_add, map_mul, map_pow, Polynomial.aeval_C]
            rw [Algebra.smul_def]
            ring
          · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            ring }
    have hfrV : Module.finrank ℚ ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) = 7 := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    have hfrW : Module.finrank ℚ (K45 × ℚ) = 6 := by
      simp only [Module.finrank_prod, hfinrank_K45, Module.finrank_self]
    have hnotinj : ¬ Function.Injective L₁ := fun hinj => by
      have := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    have hker : LinearMap.ker L₁ ≠ ⊥ := fun hbot => hnotinj (LinearMap.ker_eq_bot.mp hbot)
    rcases (Submodule.ne_bot_iff _).mp hker with ⟨⟨α, β, q⟩, hmem, hne_x⟩
    have hL0 : L₁ (α, β, q) = 0 := hmem
    have h_aeval : Polynomial.aeval theta45 (polyP β) = γ * Polynomial.aeval theta45 (polyA α) :=
      sub_eq_zero.mp (congrArg Prod.fst hL0)
    have h_rem : β 0 + u * β 1 + u ^ 2 * β 2 - y₀ * q = 0 := congrArg Prod.snd hL0
    let A : Polynomial ℚ := polyA α
    let p : Polynomial ℚ := polyP β
    have hA_deg : A.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le
          (by rw [Polynomial.natDegree_C]; omega)
          (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)))
      · exact Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    have hp_deg : p.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le
          (by rw [Polynomial.natDegree_C]; omega)
          (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)))
      · exact Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    have hne_Apq : A ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨hA0, hp0, hq0⟩
      apply hne_x
      have hα0 : α = 0 := by
        funext i
        have hi : A.coeff i.val = 0 := by rw [hA0, Polynomial.coeff_zero]
        fin_cases i <;>
          (simp only [A, polyA, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
            Polynomial.coeff_X, Polynomial.coeff_X_pow] at hi; simpa using hi)
      have hβ0 : β = 0 := by
        funext i
        have hi : p.coeff i.val = 0 := by rw [hp0, Polynomial.coeff_zero]
        fin_cases i <;>
          (simp only [p, polyP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
            Polynomial.coeff_X, Polynomial.coeff_X_pow] at hi; simpa using hi)
      exact Prod.ext hα0 (Prod.ext hβ0 hq0)
    let t : Polynomial ℚ := Polynomial.C (β 2) * Polynomial.X + Polynomial.C (β 1 + u * β 2)
    have hp_sub : p - Polynomial.C q * b = a * t := by
      have hremC : Polynomial.C (β 0 + u * β 1 + u ^ 2 * β 2 - y₀ * q) = (0 : Polynomial ℚ) := by
        rw [h_rem, map_zero]
      rw [ha_eq, hb_eq]
      dsimp only [p, polyP, t]
      simp only [map_add, map_sub, map_mul, map_pow] at hremC ⊢
      linear_combination hremC
    let H : Polynomial ℚ := p ^ 2 - Polynomial.C (q ^ 2) * curvePoly45 ℚ +
        Polynomial.C 5 * A ^ 2 * a
    have hf_dvd_H : polyF45 ℚ ∣ H := by
      rw [← haeval_zero]
      simp only [H, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, haeval_F, mul_zero,
        sub_zero]
      rw [h_aeval]
      have h5eq : (algebraMap ℚ K45) 5 = (5 : K45) := by simp
      rw [h5eq]
      linear_combination -(Polynomial.aeval theta45 A) ^ 2 * hγ
    have ha_dvd_H : a ∣ H := by
      rcases hdvd with ⟨r, hr⟩
      refine ⟨2 * Polynomial.C q * b * t + a * t ^ 2 - Polynomial.C (q ^ 2) * r +
        Polynomial.C 5 * A ^ 2, ?_⟩
      have hp_eq : p = Polynomial.C q * b + a * t := eq_add_of_sub_eq' hp_sub
      have hF_eq : curvePoly45 ℚ = b ^ 2 + a * r := eq_add_of_sub_eq' hr
      dsimp only [H]
      rw [hp_eq, hF_eq, map_pow]
      ring
    have haf_dvd_H : a * polyF45 ℚ ∣ H := hcop_f.mul_dvd ha_dvd_H hf_dvd_H
    have hH_deg : H.natDegree ≤ 5 := by
      have hp2 : (p ^ 2).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
      have hqF : (Polynomial.C (q ^ 2) * curvePoly45 ℚ).natDegree ≤ 5 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, hdeg_F])
      have hA2 : (A ^ 2).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
      have h5A2 : (Polynomial.C (5 : ℚ) * A ^ 2).natDegree ≤ 4 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; omega)
      have h5A2a : (Polynomial.C (5 : ℚ) * A ^ 2 * a).natDegree ≤ 5 :=
        Polynomial.natDegree_mul_le.trans (by omega)
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) hqF)) h5A2a)
    have hH_zero : H = 0 := by
      by_contra hH_ne
      have hd := Polynomial.natDegree_le_of_dvd haf_dvd_H hH_ne
      rw [Polynomial.natDegree_mul ha_mon.ne_zero hf_ne, h1, hdeg_f] at hd
      omega
    have hmain : p ^ 2 - Polynomial.C (q ^ 2) * curvePoly45 ℚ = -(Polynomial.C 5 * A ^ 2 * a) := by
      linear_combination hH_zero
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0] at hmain
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_mul,
        sub_zero] at hmain
      have hA_ne : A ≠ 0 := by
        intro hA0
        rw [hA0] at hmain
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, neg_zero] at hmain
        have hp0 : p = 0 := eq_zero_of_pow_eq_zero hmain
        rcases hne_Apq with h | h | h
        · exact h hA0
        · exact h hp0
        · exact h hq0
      have hmain' : p ^ 2 = Polynomial.C (-5 : ℚ) * (A ^ 2 * a) := by
        rw [hmain, map_neg]; ring
      have hd := congrArg Polynomial.natDegree hmain'
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul (by norm_num),
        Polynomial.natDegree_mul (pow_ne_zero 2 hA_ne) ha_mon.ne_zero,
        Polynomial.natDegree_pow, h1] at hd
      omega
    let p₁ : Polynomial ℚ := Polynomial.C q⁻¹ * p
    let A₁ : Polynomial ℚ := Polynomial.C q⁻¹ * A
    have hq_inv : Polynomial.C q⁻¹ * Polynomial.C q = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hq_ne, map_one]
    have hq2_inv : Polynomial.C q⁻¹ ^ 2 * Polynomial.C (q ^ 2) = (1 : Polynomial ℚ) := by
      rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq_ne), map_one]
    have hF_p1 : curvePoly45 ℚ - p₁ ^ 2 = Polynomial.C 5 * (A₁ ^ 2 * a) := by
      have h1' := congrArg (fun P => Polynomial.C q⁻¹ ^ 2 * P) hmain
      dsimp only [p₁, A₁]
      linear_combination -h1' - curvePoly45 ℚ * hq2_inv
    have hA₁_ne : A₁ ≠ 0 := by
      intro h0
      rw [h0] at hF_p1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero] at hF_p1
      exact hnot_sq_F p₁ (sub_eq_zero.mp hF_p1).symm
    let cA : ℚ := A₁.leadingCoeff
    have hcA_ne : cA ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA₁_ne
    let A₀ : Polynomial ℚ := Polynomial.C cA⁻¹ * A₁
    have hA₀_mon : A₀.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hcA_ne
    have hA₁_eq : A₁ = Polynomial.C cA * A₀ := by
      dsimp only [A₀]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcA_ne, map_one, one_mul]
    refine ⟨A₀, -p₁, 5 * cA ^ 2, hA₀_mon, mul_ne_zero (by norm_num) (pow_ne_zero 2 hcA_ne), ?_, ?_⟩
    · refine ⟨-Polynomial.C q⁻¹ * t, ?_⟩
      dsimp only [p₁]
      linear_combination -Polynomial.C q⁻¹ * hp_sub - b * hq_inv
    · rw [neg_sq, hF_p1, hA₁_eq]
      simp only [map_mul, map_pow]
      ring
  · rw [h2] at hγ
    have hwit2 :
        (∃ L : Polynomial ℚ, L.Monic ∧ a = L ^ 2) ∨
        (∃ (A₀ h : Polynomial ℚ) (c : ℚ),
          A₀.Monic ∧ c ≠ 0 ∧ a ∣ h + b ∧ curvePoly45 ℚ - h ^ 2 = Polynomial.C c * (A₀ ^ 2 * a)) :=
            by
      clear h_mum D hcls hhalve ha_le2 h0
      have hirred : Irreducible (polyF45 ℚ) := Fact.out
      have hdeg_f : (polyF45 ℚ).natDegree = 5 := by
        have hX5 : (Polynomial.X ^ 5 : Polynomial ℚ).natDegree = 5 := Polynomial.natDegree_X_pow 5
        have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree <
            5 := by
          compute_degree!
        have heq : polyF45 ℚ =
            Polynomial.X ^ 5 + (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
          simp only [polyF45]; ring
        rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
        exact hX5
      have hf_ne : polyF45 ℚ ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_f; omega
      have hdeg_F : (curvePoly45 ℚ).natDegree = 5 := by
        have heq : curvePoly45 ℚ = Polynomial.C (5 : ℚ) * polyF45 ℚ := by
          simp only [curvePoly45, map_ofNat]
        rw [heq, Polynomial.natDegree_C_mul (by norm_num), hdeg_f]
      have hnot_sq_F : ∀ r : Polynomial ℚ, r ^ 2 ≠ curvePoly45 ℚ := by
        intro r hr
        have h := congrArg Polynomial.natDegree hr
        rw [Polynomial.natDegree_pow, hdeg_F] at h
        omega
      have hcop_f : IsCoprime a (polyF45 ℚ) := by
        have hndvd : ¬ (polyF45 ℚ ∣ a) := by
          intro hd; have := Polynomial.natDegree_le_of_dvd hd ha_mon.ne_zero; omega
        exact (hirred.coprime_iff_not_dvd.mpr hndvd).symm
      let pb := AdjoinRoot.powerBasis hf_ne
      have : Module.Finite ℚ K45 := pb.finite
      have : Module.Free ℚ K45 := Module.Free.of_basis pb.basis
      have hfinrank_K45 : Module.finrank ℚ K45 = 5 := by
        rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg_f]
      have haeval_zero : ∀ H : Polynomial ℚ, Polynomial.aeval theta45 H = 0 ↔ polyF45 ℚ ∣ H := by
        intro H
        have hmk : Polynomial.aeval theta45 H = AdjoinRoot.mk (polyF45 ℚ) H := by
          rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def]
          exact congrArg (fun f => Polynomial.eval₂ f (AdjoinRoot.root (polyF45 ℚ)) H)
            (RingHom.ext_rat _ _)
        rw [hmk, AdjoinRoot.mk_eq_zero]
      have haeval_F : Polynomial.aeval theta45 (curvePoly45 ℚ) = 0 := by
        have hf0 : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := (haeval_zero _).mpr dvd_rfl
        simp [curvePoly45, hf0]
      let s₁ : ℚ := -a.coeff 1
      let s₂ : ℚ := a.coeff 0
      let b₁ : ℚ := b.coeff 1
      let b₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [s₂]
        · simp [s₁]
        · have hc2 : a.coeff 2 = 1 := by rw [← h2]; exact ha_mon.coeff_natDegree
          simp [hc2]
        · have hcn : a.coeff (n + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hcn, Polynomial.coeff_X_pow]
      have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
        have ha_deg_eq : a.degree = (2 : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, h2]; rfl
        rw [ha_deg_eq] at hb_deg
        ext n
        rcases n with _ | _ | n
        · simp [b₀]
        · simp [b₁]
        · have hcn : b.coeff (n + 2) = 0 :=
            (Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_deg (n + 2) (by omega)
          simp [hcn]
      have h5K : (5 : K45) ≠ 0 := by
        have h5eq : (5 : K45) = (algebraMap ℚ K45) 5 := by simp
        rw [h5eq]
        exact (map_ne_zero_iff _ (algebraMap ℚ K45).injective).mpr (by norm_num)
      let γ₀ : K45 := γ / 5
      have hγ₀_sq : γ₀ ^ 2 = Polynomial.aeval theta45 a := by
        dsimp only [γ₀]
        rw [div_pow, ← hγ]
        field_simp [h5K]
      let polyA : (Fin 3 → ℚ) → Polynomial ℚ := fun u =>
        Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X + Polynomial.C (u 2) *
          Polynomial.X ^ 2
      let polyP : (Fin 4 → ℚ) → Polynomial ℚ := fun v =>
        Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
          Polynomial.C (v 2) * Polynomial.X ^ 2 + Polynomial.C (v 3) * Polynomial.X ^ 3
      let L₂ : ((Fin 3 → ℚ) × (Fin 4 → ℚ) × ℚ) →ₗ[ℚ] (K45 × ℚ × ℚ) :=
        { toFun := fun x =>
            (Polynomial.aeval theta45 (polyP x.2.1) - γ₀ * Polynomial.aeval theta45 (polyA x.1),
             x.2.1 0 - s₂ * x.2.1 2 - s₁ * s₂ * x.2.1 3 - b₀ * x.2.2,
             x.2.1 1 + s₁ * x.2.1 2 + (s₁ ^ 2 - s₂) * x.2.1 3 - b₁ * x.2.2)
          map_add' := fun x y => by
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.snd_add, polyA, polyP, Pi.add_apply,
                map_add, map_mul, map_pow]
              ring
            · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
          map_smul' := fun r x => by
            apply Prod.ext
            · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, polyA, polyP,
                Pi.smul_apply,
                smul_eq_mul, map_add, map_mul, map_pow, Polynomial.aeval_C]
              rw [Algebra.smul_def]
              ring
            · apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
                Pi.smul_apply, smul_eq_mul] <;> ring }
      have hfrV : Module.finrank ℚ ((Fin 3 → ℚ) × (Fin 4 → ℚ) × ℚ) = 8 := by
        simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
      have hfrW : Module.finrank ℚ (K45 × ℚ × ℚ) = 7 := by
        simp only [Module.finrank_prod, hfinrank_K45, Module.finrank_self]
      have hnotinj : ¬ Function.Injective L₂ := fun hinj => by
        have := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      have hker : LinearMap.ker L₂ ≠ ⊥ := fun hbot => hnotinj (LinearMap.ker_eq_bot.mp hbot)
      rcases (Submodule.ne_bot_iff _).mp hker with ⟨⟨u, v, q⟩, hmem, hne_x⟩
      have hL0 : L₂ (u, v, q) = 0 := hmem
      have h_aeval : Polynomial.aeval theta45 (polyP v) = γ₀ * Polynomial.aeval theta45 (polyA u) :=
        sub_eq_zero.mp (congrArg Prod.fst hL0)
      have h_rem0 : v 0 - s₂ * v 2 - s₁ * s₂ * v 3 - b₀ * q = 0 :=
        congrArg (fun w => w.2.1) hL0
      have h_rem1 : v 1 + s₁ * v 2 + (s₁ ^ 2 - s₂) * v 3 - b₁ * q = 0 :=
        congrArg (fun w => w.2.2) hL0
      let A : Polynomial ℚ := polyA u
      let p : Polynomial ℚ := polyP v
      have hA_deg : A.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_add_le _ _).trans
            (max_le (by rw [Polynomial.natDegree_C]; omega)
              (Polynomial.natDegree_mul_le.trans
                (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)))
        · exact Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
      have hp_deg : p.natDegree ≤ 3 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_add_le _ _).trans
              (max_le (by rw [Polynomial.natDegree_C]; omega)
                (Polynomial.natDegree_mul_le.trans
                  (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)))
          · exact Polynomial.natDegree_mul_le.trans
              (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega)
        · exact Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
      have hne_Apq : A ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 := by
        by_contra hall
        push Not at hall
        rcases hall with ⟨hA0, hp0, hq0⟩
        apply hne_x
        have hu0 : u = 0 := by
          funext i
          have hi : A.coeff i.val = 0 := by rw [hA0, Polynomial.coeff_zero]
          fin_cases i <;>
            (simp only [A, polyA, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
              Polynomial.coeff_X, Polynomial.coeff_X_pow] at hi; simpa using hi)
        have hv0 : v = 0 := by
          funext i
          have hi : p.coeff i.val = 0 := by rw [hp0, Polynomial.coeff_zero]
          fin_cases i <;>
            (simp only [p, polyP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
              Polynomial.coeff_X, Polynomial.coeff_X_pow] at hi; simpa using hi)
        exact Prod.ext hu0 (Prod.ext hv0 hq0)
      let t : Polynomial ℚ := Polynomial.C (v 3) * Polynomial.X + Polynomial.C (v 2 + s₁ * v 3)
      have hp_sub : p - Polynomial.C q * b = a * t := by
        have hr0C : Polynomial.C (v 0 - s₂ * v 2 - s₁ * s₂ * v 3 - b₀ * q) = (0 : Polynomial ℚ) :=
            by
          rw [h_rem0, map_zero]
        have hr1C : Polynomial.C (v 1 + s₁ * v 2 + (s₁ ^ 2 - s₂) * v 3 - b₁ * q) =
            (0 : Polynomial ℚ) := by
          rw [h_rem1, map_zero]
        rw [ha_eq, hb_eq]
        dsimp only [p, polyP, t]
        simp only [map_add, map_sub, map_mul, map_pow] at hr0C hr1C ⊢
        linear_combination hr0C + Polynomial.X * hr1C
      let H : Polynomial ℚ := p ^ 2 - Polynomial.C (q ^ 2) * curvePoly45 ℚ - A ^ 2 * a
      have hf_dvd_H : polyF45 ℚ ∣ H := by
        rw [← haeval_zero]
        simp only [H, map_sub, map_mul, map_pow, Polynomial.aeval_C, haeval_F, mul_zero, sub_zero]
        rw [h_aeval, ← hγ₀_sq]
        ring
      have ha_dvd_H : a ∣ H := by
        rcases hdvd with ⟨r, hr⟩
        refine ⟨2 * Polynomial.C q * b * t + a * t ^ 2 - Polynomial.C (q ^ 2) * r - A ^ 2, ?_⟩
        have hp_eq : p = Polynomial.C q * b + a * t := eq_add_of_sub_eq' hp_sub
        have hF_eq : curvePoly45 ℚ = b ^ 2 + a * r := eq_add_of_sub_eq' hr
        dsimp only [H]
        rw [hp_eq, hF_eq, map_pow]
        ring
      have haf_dvd_H : a * polyF45 ℚ ∣ H := hcop_f.mul_dvd ha_dvd_H hf_dvd_H
      have hH_deg : H.natDegree ≤ 6 := by
        have hp2 : (p ^ 2).natDegree ≤ 6 := Polynomial.natDegree_pow_le.trans (by omega)
        have hqF : (Polynomial.C (q ^ 2) * curvePoly45 ℚ).natDegree ≤ 5 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, hdeg_F])
        have hA2 : (A ^ 2).natDegree ≤ 4 := Polynomial.natDegree_pow_le.trans (by omega)
        have hA2a : (A ^ 2 * a).natDegree ≤ 6 := Polynomial.natDegree_mul_le.trans (by omega)
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hp2 (by omega))) hA2a)
      have hH_zero : H = 0 := by
        by_contra hH_ne
        have hd := Polynomial.natDegree_le_of_dvd haf_dvd_H hH_ne
        rw [Polynomial.natDegree_mul ha_mon.ne_zero hf_ne, h2, hdeg_f] at hd
        omega
      have hmain : p ^ 2 - Polynomial.C (q ^ 2) * curvePoly45 ℚ = A ^ 2 * a := by
        linear_combination hH_zero
      by_cases hq0 : q = 0
      · left
        rw [hq0] at hmain
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_mul,
          sub_zero] at hmain
        have hA_ne : A ≠ 0 := by
          intro hA0
          rw [hA0] at hmain
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hmain
          have hp0 : p = 0 := eq_zero_of_pow_eq_zero hmain
          rcases hne_Apq with h | h | h
          · exact h hA0
          · exact h hp0
          · exact h hq0
        have hA_dvd_p : A ∣ p := by
          let I : Ideal (Polynomial ℚ) := Ideal.span ({A, p} : Set (Polynomial ℚ))
          have : I.IsPrincipal := IsPrincipalIdealRing.principal I
          let g : Polynomial ℚ := Submodule.IsPrincipal.generator I
          have hgen : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
          have hg_A : g ∣ A := Ideal.mem_span_singleton.mp (by
            rw [hgen]; exact Ideal.subset_span (Set.mem_insert _ _))
          have hg_p : g ∣ p := Ideal.mem_span_singleton.mp (by
            rw [hgen]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          rcases hg_A with ⟨A', hA'⟩
          rcases hg_p with ⟨p', hp'⟩
          have hg_ne : g ≠ 0 := fun h0 => hA_ne (by rw [hA', h0, zero_mul])
          have hg_mem : g ∈ Ideal.span ({A, p} : Set (Polynomial ℚ)) := by
            change g ∈ I; rw [← hgen]; exact Ideal.subset_span (Set.mem_singleton g)
          rw [Ideal.mem_span_pair] at hg_mem
          rcases hg_mem with ⟨x, y, hxy⟩
          have hcop : IsCoprime A' p' := by
            refine ⟨x, y, ?_⟩
            apply mul_left_cancel₀ hg_ne
            linear_combination hxy - x * hA' - y * hp'
          have hcop2 : IsCoprime (A' ^ 2) (p' ^ 2) := hcop.pow
          have hp'2 : p' ^ 2 = A' ^ 2 * a := by
            apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
            have h1 : g ^ 2 * p' ^ 2 = p ^ 2 := by rw [hp']; ring
            have h2' : g ^ 2 * (A' ^ 2 * a) = A ^ 2 * a := by rw [hA']; ring
            rw [h1, h2', hmain]
          rcases hcop2 with ⟨x₂, y₂, hxy₂⟩
          have hinv : A' * (A' * (x₂ + y₂ * a)) = 1 := by
            linear_combination hxy₂ - y₂ * hp'2
          refine ⟨(A' * (x₂ + y₂ * a)) * p', ?_⟩
          calc p = g * p' := hp'
            _ = g * (A' * (A' * (x₂ + y₂ * a))) * p' := by rw [hinv, mul_one]
            _ = (g * A') * ((A' * (x₂ + y₂ * a)) * p') := by ring
            _ = A * ((A' * (x₂ + y₂ * a)) * p') := by rw [← hA']
        rcases hA_dvd_p with ⟨L₀, hL₀⟩
        have hL₀_sq : L₀ ^ 2 = a := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hA_ne)
          have : A ^ 2 * L₀ ^ 2 = p ^ 2 := by rw [hL₀]; ring
          rw [this, hmain]
        have hL₀_ne : L₀ ≠ 0 := by
          intro h0
          rw [h0] at hL₀_sq
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hL₀_sq
          exact ha_mon.ne_zero hL₀_sq.symm
        let cL : ℚ := L₀.leadingCoeff
        have hcL_ne : cL ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL₀_ne
        have hcL_sq : cL ^ 2 = 1 := by
          have := congrArg Polynomial.leadingCoeff hL₀_sq
          rw [Polynomial.leadingCoeff_pow, ha_mon.leadingCoeff] at this
          exact this
        let L : Polynomial ℚ := Polynomial.C cL⁻¹ * L₀
        have hL_mon : L.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ hcL_ne
        refine ⟨L, hL_mon, ?_⟩
        dsimp only [L]
        rw [mul_pow, hL₀_sq, ← map_pow, inv_pow, hcL_sq, inv_one, map_one, one_mul]
      · right
        let p₁ : Polynomial ℚ := Polynomial.C q⁻¹ * p
        let A₁ : Polynomial ℚ := Polynomial.C q⁻¹ * A
        have hq_inv : Polynomial.C q⁻¹ * Polynomial.C q = (1 : Polynomial ℚ) := by
          rw [← map_mul, inv_mul_cancel₀ hq0, map_one]
        have hq2_inv : Polynomial.C q⁻¹ ^ 2 * Polynomial.C (q ^ 2) = (1 : Polynomial ℚ) := by
          rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq0), map_one]
        have hp1_F : p₁ ^ 2 - curvePoly45 ℚ = A₁ ^ 2 * a := by
          have h1' := congrArg (fun P => Polynomial.C q⁻¹ ^ 2 * P) hmain
          dsimp only [p₁, A₁]
          linear_combination h1' + curvePoly45 ℚ * hq2_inv
        have hA₁_ne : A₁ ≠ 0 := by
          intro h0
          rw [h0] at hp1_F
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hp1_F
          exact hnot_sq_F p₁ (sub_eq_zero.mp hp1_F)
        let cA : ℚ := A₁.leadingCoeff
        have hcA_ne : cA ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA₁_ne
        let A₀ : Polynomial ℚ := Polynomial.C cA⁻¹ * A₁
        have hA₀_mon : A₀.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ hcA_ne
        have hA₁_eq : A₁ = Polynomial.C cA * A₀ := by
          dsimp only [A₀]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcA_ne, map_one, one_mul]
        refine ⟨A₀, -p₁, -(cA ^ 2), hA₀_mon, neg_ne_zero.mpr (pow_ne_zero 2 hcA_ne), ?_, ?_⟩
        · refine ⟨-Polynomial.C q⁻¹ * t, ?_⟩
          dsimp only [p₁]
          linear_combination -Polynomial.C q⁻¹ * hp_sub - b * hq_inv
        · rw [neg_sq]
          have hsub : curvePoly45 ℚ - p₁ ^ 2 = -(A₁ ^ 2 * a) := by linear_combination -hp1_F
          rw [hsub, hA₁_eq]
          simp only [map_neg, map_pow]
          ring
    rcases hwit2 with hL | hAux
    · exact hhalve.1 hL
    · exact hhalve.2 hAux

end SingmastersConjecture
