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
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Helpers

@[expose] public section

namespace SingmastersConjecture

open scoped Polynomial
open Polynomial (C X aeval)

private noncomputable def polyOfVec (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ[X] where
  toFun v := ∑ i : Fin n, C (v i) * X ^ i.1
  map_add' u v := by simp [← Finset.sum_add_distrib, add_mul]
  map_smul' r v := by simp [Finset.smul_sum, Polynomial.smul_eq_C_mul, mul_assoc]
private theorem polyOfVec_natDegree_le {n : ℕ} (v : Fin n → ℚ) :
    (polyOfVec n v).natDegree ≤ n - 1 := by
  simp only [polyOfVec, LinearMap.coe_mk, AddHom.coe_mk]
  exact (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le (v i) i.1).trans (Nat.le_sub_one_of_lt i.isLt)
private theorem polyOfVec_injective (n : ℕ) : Function.Injective (polyOfVec n) := fun u v huv => by
  funext i; have hi := congrArg (fun P : ℚ[X] => P.coeff i.1) huv
  simp only [polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
  simpa [← Fin.ext_iff] using hi
private theorem poly_dvd_of_sq_dvd_sq {A p : ℚ[X]} (hA : A ≠ 0) (h : A ^ 2 ∣ p ^ 2) : A ∣ p := by
  set g := EuclideanDomain.gcd A p
  have hg_ne : g ≠ 0 := fun h0 => hA (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A p))
  rcases EuclideanDomain.gcd_dvd_left A p with ⟨A', hA'⟩
  rcases EuclideanDomain.gcd_dvd_right A p with ⟨p', hp'⟩
  change A = g * A' at hA'; change p = g * p' at hp'
  set uA := EuclideanDomain.gcdA A p; set uB := EuclideanDomain.gcdB A p
  have hcop : IsCoprime A' p' := ⟨uA, uB, mul_left_cancel₀ hg_ne <| by
    have h0 : g = A * uA + p * uB := EuclideanDomain.gcd_eq_gcd_ab A p
    rw [hA', hp'] at h0; linear_combination -h0⟩
  rcases h with ⟨a, ha⟩
  have hdvd' : A' ^ 2 ∣ p' ^ 2 := ⟨a, mul_left_cancel₀ (pow_ne_zero 2 hg_ne) <| by
    rw [← mul_pow, ← hp', ha, hA', mul_pow, mul_assoc]⟩
  rcases hcop.pow (m := 2) (n := 2) with ⟨x, y, hxy⟩
  rcases (hxy ▸ dvd_add (dvd_mul_of_dvd_right (dvd_pow_self A' (by norm_num)) x)
    (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self A' (by norm_num)) hdvd') y) : A' ∣ 1)
    with ⟨u, hu⟩
  exact ⟨u * p', by rw [hp', hA']; linear_combination g * p' * hu⟩
private theorem mumford_halving_criteria (h_mum : J45MumfordRep ℚ)
    [Fact (Irreducible (polyF45 ℚ))] {D : J45 ℚ} {a b : ℚ[X]} (ha_mon : a.Monic)
    (hdvd : a ∣ curvePoly45 ℚ - b ^ 2) (hcls : j45ClassOfIdeal D (j45MumfordIdeal a b)) :
    ((∃ L : ℚ[X], L.Monic ∧ a = L ^ 2) → ∃ E : J45 ℚ, D = (2 : ℤ) • E) ∧
    ((∃ (A₀ h : ℚ[X]) (c : ℚ), A₀.Monic ∧ c ≠ 0 ∧ a ∣ h + b ∧
        curvePoly45 ℚ - h ^ 2 = C c * (A₀ ^ 2 * a)) → ∃ E : J45 ℚ, D = (2 : ℤ) • E) := by
  have hsq_F : Squarefree (curvePoly45 ℚ) := fun g ⟨r, hr⟩ =>
    (Fact.out : Irreducible (polyF45 ℚ)).squarefree g ⟨C (5 : ℚ)⁻¹ * r, by
      have hc5 : C (5 : ℚ)⁻¹ * (5 : ℚ[X]) = 1 := by
        rw [show (5 : ℚ[X]) = C (5 : ℚ) from rfl, ← map_mul]; norm_num
      have h := congrArg (C (5 : ℚ)⁻¹ * ·) hr; rw [curvePoly45] at h
      linear_combination (polyF45 ℚ) * (-hc5) + h⟩
  have hmul_same_h : ∀ (u₁ u₂ h : ℚ[X]), u₁ * u₂ ∣ curvePoly45 ℚ - h ^ 2 →
      j45MumfordIdeal u₁ h * j45MumfordIdeal u₂ h = j45MumfordIdeal (u₁ * u₂) h := by
    intro u₁ u₂ h ⟨Q, hQ⟩; apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; rw [SetLike.mem_coe]
      have h12 : (⟨u₁ * u₂, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal (u₁ * u₂) h :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hh : (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal (u₁ * u₂) h :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · dsimp only
        rwa [show (⟨u₁, 0⟩ : CoordRing45 ℚ) * ⟨u₂, 0⟩ = ⟨u₁ * u₂, 0⟩ from
          QuadraticAlgebra.ext (by simp) (by simp)]
      · exact Ideal.mul_mem_left _ _ hh
      · exact Ideal.mul_mem_right _ _ hh
      · convert Ideal.sub_mem _ (Ideal.mul_mem_left _ (⟨Q, 0⟩ : CoordRing45 ℚ) h12)
          (Ideal.mul_mem_left _ (⟨2 * h, 0⟩ : CoordRing45 ℚ) hh) using 1
        apply QuadraticAlgebra.ext <;> simp
        · linear_combination hQ
        · ring
    · rw [j45MumfordIdeal, Ideal.span_le]; rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
      · rw [show (⟨u₁ * u₂, 0⟩ : CoordRing45 ℚ) = ⟨u₁, 0⟩ * ⟨u₂, 0⟩ from
          QuadraticAlgebra.ext (by simp) (by simp)]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      · let J : Ideal ℚ[X] := Ideal.span ({u₁, u₂, 2 * h} : Set ℚ[X])
        let g := Submodule.IsPrincipal.generator J
        have hgen : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
        have hg_u₁ : g ∣ u₁ := Ideal.mem_span_singleton.mp (hgen ▸ Ideal.subset_span (by simp))
        have hg_u₂ : g ∣ u₂ := Ideal.mem_span_singleton.mp (hgen ▸ Ideal.subset_span (by simp))
        have hg_h : g ∣ h := by
          have hg_2h : g ∣ 2 * h := Ideal.mem_span_singleton.mp (hgen ▸ Ideal.subset_span (by simp))
          rcases hg_2h with ⟨k, hk⟩; refine ⟨C (2 : ℚ)⁻¹ * k, ?_⟩
          have hc2 : C (2 : ℚ)⁻¹ * (2 : ℚ[X]) = 1 := by
            rw [show (2 : ℚ[X]) = C (2 : ℚ) from rfl, ← map_mul]; norm_num
          linear_combination -h * hc2 + C (2 : ℚ)⁻¹ * hk
        have hg2_F : g * g ∣ curvePoly45 ℚ := by
          have := dvd_add (dvd_trans (mul_dvd_mul hg_u₁ hg_u₂) ⟨Q, hQ⟩)
            (show g * g ∣ h ^ 2 by rw [sq]; exact mul_dvd_mul hg_h hg_h)
          rwa [sub_add_cancel] at this
        have h1_mem : (1 : ℚ[X]) ∈ Submodule.span ℚ[X] (insert u₁ ({u₂, 2 * h} : Set ℚ[X])) := by
          change (1 : ℚ[X]) ∈ J
          rw [← hgen, Ideal.span_singleton_eq_top.mpr (hsq_F g hg2_F)]; trivial
        rcases Submodule.mem_span_insert.mp h1_mem with ⟨α, w, hw, hαw⟩
        rcases Ideal.mem_span_pair.mp hw with ⟨β, δ, hβδ⟩
        have hbez : α * u₁ + β * u₂ + δ * (2 * h) = 1 := by
          rw [smul_eq_mul, ← hβδ] at hαw; linear_combination -hαw
        have hm : ∀ u₀ : ℚ[X], (⟨u₀, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₀ h :=
          fun _ => Ideal.subset_span (by simp)
        have hhm : ∀ u₀ : ℚ[X], (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal u₀ h :=
          fun _ => Ideal.subset_span (by simp)
        convert Ideal.add_mem _ (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨α, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul (hm u₁) (hhm u₂)))
          (Ideal.mul_mem_left _ (⟨β, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul (hhm u₁) (hm u₂))))
          (Ideal.mul_mem_left _ (⟨δ, 0⟩ : CoordRing45 ℚ) (Ideal.sub_mem _
            (Ideal.mul_mem_left _ (⟨Q, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul (hm u₁) (hm u₂)))
            (Ideal.mul_mem_mul (hhm u₁) (hhm u₂)))) using 1
        apply QuadraticAlgebra.ext <;> simp
        · linear_combination h * hbez + δ * hQ
        · linear_combination -hbez
  have hcong : ∀ (u h₁ b₁ : ℚ[X]), u ∣ h₁ + b₁ →
      j45MumfordIdeal u (-b₁) = j45MumfordIdeal u h₁ := by
    rintro u h₁ b₁ ⟨t, ht⟩; apply le_antisymm <;> rw [j45MumfordIdeal, Ideal.span_le] <;>
      rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · convert Ideal.add_mem (j45MumfordIdeal u h₁)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ) (Ideal.subset_span (Set.mem_insert _ _)))
        using 1
      apply QuadraticAlgebra.ext <;> simp; linear_combination ht
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · convert Ideal.sub_mem (j45MumfordIdeal u (-b₁))
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ) (Ideal.subset_span (Set.mem_insert _ _)))
        using 1
      apply QuadraticAlgebra.ext <;> simp; linear_combination -ht
  have hprinc : ∀ (u h₁ : ℚ[X]) (c : ℚ), c ≠ 0 → curvePoly45 ℚ - h₁ ^ 2 = C c * u →
      j45MumfordIdeal u h₁ = Ideal.span {(⟨-h₁, 1⟩ : CoordRing45 ℚ)} := fun u h₁ c hc hF => by
    apply le_antisymm
    · rw [j45MumfordIdeal, Ideal.span_le]; rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨⟨C c⁻¹ * h₁, C c⁻¹⟩, QuadraticAlgebra.ext ?_ (by simp; ring)⟩
        simp only [QuadraticAlgebra.re_mul, neg_mul, mul_one]
        have hc1 : C c⁻¹ * C c = (1 : ℚ[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        linear_combination -u * hc1 - C c⁻¹ * hF
      · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)
  constructor
  · rintro ⟨L, hL_mon, ha_sq⟩; rcases hcls with ⟨U_D, hU_D, hD⟩
    have hL2_dvd : L * L ∣ curvePoly45 ℚ - b ^ 2 := by rwa [← sq, ← ha_sq]
    rcases j45MumfordIdeal_unit h_mum L b hL_mon (dvd_trans (dvd_mul_right L L) hL2_dvd)
      with ⟨U_E, hU_E⟩
    have hU_eq : U_E * U_E = U_D := Units.ext <| by
      rw [Units.val_mul, hU_E, ← FractionalIdeal.coeIdeal_mul, hmul_same_h L L b hL2_dvd,
        ← sq, ← ha_sq, ← hU_D]
    exact ⟨Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E),
      by rw [hD, ← hU_eq, map_mul, two_zsmul]; rfl⟩
  · rintro ⟨A₀, h, c, hA₀_mon, hc, hdiv_hb, hF⟩; rcases hcls with ⟨U_D, hU_D, hD⟩
    have hA2a_dvd : A₀ * A₀ * a ∣ curvePoly45 ℚ - h ^ 2 := ⟨C c, by rw [hF, sq]; ring⟩
    have hA2_dvd : A₀ * A₀ ∣ curvePoly45 ℚ - h ^ 2 := dvd_trans (dvd_mul_right _ _) hA2a_dvd
    rcases j45MumfordIdeal_unit h_mum A₀ h hA₀_mon (dvd_trans (dvd_mul_right _ _) hA2_dvd)
      with ⟨U_E, hU_E⟩
    rcases j45MumfordIdeal_unit h_mum a (-b) ha_mon (by simpa [neg_sq] using hdvd)
      with ⟨U_Dbar, hU_Dbar⟩
    have hDDbar : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_D * U_Dbar) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal (by
        rw [Units.val_mul, hU_D, hU_Dbar, ← FractionalIdeal.coeIdeal_mul])).mpr
        ⟨⟨a, 0⟩, fun h0 => ha_mon.ne_zero (congrArg QuadraticAlgebra.re h0),
          h_mum.2.2.1 a b ha_mon hdvd⟩
    have hEEDbar : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_E * U_E * U_Dbar) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal (by
        rw [Units.val_mul, Units.val_mul, hU_E, hU_Dbar, ← FractionalIdeal.coeIdeal_mul,
          ← FractionalIdeal.coeIdeal_mul])).mpr
        ⟨⟨-h, 1⟩, fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0), by
          rw [hmul_same_h A₀ A₀ h hA2_dvd, hcong a h b hdiv_hb,
            hmul_same_h (A₀ * A₀) a h hA2a_dvd, ← sq, hprinc (A₀ ^ 2 * a) h c hc hF]⟩
    rw [map_mul] at hDDbar; rw [map_mul, map_mul] at hEEDbar
    exact ⟨Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_E),
      by rw [hD, mul_right_cancel (hDDbar.trans hEEDbar.symm), two_zsmul]; rfl⟩
theorem j45_cassels_halving_of_sq (h_mum : J45MumfordRep ℚ) [Fact (Irreducible (polyF45 ℚ))]
    (D : J45 ℚ) (a b : ℚ[X]) (hred : IsReducedMumford45 a b)
    (hcls : j45ClassOfIdeal D (j45MumfordIdeal a b))
    (hsq : ∃ γ : K45, (-5 : K45) ^ a.natDegree * aeval theta45 a = γ ^ 2) :
    ∃ E : J45 ℚ, D = (2 : ℤ) • E := by
  rcases hred with ⟨ha_mon, ha_le2, hb_deg, hdvd⟩; rcases hsq with ⟨γ, hγ⟩
  by_cases h0 : a.natDegree = 0
  · rcases hcls with ⟨U_D, hU_D, hD⟩
    have h1_mem : (1 : CoordRing45 ℚ) ∈ j45MumfordIdeal a b := by
      rw [show (1 : CoordRing45 ℚ) = ⟨1, 0⟩ from QuadraticAlgebra.ext rfl rfl,
        Polynomial.eq_one_of_monic_natDegree_zero ha_mon h0]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_D = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hU_D).mpr ⟨1, one_ne_zero, by
        rw [Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one, Ideal.span_singleton_one]⟩
    exact ⟨0, by rw [hD, hmk1, smul_zero]; rfl⟩
  have hhalve := mumford_halving_criteria h_mum ha_mon hdvd hcls
  have hcop_f : IsCoprime a (polyF45 ℚ) :=
    ((Fact.out : Irreducible (polyF45 ℚ)).coprime_iff_not_dvd.mpr fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd ha_mon.ne_zero
      rw [polyF45_natDegree] at this; omega).symm
  have h_from_q_ne : ∀ (p A t : ℚ[X]) (q c₀ : ℚ), q ≠ 0 → c₀ ≠ 0 → p - C q * b = a * t →
      p ^ 2 - C (q ^ 2) * curvePoly45 ℚ = C c₀ * (A ^ 2 * a) →
      ∃ (A₀ h : ℚ[X]) (c : ℚ), A₀.Monic ∧ c ≠ 0 ∧ a ∣ h + b ∧
        curvePoly45 ℚ - h ^ 2 = C c * (A₀ ^ 2 * a) := fun p A t q c₀ hq hc₀ hp_sub hmain => by
    let p₁ := C q⁻¹ * p; let A₁ := C q⁻¹ * A
    have hq_inv : C q⁻¹ * C q = (1 : ℚ[X]) := by rw [← map_mul, inv_mul_cancel₀ hq, map_one]
    have hq2_inv : C q⁻¹ ^ 2 * C (q ^ 2) = (1 : ℚ[X]) := by
      rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hq), map_one]
    have hF_p1 : curvePoly45 ℚ - p₁ ^ 2 = C (-c₀) * (A₁ ^ 2 * a) := by
      have h1' := congrArg (fun P => C q⁻¹ ^ 2 * P) hmain
      dsimp only [p₁, A₁]; rw [map_neg]; linear_combination -h1' - curvePoly45 ℚ * hq2_inv
    have hA₁_ne : A₁ ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num), zero_mul, mul_zero] at hF_p1
      have := congrArg Polynomial.natDegree (sub_eq_zero.mp hF_p1).symm
      rw [Polynomial.natDegree_pow, curvePoly45_natDegree] at this; omega
    let cA := A₁.leadingCoeff; have hcA := Polynomial.leadingCoeff_ne_zero.mpr hA₁_ne
    let A₀ := C cA⁻¹ * A₁; have hA₁_eq : A₁ = C cA * A₀ := by
      dsimp only [A₀]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcA, map_one, one_mul]
    refine ⟨A₀, -p₁, (-c₀) * cA ^ 2,
      by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
         exact inv_mul_cancel₀ hcA,
      mul_ne_zero (neg_ne_zero.mpr hc₀) (pow_ne_zero 2 hcA),
      ⟨-C q⁻¹ * t, by dsimp only [p₁]; linear_combination -C q⁻¹ * hp_sub - b * hq_inv⟩, ?_⟩
    rw [neg_sq, hF_p1, hA₁_eq]; simp only [map_mul, map_pow]; ring
  have hH_eq : ∀ (p A t : ℚ[X]) (q c₀ : ℚ) (γ₁ : K45),
      aeval theta45 p = γ₁ * aeval theta45 A → (c₀ : K45) * aeval theta45 a = γ₁ ^ 2 →
      p - C q * b = a * t → A.natDegree ≤ 2 → 2 * p.natDegree ≤ a.natDegree + 4 →
      p ^ 2 - C (q ^ 2) * curvePoly45 ℚ = C c₀ * (A ^ 2 * a) :=
    fun p A t q c₀ γ₁ haev hγ₁ hp_sub hAd hpd => by
      let H := p ^ 2 - C (q ^ 2) * curvePoly45 ℚ - C c₀ * (A ^ 2 * a)
      have hf_dvd : polyF45 ℚ ∣ H := by
        rw [← aeval_theta45_eq_zero_iff]
        simp only [H, map_sub, map_mul, map_pow, Polynomial.aeval_C, aeval_theta45_curvePoly45,
          mul_zero, sub_zero, eq_ratCast]
        rw [haev]; linear_combination -(aeval theta45 A) ^ 2 * hγ₁
      have ha_dvd : a ∣ H := by
        rcases hdvd with ⟨r, hr⟩
        exact ⟨2 * C q * b * t + a * t ^ 2 - C (q ^ 2) * r - C c₀ * A ^ 2, by
          dsimp only [H]; rw [eq_add_of_sub_eq' hp_sub, eq_add_of_sub_eq' hr, map_pow]; ring⟩
      have hH_deg : H.natDegree ≤ a.natDegree + 4 := (Polynomial.natDegree_sub_le _ _).trans <|
        max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_pow_le.trans hpd) (Polynomial.natDegree_mul_le.trans
            (by rw [Polynomial.natDegree_C, curvePoly45_natDegree]; omega))))
          (Polynomial.natDegree_mul_le.trans (by
            rw [Polynomial.natDegree_C, zero_add]
            have := Polynomial.natDegree_pow_le (p := A) (n := 2)
            exact Polynomial.natDegree_mul_le.trans (by omega)))
      refine sub_eq_zero.mp (by_contra fun hne => ?_)
      have hd := Polynomial.natDegree_le_of_dvd (hcop_f.mul_dvd ha_dvd hf_dvd) hne
      rw [Polynomial.natDegree_mul ha_mon.ne_zero (polyF45_ne_zero ℚ), polyF45_natDegree] at hd
      omega
  rcases (show a.natDegree = 1 ∨ a.natDegree = 2 by omega) with h1 | h2
  · rw [h1, pow_one] at hγ; apply hhalve.2
    rcases reduced_mumford_deg1 ⟨ha_mon, ha_le2, hb_deg, hdvd⟩ h1 with ⟨ha_eq, hb_eq, _⟩
    set u := -a.coeff 0; set y₀ := b.coeff 0
    let L₁ : ((Fin 3 → ℚ) × (Fin 3 → ℚ) × ℚ) →ₗ[ℚ] (K45 × ℚ) :=
      { toFun := fun x =>
          (aeval theta45 (polyOfVec 3 x.2.1) - γ * aeval theta45 (polyOfVec 3 x.1),
           x.2.1 0 + u * x.2.1 1 + u ^ 2 * x.2.1 2 - y₀ * x.2.2)
        map_add' := fun _ _ => Prod.ext (by simp; ring) (by simp; ring)
        map_smul' := fun r ⟨x1, x2, x3⟩ => Prod.ext
          (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul]
              simp only [Algebra.smul_def, eq_ratCast]; ring) (by simp; ring) }
    have hker : LinearMap.ker L₁ ≠ ⊥ := fun hbot => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
        finrank_K45] at this; omega
    rcases (Submodule.ne_bot_iff _).mp hker with ⟨⟨α, β, q⟩, hL0, hne_x⟩
    let A := polyOfVec 3 α; let p := polyOfVec 3 β; let t := C (β 2) * X + C (β 1 + u * β 2)
    have hA_deg : A.natDegree ≤ 2 := polyOfVec_natDegree_le α
    have hp_deg : p.natDegree ≤ 2 := polyOfVec_natDegree_le β
    have hp_sub : p - C q * b = a * t := by
      have hrem : β 0 + u * β 1 + u ^ 2 * β 2 - y₀ * q = 0 := congrArg Prod.snd hL0
      have hremC : C (β 0 + u * β 1 + u ^ 2 * β 2 - y₀ * q) = 0 := by rw [hrem, map_zero]
      rw [ha_eq, hb_eq]; dsimp only [p, polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, t]
      rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
        mul_one, pow_one, map_add, map_sub, map_mul, map_pow] at hremC ⊢
      linear_combination hremC
    have hmain := hH_eq p A t q (-5) γ (sub_eq_zero.mp (congrArg Prod.fst hL0))
      (by simpa using hγ) hp_sub hA_deg (by omega)
    have hq_ne : q ≠ 0 := fun hq0 => by
      rw [hq0, zero_pow (by norm_num), map_zero, zero_mul, sub_zero] at hmain
      have hA_ne : A ≠ 0 := fun hA0 => by
        rw [hA0, zero_pow (by norm_num), zero_mul, mul_zero] at hmain
        exact hne_x (Prod.ext (polyOfVec_injective 3 (by simpa [A] using hA0))
          (Prod.ext (polyOfVec_injective 3 (by simpa [p] using eq_zero_of_pow_eq_zero hmain)) hq0))
      have hd := congrArg Polynomial.natDegree hmain
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul (by norm_num),
        Polynomial.natDegree_mul (pow_ne_zero 2 hA_ne) ha_mon.ne_zero,
        Polynomial.natDegree_pow, h1] at hd; omega
    exact h_from_q_ne p A t q (-5) hq_ne (by norm_num) hp_sub hmain
  · rw [h2] at hγ
    rcases reduced_mumford_deg2 ⟨ha_mon, ha_le2, hb_deg, hdvd⟩ h2 with ⟨ha_eq, hb_eq, _, _, _⟩
    set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
    let γ₀ : K45 := γ / 5; have hγ₀_sq : ((1 : ℚ) : K45) * aeval theta45 a = γ₀ ^ 2 := by
      dsimp only [γ₀]; rw [div_pow, ← hγ]; simp
    let L₂ : ((Fin 3 → ℚ) × (Fin 4 → ℚ) × ℚ) →ₗ[ℚ] (K45 × ℚ × ℚ) :=
      { toFun := fun x =>
          (aeval theta45 (polyOfVec 4 x.2.1) - γ₀ * aeval theta45 (polyOfVec 3 x.1),
           x.2.1 0 - s₂ * x.2.1 2 - s₁ * s₂ * x.2.1 3 - b₀ * x.2.2,
           x.2.1 1 + s₁ * x.2.1 2 + (s₁ ^ 2 - s₂) * x.2.1 3 - b₁ * x.2.2)
        map_add' := fun _ _ => Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))
        map_smul' := fun r ⟨x1, x2, x3⟩ => Prod.ext
          (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul]
              simp only [Algebra.smul_def, eq_ratCast]; ring)
          (Prod.ext (by simp; ring) (by simp; ring)) }
    have hker : LinearMap.ker L₂ ≠ ⊥ := fun hbot => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
        finrank_K45] at this; omega
    rcases (Submodule.ne_bot_iff _).mp hker with ⟨⟨u, v, q⟩, hL0, hne_x⟩
    let A := polyOfVec 3 u; let p := polyOfVec 4 v; let t := C (v 3) * X + C (v 2 + s₁ * v 3)
    have hA_deg : A.natDegree ≤ 2 := polyOfVec_natDegree_le u
    have hp_deg : p.natDegree ≤ 3 := polyOfVec_natDegree_le v
    have hp_sub : p - C q * b = a * t := by
      have hr0 : v 0 - s₂ * v 2 - s₁ * s₂ * v 3 - b₀ * q = 0 := congrArg (fun w => w.2.1) hL0
      have hr1 : v 1 + s₁ * v 2 + (s₁ ^ 2 - s₂) * v 3 - b₁ * q = 0 := congrArg (fun w => w.2.2) hL0
      have hr0C : C (v 0 - s₂ * v 2 - s₁ * s₂ * v 3 - b₀ * q) = 0 := by rw [hr0, map_zero]
      have hr1C : C (v 1 + s₁ * v 2 + (s₁ ^ 2 - s₂) * v 3 - b₁ * q) = 0 := by rw [hr1, map_zero]
      rw [ha_eq, hb_eq]; dsimp only [p, polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, t]
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        pow_zero, mul_one, pow_one, map_add, map_sub, map_mul, map_pow] at hr0C hr1C ⊢
      linear_combination hr0C + X * hr1C
    have hmain := hH_eq p A t q 1 γ₀ (sub_eq_zero.mp (congrArg Prod.fst hL0)) hγ₀_sq hp_sub
      hA_deg (by omega)
    by_cases hq0 : q = 0
    · apply hhalve.1
      rw [hq0, zero_pow (by norm_num), map_zero, zero_mul, sub_zero, map_one, one_mul] at hmain
      have hA_ne : A ≠ 0 := fun hA0 => by
        rw [hA0, zero_pow (by norm_num), zero_mul] at hmain
        exact hne_x (Prod.ext (polyOfVec_injective 3 (by simpa [A] using hA0))
          (Prod.ext (polyOfVec_injective 4 (by simpa [p] using eq_zero_of_pow_eq_zero hmain)) hq0))
      rcases poly_dvd_of_sq_dvd_sq hA_ne ⟨a, hmain⟩ with ⟨L₀, hL₀⟩; have hL₀_sq : L₀ ^ 2 = a :=
        mul_left_cancel₀ (pow_ne_zero 2 hA_ne) (by rw [← mul_pow, ← hL₀, hmain])
      let cL := L₀.leadingCoeff
      have hcL_ne : cL ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 =>
        ha_mon.ne_zero (by rw [← hL₀_sq, h0]; norm_num)
      have hcL_sq : cL ^ 2 = 1 := by
        simpa [Polynomial.leadingCoeff_pow, ha_mon.leadingCoeff] using
          congrArg Polynomial.leadingCoeff hL₀_sq
      refine ⟨C cL⁻¹ * L₀, by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ hcL_ne, ?_⟩
      rw [mul_pow, hL₀_sq, ← map_pow, inv_pow, hcL_sq, inv_one, map_one, one_mul]
    · exact hhalve.2 (h_from_q_ne p A t q 1 hq0 one_ne_zero hp_sub hmain)
theorem j45_x_minus_theta_hom (h_mum : J45MumfordRep ℚ) [Fact (Irreducible (polyF45 ℚ))] :
    ∃ δ : ClassGroup (CoordRing45 ℚ) →* K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range,
      (∀ (D : J45 ℚ) (a b : ℚ[X]), IsReducedMumford45 a b →
        j45ClassOfIdeal D (j45MumfordIdeal a b) →
        ∃ hne : (-5 : K45) ^ a.natDegree * aeval theta45 a ≠ 0,
          δ (Additive.toMul D) = QuotientGroup.mk (Units.mk0 _ hne)) ∧
      (∀ i : Fin 4,
        let x : ℚ := (![-2, -1, 0, 1] : Fin 4 → ℚ) i
        ∃ hne : (5 : K45) * ((x : K45) - theta45) ≠ 0,
          δ (Additive.toMul (j45Basis i)) = QuotientGroup.mk (Units.mk0 _ hne)) := by
  let evalTheta : CoordRing45 ℚ →+* K45 :=
    { toFun := fun w => aeval theta45 w.re, map_one' := map_one _, map_zero' := map_zero _
      map_mul' := fun _ _ => by simp [QuadraticAlgebra.re_mul, aeval_theta45_curvePoly45]
      map_add' := fun _ _ => by simp }
  have hneg5 : (-5 : K45) ≠ 0 := by norm_num
  let φ : ℚ →+* K45 := algebraMap ℚ K45
  have hnorm_sq : ∀ z : CoordRing45 ℚ, aeval theta45 z.re ≠ 0 →
      let g := QuadraticAlgebra.norm z; let g₀ := C g.leadingCoeff⁻¹ * g
      g ≠ 0 ∧ ∃ t : K45, t ≠ 0 ∧ (-5 : K45) ^ g₀.natDegree * aeval theta45 g₀ = t ^ 2 := by
    intro z hz; set p := z.re; set q := z.im; set g := QuadraticAlgebra.norm z
    set g₀ := C g.leadingCoeff⁻¹ * g; have hg_eq : g = p ^ 2 - curvePoly45 ℚ * q ^ 2 := by
      change QuadraticAlgebra.norm z = _; rw [QuadraticAlgebra.norm_def]; simp [p, q, sq, mul_assoc]
    have hp_ne : p ≠ 0 := fun h0 => hz (by rw [h0, map_zero])
    have hφp_ne : φ p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff φ φ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    have hg_ev : aeval theta45 g = (aeval theta45 p) ^ 2 := by
      rw [hg_eq, map_sub, map_pow, map_mul, aeval_theta45_curvePoly45, zero_mul, sub_zero]
    have hg_ne : g ≠ 0 := fun h0 => pow_ne_zero 2 hz (by rw [← hg_ev, h0, map_zero])
    have hg0_deg : g₀.natDegree = g.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))
    have hg0_ev : aeval theta45 g₀ = (φ g.leadingCoeff)⁻¹ * (aeval theta45 p) ^ 2 := by
      rw [show g₀ = C g.leadingCoeff⁻¹ * g from rfl, map_mul, Polynomial.aeval_C, map_inv₀, hg_ev]
    refine ⟨hg_ne, ?_⟩
    have h_even : g.natDegree = 2 * p.natDegree → g.leadingCoeff = p.leadingCoeff ^ 2 →
        ∃ t : K45, t ≠ 0 ∧ (-5 : K45) ^ g₀.natDegree * aeval theta45 g₀ = t ^ 2 := fun hd hlc =>
      ⟨(-5 : K45) ^ p.natDegree * (φ p.leadingCoeff)⁻¹ * aeval theta45 p,
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hneg5) (inv_ne_zero hφp_ne)) hz, by
          rw [hg0_deg, hd, hg0_ev, hlc, map_pow, ← inv_pow, mul_comm 2, pow_mul]; ring⟩
    by_cases hq : q = 0
    · exact h_even
        (by rw [hg_eq, hq, zero_pow (by norm_num), mul_zero, sub_zero, Polynomial.natDegree_pow])
        (by rw [hg_eq, hq, zero_pow (by norm_num), mul_zero, sub_zero, Polynomial.leadingCoeff_pow])
    · have hp2_deg : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
      have hFq2_deg : (curvePoly45 ℚ * q ^ 2).natDegree = 5 + 2 * q.natDegree := by
        rw [Polynomial.natDegree_mul curvePoly45_ne_zero (pow_ne_zero 2 hq),
          curvePoly45_natDegree, Polynomial.natDegree_pow]
      rcases lt_or_gt_of_ne (show 2 * p.natDegree ≠ 5 + 2 * q.natDegree by omega) with hlt | hgt
      · have hlt' : (p ^ 2).natDegree < (curvePoly45 ℚ * q ^ 2).natDegree := by omega
        have hlc : g.leadingCoeff = (-5 : ℚ) * q.leadingCoeff ^ 2 := by
          rw [hg_eq, Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree hlt'),
            Polynomial.leadingCoeff_mul, curvePoly45_leadingCoeff, Polynomial.leadingCoeff_pow]
          ring
        have hφq_ne : φ q.leadingCoeff ≠ 0 :=
          (map_ne_zero_iff φ φ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
        refine ⟨(-5 : K45) ^ (2 + q.natDegree) * (φ q.leadingCoeff)⁻¹ * aeval theta45 p,
          mul_ne_zero (mul_ne_zero (pow_ne_zero _ hneg5) (inv_ne_zero hφq_ne)) hz, ?_⟩
        have hpow5 : (-5 : K45) ^ (5 + 2 * q.natDegree) * (-5 : K45)⁻¹ =
            ((-5 : K45) ^ (2 + q.natDegree)) ^ 2 := by
          rw [show 5 + 2 * q.natDegree = (2 + q.natDegree) * 2 + 1 by omega, pow_succ, mul_assoc,
            mul_inv_cancel₀ hneg5, mul_one, pow_mul]
        rw [hg0_deg, hg0_ev, hlc, hg_eq, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt',
          hFq2_deg, map_mul, map_neg, map_ofNat, map_pow, mul_inv_rev, ← inv_pow]
        linear_combination ((φ q.leadingCoeff)⁻¹ ^ 2 * aeval theta45 p ^ 2) * hpow5
      · have hgt' : (curvePoly45 ℚ * q ^ 2).natDegree < (p ^ 2).natDegree := by omega
        exact h_even (by rw [hg_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt', hp2_deg])
          (by rw [hg_eq, Polynomial.leadingCoeff_sub_of_degree_lt
            (Polynomial.degree_lt_degree hgt'), Polynomial.leadingCoeff_pow])
  let σ : CoordRing45 ℚ →+* CoordRing45 ℚ :=
    { toFun := fun w => ⟨w.re, -w.im⟩, map_one' := QuadraticAlgebra.ext rfl neg_zero
      map_mul' := fun _ _ => QuadraticAlgebra.ext (by simp) (by simp; ring)
      map_zero' := QuadraticAlgebra.ext rfl neg_zero
      map_add' := fun _ _ => QuadraticAlgebra.ext rfl (neg_add _ _) }
  have hσ_mul : ∀ w : CoordRing45 ℚ, w * σ w = ⟨QuadraticAlgebra.norm w, 0⟩ := fun w =>
    QuadraticAlgebra.ext (by simp [σ, QuadraticAlgebra.norm_def]; ring) (by simp [σ]; ring)
  have hσ_ideal : ∀ a b : ℚ[X], Ideal.map σ (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
    intro a b; rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span, Set.image_pair,
      show σ ⟨a, 0⟩ = ⟨a, 0⟩ from QuadraticAlgebra.ext rfl (by simp [σ]),
      show σ ⟨-b, 1⟩ = -(⟨-(-b), 1⟩ : CoordRing45 ℚ) from QuadraticAlgebra.ext (by simp [σ]) rfl]
    apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · simpa using Submodule.neg_mem _ (Ideal.subset_span
        (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton (-(⟨-(-b), 1⟩ : _)))))
  have hspan_monic_eq : ∀ M g : ℚ[X], M.Monic → g ≠ 0 →
      Ideal.span {(⟨M, 0⟩ : CoordRing45 ℚ)} = Ideal.span {⟨g, 0⟩} → M = C g.leadingCoeff⁻¹ * g := by
    intro M g hM hg hspan
    rcases Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span (Set.mem_singleton _))
      with ⟨w₁, hw₁⟩
    rcases Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.subset_span (Set.mem_singleton _))
      with ⟨w₂, hw₂⟩
    have hM_eq : M = g * w₁.re := by simpa using congrArg QuadraticAlgebra.re hw₁
    have hg_eq : g = M * w₂.re := by simpa using congrArg QuadraticAlgebra.re hw₂
    have hw₂_ne : w₂.re ≠ 0 := fun h0 => hg (by rwa [h0, mul_zero] at hg_eq)
    have hdeg_le := Polynomial.natDegree_le_of_dvd ⟨w₁.re, hM_eq⟩ hM.ne_zero
    have hw₂_deg : w₂.re.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hg_eq
      rw [Polynomial.natDegree_mul hM.ne_zero hw₂_ne] at this; omega
    have hw₂_C := Polynomial.eq_C_of_natDegree_eq_zero hw₂_deg
    have hg_eq' : g = M * C g.leadingCoeff := by
      have hglc : g.leadingCoeff = w₂.re.coeff 0 := by
        conv_lhs => rw [hg_eq, Polynomial.leadingCoeff_mul, hM.leadingCoeff, one_mul, hw₂_C,
          Polynomial.leadingCoeff_C]
      rw [hglc, ← hw₂_C, ← hg_eq]
    have hlc_inv : C g.leadingCoeff⁻¹ * C g.leadingCoeff = (1 : ℚ[X]) := by
      rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg), map_one]
    have h1 := congrArg (C g.leadingCoeff⁻¹ * ·) hg_eq'
    linear_combination -M * hlc_inv - h1
  let rep : ClassGroup (CoordRing45 ℚ) → ℚ[X] × ℚ[X] := fun C =>
    Classical.choose (h_mum.2.2.2 (Additive.ofMul C)).exists
  have hrep : ∀ C, IsReducedMumford45 (rep C).1 (rep C).2 ∧
      j45ClassOfIdeal (Additive.ofMul C) (j45MumfordIdeal (rep C).1 (rep C).2) := fun C =>
    Classical.choose_spec (h_mum.2.2.2 (Additive.ofMul C)).exists
  have hrep_ne : ∀ C, (-5 : K45) ^ (rep C).1.natDegree * aeval theta45 (rep C).1 ≠ 0 := fun C =>
    mul_ne_zero (pow_ne_zero _ hneg5)
      (aeval_theta45_ne_zero_of_monic_deg_le_two (hrep C).1.1 (hrep C).1.2.1)
  let δ_fun : ClassGroup (CoordRing45 ℚ) → K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range :=
    fun C => QuotientGroup.mk (Units.mk0 _ (hrep_ne C))
  have hmk0_eq : ∀ x y : K45, x = y → ∀ hx : x ≠ 0, ∃ hy : y ≠ 0,
      (QuotientGroup.mk (Units.mk0 x hx) : K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range) =
        QuotientGroup.mk (Units.mk0 y hy) := by rintro x _ rfl hx; exact ⟨hx, rfl⟩
  have hδ_eval : ∀ (D : J45 ℚ) (a b : ℚ[X]), IsReducedMumford45 a b →
      j45ClassOfIdeal D (j45MumfordIdeal a b) →
      ∃ hne : (-5 : K45) ^ a.natDegree * aeval theta45 a ≠ 0,
        δ_fun (Additive.toMul D) = QuotientGroup.mk (Units.mk0 _ hne) := fun D a b hred hcls => by
    let C := Additive.toMul D
    have hpair : rep C = (a, b) := (h_mum.2.2.2 D).unique (by simpa [C] using hrep C) ⟨hred, hcls⟩
    exact hmk0_eq _ _ (congrArg (fun p : ℚ[X] => (-5 : K45) ^ p.natDegree * aeval theta45 p)
      (congrArg Prod.fst hpair)) (hrep_ne C)
  let δ : ClassGroup (CoordRing45 ℚ) →* K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range :=
    { toFun := δ_fun
      map_one' := by
        have hI0 : j45MumfordIdeal (1 : ℚ[X]) 0 = ⊤ :=
          (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _))
        rcases hδ_eval 0 1 0
          ⟨Polynomial.monic_one, by simp, by simp [Polynomial.degree_one], one_dvd _⟩
          ⟨1, by rw [hI0, Units.val_one, FractionalIdeal.coeIdeal_top], by rw [map_one]; rfl⟩
          with ⟨hne, hδ⟩
        rw [toMul_zero] at hδ
        rw [hδ, show Units.mk0 _ hne = 1 from Units.ext (by simp), QuotientGroup.mk_one]
      map_mul' := fun C₁ C₂ => by
        let C₃ := C₁ * C₂; let a₁ := (rep C₁).1; let b₁ := (rep C₁).2
        let a₂ := (rep C₂).1; let b₂ := (rep C₂).2; let a₃ := (rep C₃).1; let b₃ := (rep C₃).2
        let I : ℚ[X] → ℚ[X] → Ideal (CoordRing45 ℚ) := j45MumfordIdeal
        have hmul_c := fun C => h_mum.2.2.1 (rep C).1 (rep C).2 (hrep C).1.1 (hrep C).1.2.2.2
        have haev_ne := fun C =>
          aeval_theta45_ne_zero_of_monic_deg_le_two (hrep C).1.1 (hrep C).1.2.1
        rcases (hrep C₁).2 with ⟨U₁, hU₁_coe, hU₁_cls⟩
        rcases (hrep C₂).2 with ⟨U₂, hU₂_coe, hU₂_cls⟩
        rcases (hrep C₃).2 with ⟨U₃, hU₃_coe, hU₃_cls⟩
        have hmk1 := (Additive.ofMul.injective hU₁_cls).symm
        have hmk2 := (Additive.ofMul.injective hU₂_cls).symm
        have hmk3 := (Additive.ofMul.injective hU₃_cls).symm
        rcases j45MumfordIdeal_unit h_mum a₃ (-b₃) (hrep C₃).1.1
          (by simpa [neg_sq] using (hrep C₃).1.2.2.2) with ⟨U3m, hU3m_coe⟩
        have hmk3_inv : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U3m = C₃⁻¹ := by
          have hprod1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₃ * U3m) = 1 :=
            (ClassGroup.mk_eq_one_of_coe_ideal (by
              rw [Units.val_mul, hU₃_coe, hU3m_coe, FractionalIdeal.coeIdeal_mul])).mpr
              ⟨⟨a₃, 0⟩, fun h0 => (hrep C₃).1.1.ne_zero (congrArg QuadraticAlgebra.re h0),
                hmul_c C₃⟩
          rw [map_mul, hmk3] at hprod1; exact eq_inv_of_mul_eq_one_right hprod1
        rcases (ClassGroup.mk_eq_one_of_coe_ideal (I := U₁ * U₂ * U3m)
          (I' := I a₁ b₁ * I a₂ b₂ * I a₃ (-b₃)) (by
          rw [Units.val_mul, Units.val_mul, hU₁_coe, hU₂_coe, hU3m_coe,
            FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul])).mp
          (by rw [map_mul, map_mul, hmk1, hmk2, hmk3_inv]; exact mul_inv_cancel C₃)
          with ⟨z, _, hprod⟩
        rcases Ideal.mem_span_singleton.mp (hprod ▸ Ideal.mul_mem_mul
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
            (Ideal.subset_span (Set.mem_insert _ _))) (Ideal.subset_span (Set.mem_insert _ _)))
          with ⟨w, hw⟩
        have hz_ev : aeval theta45 z.re ≠ 0 := fun h0 => by
          have hev := congrArg evalTheta hw; simp only [map_mul] at hev
          rw [show evalTheta z = 0 from h0, zero_mul] at hev
          exact mul_ne_zero (mul_ne_zero (haev_ne C₁) (haev_ne C₂)) (haev_ne C₃) hev
        have hprod_conj : I a₁ (-b₁) * I a₂ (-b₂) * I a₃ b₃ = Ideal.span {σ z} := by
          simpa [I, Ideal.map_mul, Ideal.map_span, hσ_ideal] using congrArg (Ideal.map σ) hprod
        have hspan_eq : Ideal.span {(⟨a₁ * a₂ * a₃, 0⟩ : CoordRing45 ℚ)} =
            Ideal.span {⟨QuadraticAlgebra.norm z, 0⟩} := by
          have h1 : ((I a₁ b₁ * I a₁ (-b₁)) * (I a₂ b₂ * I a₂ (-b₂))) * (I a₃ b₃ * I a₃ (-b₃)) =
              Ideal.span {z} * Ideal.span {σ z} := by rw [← hprod, ← hprod_conj]; ac_rfl
          dsimp only [I] at h1
          rw [hmul_c C₁, hmul_c C₂, hmul_c C₃, Ideal.span_singleton_mul_span_singleton,
            Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
            hσ_mul z] at h1
          rwa [show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ * ⟨a₃, 0⟩ = ⟨a₁ * a₂ * a₃, 0⟩ from
            QuadraticAlgebra.ext (by simp) (by simp)] at h1
        let M := a₁ * a₂ * a₃
        have hM_mon : M.Monic := ((hrep C₁).1.1.mul (hrep C₂).1.1).mul (hrep C₃).1.1
        rcases hnorm_sq z hz_ev with ⟨hg_ne, t, ht_ne, ht_sq⟩
        have hM_sq : (-5 : K45) ^ M.natDegree * aeval theta45 M = t ^ 2 := by
          rw [hspan_monic_eq M _ hM_mon hg_ne hspan_eq]; exact ht_sq
        have hM_deg : M.natDegree = a₁.natDegree + a₂.natDegree + a₃.natDegree := by
          rw [show M = (a₁ * a₂) * a₃ from rfl,
            Polynomial.Monic.natDegree_mul ((hrep C₁).1.1.mul (hrep C₂).1.1) (hrep C₃).1.1,
            Polynomial.Monic.natDegree_mul (hrep C₁).1.1 (hrep C₂).1.1]
        have hprod_sq : ((-5 : K45) ^ a₁.natDegree * aeval theta45 a₁) *
            ((-5 : K45) ^ a₂.natDegree * aeval theta45 a₂) *
            ((-5 : K45) ^ a₃.natDegree * aeval theta45 a₃) = t ^ 2 := by
          rw [hM_deg, show M = a₁ * a₂ * a₃ from rfl, map_mul, map_mul, pow_add, pow_add] at hM_sq
          linear_combination hM_sq
        let u₁ := Units.mk0 _ (hrep_ne C₁); let u₂ := Units.mk0 _ (hrep_ne C₂)
        let u₃ := Units.mk0 _ (hrep_ne C₃); let v := Units.mk0 t ht_ne
        have hu : u₁ * u₂ * u₃ = v ^ 2 := Units.ext (by simpa [u₁, u₂, u₃, v, sq] using hprod_sq)
        change (QuotientGroup.mk u₃ : K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range) =
          QuotientGroup.mk u₁ * QuotientGroup.mk u₂
        rw [← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq, MonoidHom.mem_range]
        refine ⟨(u₁ * u₂)⁻¹ * v, ?_⟩
        rw [powMonoidHom_apply, mul_pow, ← hu, sq ((u₁ * u₂)⁻¹), mul_assoc ((u₁ * u₂)⁻¹),
          ← mul_assoc ((u₁ * u₂)⁻¹) (u₁ * u₂), inv_mul_cancel, one_mul] }
  refine ⟨δ, hδ_eval, fun i => ?_⟩; let x := (![-2, -1, 0, 1] : Fin 4 → ℚ) i
  have hpt : ∀ (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval x)
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval x ≠ 0),
      ∃ hne : (5 : K45) * ((x : K45) - theta45) ≠ 0,
        δ (Additive.toMul (j45Point x 5 hy hs)) = QuotientGroup.mk (Units.mk0 _ hne) := by
    intro hy hs; let a : ℚ[X] := X - C x; rcases hδ_eval (j45Point x 5 hy hs) a (C 5)
      ⟨Polynomial.monic_X_sub_C x, by simp [a],
        by simp [a, Polynomial.degree_C (by norm_num : (5 : ℚ) ≠ 0), Polynomial.degree_X_sub_C],
        by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp [← hy]⟩
      ⟨j45PointUnit x 5 hy hs, rfl, rfl⟩ with ⟨hne, hδ⟩
    rcases hmk0_eq _ ((5 : K45) * ((x : K45) - theta45))
      (by simp only [a, Polynomial.natDegree_X_sub_C, pow_one, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]; ring) hne with ⟨hne', hq⟩
    exact ⟨hne', hδ.trans hq⟩
  fin_cases i <;> exact hpt _ _
end SingmastersConjecture
