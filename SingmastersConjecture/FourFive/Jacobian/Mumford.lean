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
theorem j45_mumford_representation (k : Type*) [Field k] [Fact ((5 : k) ≠ 0)]
    (h2 : (2 : k) ≠ 0) (hsf : Squarefree (polyF45 k)) :
    J45MumfordRep k :=
by
  have h5 : (5 : k) ≠ 0 := Fact.out
  let S := nonZeroDivisors (CoordRing45 k)
  let K := FractionRing (CoordRing45 k)
  have hdegF : (curvePoly45 k).natDegree = 5 := by
    have hX5 : ((5 : Polynomial k) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [show (5 : Polynomial k) = Polynomial.C (5 : k) from rfl,
        Polynomial.natDegree_C_mul h5, Polynomial.natDegree_X_pow]
    have hlow : (-(25 : Polynomial k) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 :=
        by
      compute_degree!
    have heq : curvePoly45 k =
        (5 : Polynomial k) * Polynomial.X ^ 5 +
        (-(25 : Polynomial k) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]
      ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hFne : curvePoly45 k ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegF
    omega
  have hFsf : Squarefree (curvePoly45 k) := by
    intro r hr
    apply hsf r
    rcases hr with ⟨t, ht⟩
    refine ⟨Polynomial.C (5 : k)⁻¹ * t, ?_⟩
    have h5inv : Polynomial.C (5 : k)⁻¹ * (5 : Polynomial k) = 1 := by
      rw [show (5 : Polynomial k) = Polynomial.C (5 : k) from rfl,
        ← map_mul, inv_mul_cancel₀ h5, map_one]
    calc polyF45 k = Polynomial.C (5 : k)⁻¹ * (5 : Polynomial k) * polyF45 k := by
            rw [h5inv, one_mul]
      _ = Polynomial.C (5 : k)⁻¹ * curvePoly45 k := by rw [mul_assoc]; rfl
      _ = Polynomial.C (5 : k)⁻¹ * (r * r * t) := by rw [ht]
      _ = r * r * (Polynomial.C (5 : k)⁻¹ * t) := by ring
  have hF_sub_sq : ∀ b : Polynomial k,
      curvePoly45 k - b ^ 2 ≠ 0 ∧
      (curvePoly45 k - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
    intro b
    have hdeg : (curvePoly45 k - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
      by_cases hb0 : b = 0
      · simp [hb0, hdegF]
      · have hbd : (b ^ 2).natDegree = 2 * b.natDegree := Polynomial.natDegree_pow b 2
        rcases lt_or_gt_of_ne (show (b ^ 2).natDegree ≠ (curvePoly45 k).natDegree by omega) with
          hlt | hgt
        · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegF]
          omega
        · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hgt, hbd]
          omega
    refine ⟨?_, hdeg⟩
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hbezout : ∀ a b q : Polynomial k, curvePoly45 k - b ^ 2 = a * q →
      ∃ u v w : Polynomial k, u * a + v * q + w * (2 * b) = 1 := by
    intro a b q hq
    let J : Ideal (Polynomial k) := Ideal.span {a, q, 2 * b}
    let g : Polynomial k := Submodule.IsPrincipal.generator J
    have hJ_eq : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hga : g ∣ a := Ideal.mem_span_singleton.mp
      (hJ_eq.symm ▸ Ideal.subset_span (Set.mem_insert a {q, 2 * b}))
    have hgq : g ∣ q := Ideal.mem_span_singleton.mp
      (hJ_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert q {2 * b})))
    have hg2b : g ∣ 2 * b := Ideal.mem_span_singleton.mp
      (hJ_eq.symm ▸ Ideal.subset_span
        (Set.mem_insert_of_mem a (Set.mem_insert_of_mem q (Set.mem_singleton (2 * b)))))
    have hgb : g ∣ b := by
      rcases hg2b with ⟨t, ht⟩
      refine ⟨Polynomial.C (2 : k)⁻¹ * t, ?_⟩
      have h2inv : Polynomial.C (2 : k)⁻¹ * (2 : Polynomial k) = 1 := by
        rw [show (2 : Polynomial k) = Polynomial.C (2 : k) from rfl,
          ← map_mul, inv_mul_cancel₀ h2, map_one]
      calc b = Polynomial.C (2 : k)⁻¹ * (2 : Polynomial k) * b := by rw [h2inv, one_mul]
        _ = Polynomial.C (2 : k)⁻¹ * (2 * b) := by rw [mul_assoc]
        _ = Polynomial.C (2 : k)⁻¹ * (g * t) := by rw [ht]
        _ = g * (Polynomial.C (2 : k)⁻¹ * t) := by ring
    have hggF : g * g ∣ curvePoly45 k := by
      have h1 : g * g ∣ a * q := mul_dvd_mul hga hgq
      have h2' : g * g ∣ b * b := mul_dvd_mul hgb hgb
      have hsum : a * q + b * b = curvePoly45 k := by rw [← hq]; ring
      rw [← hsum]
      exact dvd_add h1 h2'
    have hg_unit : IsUnit g := hFsf g hggF
    have hJ_top : J = ⊤ := by
      rw [← hJ_eq]
      exact Ideal.span_singleton_eq_top.mpr hg_unit
    have h1_mem : (1 : Polynomial k) ∈
        Submodule.span (Polynomial k) (insert a ({q, 2 * b} : Set (Polynomial k))) := by
      change (1 : Polynomial k) ∈ J
      rw [hJ_top]
      trivial
    rw [Submodule.mem_span_insert] at h1_mem
    rcases h1_mem with ⟨u, z, hz, h1eq⟩
    change z ∈ Ideal.span {q, 2 * b} at hz
    rw [Ideal.mem_span_pair] at hz
    rcases hz with ⟨v, w, hvw⟩
    refine ⟨u, v, w, ?_⟩
    rw [smul_eq_mul] at h1eq
    linear_combination -h1eq + hvw
  have hmum_cong : ∀ a b₁ b₂ t : Polynomial k, b₁ - b₂ = a * t →
      j45MumfordIdeal a b₁ = j45MumfordIdeal a b₂ := by
    intro a b₁ b₂ t ht
    apply le_antisymm <;> rw [j45MumfordIdeal, Ideal.span_le] <;> rintro z (rfl | rfl) <;>
      rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hsub := Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 k)
          (Set.mem_singleton ⟨-b₂, 1⟩)))
        (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 k) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 k) {⟨-b₂, 1⟩})))
      have heq : (⟨-b₁, 1⟩ : CoordRing45 k) = ⟨-b₂, 1⟩ - ⟨a, 0⟩ * ⟨t, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
        linear_combination -ht
      rwa [heq]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hadd := Ideal.add_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 k)
          (Set.mem_singleton ⟨-b₁, 1⟩)))
        (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 k) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 k) {⟨-b₁, 1⟩})))
      have heq : (⟨-b₂, 1⟩ : CoordRing45 k) = ⟨-b₁, 1⟩ + ⟨a, 0⟩ * ⟨t, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
        linear_combination ht
      rwa [heq]
  have h_monic_gen : ∀ J : Ideal (Polynomial k), J ≠ ⊥ →
      ∃ g : Polynomial k, g.Monic ∧ J = Ideal.span {g} := by
    intro J hJ
    let g₀ := Submodule.IsPrincipal.generator J
    have hJ0 : Ideal.span {g₀} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg₀ : g₀ ≠ 0 := by
      intro h0
      apply hJ
      rw [← hJ0, h0, Ideal.span_singleton_eq_bot]
    refine ⟨g₀ * Polynomial.C g₀.leadingCoeff⁻¹,
      Polynomial.monic_mul_leadingCoeff_inv hg₀, ?_⟩
    have hu : IsUnit (Polynomial.C g₀.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀)).isUnit
    rw [Ideal.span_singleton_mul_right_unit hu g₀, hJ0]
  have h_hnf : ∀ I : Ideal (CoordRing45 k), I ≠ ⊥ →
      ∃ c a b : Polynomial k, c.Monic ∧ a.Monic ∧ b.degree < a.degree ∧
        a ∣ curvePoly45 k - b ^ 2 ∧
        I = Ideal.span {⟨c, 0⟩} * j45MumfordIdeal a b := by
    intro I hI
    let J_im : Ideal (Polynomial k) :=
      { carrier := {q : Polynomial k | ∃ p : Polynomial k, (⟨p, q⟩ : CoordRing45 k) ∈ I}
        zero_mem' := ⟨0, I.zero_mem⟩
        add_mem' := by
          rintro q₁ q₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
          exact ⟨p₁ + p₂, I.add_mem hp₁ hp₂⟩
        smul_mem' := by
          rintro r q ⟨p, hp⟩
          refine ⟨r * p, ?_⟩
          have hmul := I.mul_mem_left (⟨r, 0⟩ : CoordRing45 k) hp
          convert hmul using 1
          apply QuadraticAlgebra.ext <;> simp }
    have hJim_ne : J_im ≠ ⊥ := by
      intro hbot
      apply hI
      rw [eq_bot_iff]
      intro z hz
      change z = 0
      have hzim : z.im = 0 := by
        have hmem : z.im ∈ J_im := ⟨z.re, by simpa using hz⟩
        rw [hbot] at hmem
        exact hmem
      have hzre : z.re = 0 := by
        have hmul := I.mul_mem_left (⟨0, 1⟩ : CoordRing45 k) hz
        have hmem : z.re ∈ J_im := ⟨curvePoly45 k * z.im, by
          convert hmul using 1
          apply QuadraticAlgebra.ext <;> simp [mul_comm]⟩
        rw [hbot] at hmem
        exact hmem
      exact QuadraticAlgebra.ext hzre hzim
    rcases h_monic_gen J_im hJim_ne with ⟨c, hc_monic, hJim_eq⟩
    have hc_mem : c ∈ J_im := by rw [hJim_eq]; exact Ideal.subset_span (Set.mem_singleton c)
    rcases hc_mem with ⟨p₀, hp₀⟩
    have hp₀_mem : p₀ ∈ J_im := by
      refine ⟨curvePoly45 k * c, ?_⟩
      convert I.mul_mem_left (⟨0, 1⟩ : CoordRing45 k) hp₀ using 1
      apply QuadraticAlgebra.ext <;> simp [mul_comm]
    rw [hJim_eq, Ideal.mem_span_singleton] at hp₀_mem
    rcases hp₀_mem with ⟨b₀', hb₀'⟩
    let b₀ : Polynomial k := -b₀'
    have hb₀_in : (⟨-(c * b₀), c⟩ : CoordRing45 k) ∈ I := by
      convert hp₀ using 1
      apply QuadraticAlgebra.ext
      · simp [b₀, hb₀']
      · rfl
    let J_re : Ideal (Polynomial k) :=
      { carrier := {p : Polynomial k | (⟨p, 0⟩ : CoordRing45 k) ∈ I}
        zero_mem' := I.zero_mem
        add_mem' := by
          intro p₁ p₂ hp₁ hp₂
          have hadd := I.add_mem hp₁ hp₂
          change (⟨p₁ + p₂, 0⟩ : CoordRing45 k) ∈ I
          convert hadd using 1
          apply QuadraticAlgebra.ext <;> simp
        smul_mem' := by
          intro r p hp
          have hmul := I.mul_mem_left (⟨r, 0⟩ : CoordRing45 k) hp
          change (⟨r • p, 0⟩ : CoordRing45 k) ∈ I
          convert hmul using 1
          apply QuadraticAlgebra.ext <;> simp }
    have hJre_ne : J_re ≠ ⊥ := by
      intro hbot
      have hmem : c * (curvePoly45 k - b₀ ^ 2) ∈ J_re := by
        have hmul := I.mul_mem_left (⟨b₀, 1⟩ : CoordRing45 k) hb₀_in
        change (⟨c * (curvePoly45 k - b₀ ^ 2), 0⟩ : CoordRing45 k) ∈ I
        convert hmul using 1
        apply QuadraticAlgebra.ext <;> simp <;> ring
      rw [hbot] at hmem
      exact mul_ne_zero hc_monic.ne_zero (hF_sub_sq b₀).1 hmem
    rcases h_monic_gen J_re hJre_ne with ⟨d, hd_monic, hJre_eq⟩
    have hd_in : (⟨d, 0⟩ : CoordRing45 k) ∈ I := by
      have : d ∈ J_re := by rw [hJre_eq]; exact Ideal.subset_span (Set.mem_singleton d)
      exact this
    have hd_im : d ∈ J_im := by
      refine ⟨0, ?_⟩
      convert I.mul_mem_left (⟨0, 1⟩ : CoordRing45 k) hd_in using 1
      apply QuadraticAlgebra.ext <;> simp
    rw [hJim_eq, Ideal.mem_span_singleton] at hd_im
    rcases hd_im with ⟨a, ha_eq⟩
    have ha_monic : a.Monic := by
      have hlc : d.leadingCoeff = c.leadingCoeff * a.leadingCoeff := by
        rw [ha_eq, Polynomial.leadingCoeff_mul]
      rw [hd_monic.leadingCoeff, hc_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    let b : Polynomial k := b₀ %ₘ a
    let qb : Polynomial k := b₀ /ₘ a
    have hbd : b.degree < a.degree := Polynomial.degree_modByMonic_lt b₀ ha_monic
    have hdiv : b + a * qb = b₀ := Polynomial.modByMonic_add_div b₀ a
    have hcb_in : (⟨-(c * b), c⟩ : CoordRing45 k) ∈ I := by
      have hadd := I.add_mem hb₀_in (I.mul_mem_left (⟨qb, 0⟩ : CoordRing45 k) hd_in)
      convert hadd using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero, ha_eq]
        linear_combination -c * hdiv
      · simp
    have ha_dvd : a ∣ curvePoly45 k - b ^ 2 := by
      have hmem : c * (curvePoly45 k - b ^ 2) ∈ J_re := by
        have hmul := I.mul_mem_left (⟨b, 1⟩ : CoordRing45 k) hcb_in
        change (⟨c * (curvePoly45 k - b ^ 2), 0⟩ : CoordRing45 k) ∈ I
        convert hmul using 1
        apply QuadraticAlgebra.ext <;> simp <;> ring
      rw [hJre_eq, Ideal.mem_span_singleton, ha_eq] at hmem
      exact (mul_dvd_mul_iff_left hc_monic.ne_zero).mp hmem
    refine ⟨c, a, b, hc_monic, ha_monic, hbd, ha_dvd, ?_⟩
    apply le_antisymm
    · intro z hz
      have hzim : z.im ∈ J_im := ⟨z.re, by simpa using hz⟩
      rw [hJim_eq, Ideal.mem_span_singleton] at hzim
      rcases hzim with ⟨r, hr⟩
      have hzre_mem : z.re + r * c * b ∈ J_re := by
        have hsub := I.sub_mem hz (I.mul_mem_left (⟨r, 0⟩ : CoordRing45 k) hcb_in)
        change (⟨z.re + r * c * b, 0⟩ : CoordRing45 k) ∈ I
        convert hsub using 1
        apply QuadraticAlgebra.ext
        · simp [mul_assoc]
        · simp [hr, mul_comm]
      rw [hJre_eq, Ideal.mem_span_singleton, ha_eq] at hzre_mem
      rcases hzre_mem with ⟨s, hs⟩
      have hgen1 : (⟨c, 0⟩ : CoordRing45 k) * ⟨a, 0⟩ ∈
          Ideal.span {(⟨c, 0⟩ : CoordRing45 k)} * j45MumfordIdeal a b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hgen2 : (⟨c, 0⟩ : CoordRing45 k) * ⟨-b, 1⟩ ∈
          Ideal.span {(⟨c, 0⟩ : CoordRing45 k)} * j45MumfordIdeal a b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcomb := Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨s, 0⟩ : CoordRing45 k) hgen1)
        (Ideal.mul_mem_left _ (⟨r, 0⟩ : CoordRing45 k) hgen2)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero]
        linear_combination hs
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
          mul_one, add_zero, zero_add]
        rw [hr]; ring
    · rw [j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
      rw [SetLike.mem_coe]
      rcases hx with rfl
      rcases hy with rfl | rfl
      · convert hd_in using 1
        apply QuadraticAlgebra.ext <;> simp [ha_eq]
      · convert hcb_in using 1
        apply QuadraticAlgebra.ext <;> simp
  have h_conj : ∀ a b : Polynomial k, a.Monic → a ∣ curvePoly45 k - b ^ 2 →
      j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩} := by
    intro a b _ hdvd
    rcases hdvd with ⟨q, hq⟩
    apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · refine ⟨⟨q, 0⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, mul_one, mul_zero, add_zero, neg_neg, neg_mul]
          linear_combination hq
        · simp
    · rw [Ideal.span_singleton_le_iff_mem]
      rcases hbezout a b q hq with ⟨u, v, w, huvw⟩
      have he1 : (⟨a, 0⟩ : CoordRing45 k) * ⟨a, 0⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he2 : (⟨-b, 1⟩ : CoordRing45 k) * ⟨-(-b), 1⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3a : (⟨a, 0⟩ : CoordRing45 k) * ⟨-(-b), 1⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3b : (⟨-b, 1⟩ : CoordRing45 k) * ⟨a, 0⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he3 := Ideal.sub_mem _ he3a he3b
      have hcomb := Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 k) he1)
          (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 k) he2))
        (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 k) he3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_neg, neg_mul]
        linear_combination -a * huvw - v * hq
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_neg]
        ring
  have h_ded : IsDedekindDomain (CoordRing45 k) := by
    rw [isDedekindDomain_iff_mul_inv_cancel (K := K)]
    intro J hJ
    rw [FractionalIdeal.mul_inv_cancel_iff_isUnit K]
    rcases FractionalIdeal.exists_eq_spanSingleton_mul J with ⟨x, I, hx_ne, hJ_eq⟩
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hI0 : I = Ideal.span {(0 : CoordRing45 k)} :=
        hbot.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm
      have hJ0 : J = 0 := by
        rw [hJ_eq, hI0, FractionalIdeal.coeIdeal_span_singleton, map_zero,
          FractionalIdeal.spanSingleton_mul_spanSingleton, mul_zero,
          ← map_zero (algebraMap (CoordRing45 k) (FractionRing (CoordRing45 k))),
          ← FractionalIdeal.coeIdeal_span_singleton]
        exact FractionalIdeal.coeIdeal_eq_zero.mpr (Ideal.span_singleton_eq_bot.mpr rfl)
      exact hJ (by rw [FractionalIdeal.bot_eq_zero]; exact hJ0)
    rcases h_hnf I hI_ne with ⟨c, a, b, hc_monic, ha_monic, _, ha_dvd, hI_eq⟩
    have h_mul : I * j45MumfordIdeal a (-b) = Ideal.span {⟨c * a, 0⟩} := by
      rw [hI_eq, Ideal.mul_assoc, h_conj a b ha_monic ha_dvd,
        Ideal.span_singleton_mul_span_singleton]
      rw [show (⟨c, 0⟩ : CoordRing45 k) * ⟨a, 0⟩ = ⟨c * a, 0⟩ by
        apply QuadraticAlgebra.ext <;> simp]
    let z : CoordRing45 k := ⟨c * a, 0⟩
    have hz_ne : z ≠ 0 := by
      intro h0
      exact mul_ne_zero hc_monic.ne_zero ha_monic.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hxmap : algebraMap (CoordRing45 k) K x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx_ne
    have hzmap : algebraMap (CoordRing45 k) K z ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hz_ne
    let J' : FractionalIdeal S K :=
      FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 k) K x *
          (algebraMap (CoordRing45 k) K z)⁻¹) *
        (j45MumfordIdeal a (-b) : FractionalIdeal S K)
    refine isUnit_iff_exists_inv.mpr ⟨J', ?_⟩
    rw [hJ_eq]
    dsimp only [J']
    rw [mul_mul_mul_comm, FractionalIdeal.spanSingleton_mul_spanSingleton,
      ← FractionalIdeal.coeIdeal_mul, h_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← mul_assoc, inv_mul_cancel₀ hxmap, one_mul,
      FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hzmap,
      FractionalIdeal.spanSingleton_one]
  let mkUnit : ∀ (a b : Polynomial k), a.Monic → a ∣ curvePoly45 k - b ^ 2 →
      (FractionalIdeal S K)ˣ := fun a b ha hdvd =>
    Units.mkOfMulEqOne
      (j45MumfordIdeal a b : FractionalIdeal S K)
      (FractionalIdeal.spanSingleton S
          (algebraMap (CoordRing45 k) K ⟨a, 0⟩)⁻¹ *
        (j45MumfordIdeal a (-b) : FractionalIdeal S K))
      (by
        have hane : (⟨a, 0⟩ : CoordRing45 k) ≠ 0 := fun h0 =>
          ha.ne_zero (congrArg QuadraticAlgebra.re h0)
        have hamap : algebraMap (CoordRing45 k) K ⟨a, 0⟩ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, h_conj a b ha hdvd,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one])
  have h_red_prod : ∀ (a b q : Polynomial k), curvePoly45 k - b ^ 2 = a * q →
      let cq := q.leadingCoeff
      let a' := q * Polynomial.C cq⁻¹
      j45MumfordIdeal a b * j45MumfordIdeal a' b = Ideal.span {⟨-b, 1⟩} := by
    intro a b q hq
    dsimp only
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact (hF_sub_sq b).1 hq
    let cq := q.leadingCoeff
    have hcq : cq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let a' := q * Polynomial.C cq⁻¹
    have hcinv : Polynomial.C cq⁻¹ * Polynomial.C cq = (1 : Polynomial k) := by
      rw [← map_mul, inv_mul_cancel₀ hcq, map_one]
    have hqa' : q = Polynomial.C cq * a' := by
      dsimp only [a']
      calc q = q * (Polynomial.C cq⁻¹ * Polynomial.C cq) := by rw [hcinv, mul_one]
        _ = Polynomial.C cq * (q * Polynomial.C cq⁻¹) := by ring
    apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · refine ⟨⟨Polynomial.C cq⁻¹ * b, Polynomial.C cq⁻¹⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one, neg_mul]
          calc a * a' = Polynomial.C cq⁻¹ * (a * (Polynomial.C cq * a')) := by
                calc a * a' = (Polynomial.C cq⁻¹ * Polynomial.C cq) * (a * a') := by
                        rw [hcinv, one_mul]
                  _ = Polynomial.C cq⁻¹ * (a * (Polynomial.C cq * a')) := by ring
            _ = Polynomial.C cq⁻¹ * (a * q) := by rw [← hqa']
            _ = Polynomial.C cq⁻¹ * (curvePoly45 k - b ^ 2) := by rw [← hq]
            _ = -(b * (Polynomial.C cq⁻¹ * b)) + curvePoly45 k * Polynomial.C cq⁻¹ := by ring
        · simp only [QuadraticAlgebra.im_mul, mul_zero, add_zero, one_mul, neg_mul]
          ring
      · exact dvd_mul_left _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
    · rw [Ideal.span_singleton_le_iff_mem]
      rcases hbezout a b q hq with ⟨u, v, w, huvw⟩
      have hg1 : (⟨a, 0⟩ : CoordRing45 k) * ⟨-b, 1⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a' b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hg2 : (⟨Polynomial.C cq, 0⟩ : CoordRing45 k) * (⟨-b, 1⟩ * ⟨a', 0⟩) ∈
          j45MumfordIdeal a b * j45MumfordIdeal a' b :=
        Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert _ _)))
      have hg3a : (⟨Polynomial.C cq, 0⟩ : CoordRing45 k) * (⟨a, 0⟩ * ⟨a', 0⟩) ∈
          j45MumfordIdeal a b * j45MumfordIdeal a' b :=
        Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
            (Ideal.subset_span (Set.mem_insert _ _)))
      have hg3b : (⟨-b, 1⟩ : CoordRing45 k) * ⟨-b, 1⟩ ∈
          j45MumfordIdeal a b * j45MumfordIdeal a' b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hg3 := Ideal.sub_mem _ hg3a hg3b
      have hcomb := Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 k) hg1)
          (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 k) hg2))
        (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 k) hg3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_mul, mul_neg]
        linear_combination b * huvw + w * hq + (w * a - b * v) * hqa'
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg]
        linear_combination -huvw + v * hqa'
  have h_reduce : ∀ (D : J45 k) (n : ℕ) (a b : Polynomial k),
      a.Monic → a.natDegree = n → b.degree < a.degree → a ∣ curvePoly45 k - b ^ 2 →
      j45ClassOfIdeal D (j45MumfordIdeal a b) →
      ∃ p : Polynomial k × Polynomial k,
        IsReducedMumford45 p.1 p.2 ∧ j45ClassOfIdeal D (j45MumfordIdeal p.1 p.2) := by
    intro D n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b ha hdeg hbd hdvd hD
      by_cases hle2 : n ≤ 2
      · exact ⟨(a, b), ⟨ha, by rw [hdeg]; exact hle2, hbd, hdvd⟩, hD⟩
      · rcases hdvd with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hq
          exact (hF_sub_sq b).1 hq
        let cq := q.leadingCoeff
        have hcq : cq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
        let a' := q * Polynomial.C cq⁻¹
        have ha' : a'.Monic := Polynomial.monic_mul_leadingCoeff_inv hq_ne
        have ha'_deg : a'.natDegree = q.natDegree := Polynomial.natDegree_mul_C (inv_ne_zero hcq)
        have hcinv : Polynomial.C cq⁻¹ * Polynomial.C cq = (1 : Polynomial k) := by
          rw [← map_mul, inv_mul_cancel₀ hcq, map_one]
        have hqa' : q = Polynomial.C cq * a' := by
          dsimp only [a']
          calc q = q * (Polynomial.C cq⁻¹ * Polynomial.C cq) := by rw [hcinv, mul_one]
            _ = Polynomial.C cq * (q * Polynomial.C cq⁻¹) := by ring
        have ha'_dvd_b : a' ∣ curvePoly45 k - b ^ 2 :=
          ⟨a * Polynomial.C cq, by rw [hq, hqa']; ring⟩
        have ha'_dvd_nb : a' ∣ curvePoly45 k - (-b) ^ 2 := by
          simpa [neg_sq] using ha'_dvd_b
        let b' := (-b) %ₘ a'
        let qb' := (-b) /ₘ a'
        have hb'd : b'.degree < a'.degree := Polynomial.degree_modByMonic_lt (-b) ha'
        have hdiv' : b' + a' * qb' = -b := Polynomial.modByMonic_add_div (-b) a'
        have ha'_dvd_b' : a' ∣ curvePoly45 k - b' ^ 2 := by
          have hdiff : curvePoly45 k - b' ^ 2 =
              (curvePoly45 k - b ^ 2) + a' * (qb' * (-b + b')) := by
            linear_combination -(-b + b') * hdiv'
          rw [hdiff]
          exact dvd_add ha'_dvd_b (dvd_mul_right a' _)
        have hdeg_lt : a'.natDegree < n := by
          have hb_nat : b.natDegree < n := by
            by_cases hb0 : b = 0
            · rw [hb0, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.degree_eq_natDegree hb0,
                Polynomial.degree_eq_natDegree ha.ne_zero] at hbd
              have hlt : b.natDegree < a.natDegree := by exact_mod_cast hbd
              omega
          have hsum_deg : n + a'.natDegree = max 5 (2 * b.natDegree) := by
            rw [← hdeg, ha'_deg, ← Polynomial.natDegree_mul ha.ne_zero hq_ne, ← hq]
            exact (hF_sub_sq b).2
          omega
        have hD' : j45ClassOfIdeal D (j45MumfordIdeal a' b') := by
          rcases hD with ⟨U₁, hU₁_val, hD_eq⟩
          let U₂ := mkUnit a' b ha' ha'_dvd_b
          let U₃ := mkUnit a' (-b) ha' ha'_dvd_nb
          let U₄ := mkUnit a' b' ha' ha'_dvd_b'
          have hI34 : j45MumfordIdeal a' (-b) = j45MumfordIdeal a' b' :=
            hmum_cong a' (-b) b' qb' (by linear_combination -hdiv')
          have hU34 : U₃ = U₄ := by
            apply Units.ext
            change (j45MumfordIdeal a' (-b) : FractionalIdeal S K) =
              (j45MumfordIdeal a' b' : FractionalIdeal S K)
            rw [hI34]
          have h12 : ClassGroup.mk (FractionRing (CoordRing45 k)) (U₁ * U₂) = 1 := by
            have hcoe : ((U₁ * U₂ : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
                ((j45MumfordIdeal a b * j45MumfordIdeal a' b : Ideal (CoordRing45 k)) :
                  FractionalIdeal S K) := by
              rw [Units.val_mul, hU₁_val, FractionalIdeal.coeIdeal_mul]
              rfl
            rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
            refine ⟨⟨-b, 1⟩, ?_, h_red_prod a b q hq⟩
            intro h0
            exact one_ne_zero (congrArg QuadraticAlgebra.im h0)
          have h23 : ClassGroup.mk (FractionRing (CoordRing45 k)) (U₂ * U₃) = 1 := by
            have hcoe : ((U₂ * U₃ : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
                ((j45MumfordIdeal a' b * j45MumfordIdeal a' (-b) : Ideal (CoordRing45 k)) :
                  FractionalIdeal S K) := by
              rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]
              rfl
            rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
            refine ⟨⟨a', 0⟩, ?_, h_conj a' b ha' ha'_dvd_b⟩
            intro h0
            exact ha'.ne_zero (congrArg QuadraticAlgebra.re h0)
          rw [map_mul] at h12 h23
          have hmk14 : ClassGroup.mk (FractionRing (CoordRing45 k)) U₁ =
              ClassGroup.mk (FractionRing (CoordRing45 k)) U₄ := by
            rw [← hU34]
            calc ClassGroup.mk (FractionRing (CoordRing45 k)) U₁
                = ClassGroup.mk (FractionRing (CoordRing45 k)) U₁ *
                  (ClassGroup.mk (FractionRing (CoordRing45 k)) U₂ *
                  ClassGroup.mk (FractionRing (CoordRing45 k)) U₃) := by
                  rw [h23, mul_one]
              _ = (ClassGroup.mk (FractionRing (CoordRing45 k)) U₁ *
                ClassGroup.mk (FractionRing (CoordRing45 k)) U₂) *
                ClassGroup.mk (FractionRing (CoordRing45 k)) U₃ := by
                  rw [mul_assoc]
              _ = ClassGroup.mk (FractionRing (CoordRing45 k)) U₃ := by rw [h12, one_mul]
          exact ⟨U₄, rfl, by rw [hD_eq, hmk14]⟩
        exact ih a'.natDegree hdeg_lt a' b' ha' rfl hb'd ha'_dvd_b' hD'
  have h_exists : ∀ D : J45 k, ∃ p : Polynomial k × Polynomial k,
      IsReducedMumford45 p.1 p.2 ∧ j45ClassOfIdeal D (j45MumfordIdeal p.1 p.2) := by
    intro D
    obtain ⟨C, rfl⟩ : ∃ C : ClassGroup (CoordRing45 k), Additive.ofMul C = D :=
      ⟨Additive.toMul D, rfl⟩
    refine ClassGroup.induction K (fun U => ?_) C
    rcases FractionalIdeal.exists_eq_spanSingleton_mul U.val with ⟨x, I, hx_ne, hU_eq⟩
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have hU0 : (U : FractionalIdeal S K) = 0 := by
        rw [hU_eq, FractionalIdeal.coeIdeal_eq_zero.mpr hbot, mul_zero]
      have h10 : (1 : FractionalIdeal S K) = 0 := by
        rw [← U.val_inv, hU0, zero_mul]
      exact one_ne_zero h10
    rcases h_hnf I hI_ne with ⟨c, a, b, hc_monic, ha_monic, hbd, ha_dvd, hI_eq⟩
    let Uab := mkUnit a b ha_monic ha_dvd
    have hc_ne : (⟨c, 0⟩ : CoordRing45 k) ≠ 0 := fun h0 =>
      hc_monic.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hxmap : algebraMap (CoordRing45 k) K x ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx_ne
    have hcmap : algebraMap (CoordRing45 k) K ⟨c, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc_ne
    let y : Kˣ := Units.mk0 (algebraMap (CoordRing45 k) K x *
      (algebraMap (CoordRing45 k) K ⟨c, 0⟩)⁻¹) (mul_ne_zero hxmap (inv_ne_zero hcmap))
    have hUy : U * toPrincipalIdeal (CoordRing45 k) K y = Uab := by
      apply Units.ext
      rw [Units.val_mul, coe_toPrincipalIdeal, hU_eq, hI_eq, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_span_singleton]
      change (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 k) K x)⁻¹ *
          (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 k) K ⟨c, 0⟩) *
            (j45MumfordIdeal a b : FractionalIdeal S K))) *
          FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 k) K x *
            (algebraMap (CoordRing45 k) K ⟨c, 0⟩)⁻¹) =
        (j45MumfordIdeal a b : FractionalIdeal S K)
      rw [mul_right_comm, FractionalIdeal.spanSingleton_mul_spanSingleton,
        ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
      have h1 : (algebraMap (CoordRing45 k) K x)⁻¹ *
          (algebraMap (CoordRing45 k) K x * (algebraMap (CoordRing45 k) K ⟨c, 0⟩)⁻¹) *
          algebraMap (CoordRing45 k) K ⟨c, 0⟩ = 1 := by
        rw [← mul_assoc (algebraMap (CoordRing45 k) K x)⁻¹, inv_mul_cancel₀ hxmap, one_mul,
          inv_mul_cancel₀ hcmap]
      rw [h1, FractionalIdeal.spanSingleton_one, one_mul]
    have hmk : ClassGroup.mk (FractionRing (CoordRing45 k)) U =
        ClassGroup.mk (FractionRing (CoordRing45 k)) Uab :=
        ClassGroup.mk_eq_mk.mpr ⟨y, hUy⟩
    exact h_reduce (Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 k)) U)) a.natDegree a b
        ha_monic rfl hbd ha_dvd
      ⟨Uab, rfl, congrArg Additive.ofMul hmk⟩
  have h_unique : ∀ (D : J45 k) (a₁ b₁ a₂ b₂ : Polynomial k),
      IsReducedMumford45 a₁ b₁ → IsReducedMumford45 a₂ b₂ →
      j45ClassOfIdeal D (j45MumfordIdeal a₁ b₁) →
      j45ClassOfIdeal D (j45MumfordIdeal a₂ b₂) →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro D a₁ b₁ a₂ b₂ ⟨ha₁, hdeg₁, hbd₁, hdvd₁⟩ ⟨ha₂, hdeg₂, hbd₂, hdvd₂⟩
      ⟨U₁, hU₁_val, hD₁⟩ ⟨U₂, hU₂_val, hD₂⟩
    have hmk12 : ClassGroup.mk (FractionRing (CoordRing45 k)) U₁ =
        ClassGroup.mk (FractionRing (CoordRing45 k)) U₂ :=
      Additive.ofMul.injective (hD₁.symm.trans hD₂)
    have hdvd₂' : a₂ ∣ curvePoly45 k - (-b₂) ^ 2 := by simpa [neg_sq] using hdvd₂
    let U₂' := mkUnit a₂ (-b₂) ha₂ hdvd₂'
    have h22' : ClassGroup.mk (FractionRing (CoordRing45 k)) (U₂ * U₂') = 1 := by
      have hcoe : ((U₂ * U₂' : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((j45MumfordIdeal a₂ b₂ * j45MumfordIdeal a₂ (-b₂) : Ideal (CoordRing45 k)) :
            FractionalIdeal S K) := by
        rw [Units.val_mul, hU₂_val, FractionalIdeal.coeIdeal_mul]
        rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨⟨a₂, 0⟩, fun h0 => ha₂.ne_zero (congrArg QuadraticAlgebra.re h0),
        h_conj a₂ b₂ ha₂ hdvd₂⟩
    have h12' : ClassGroup.mk (FractionRing (CoordRing45 k)) (U₁ * U₂') = 1 := by
      rw [map_mul, hmk12, ← map_mul]
      exact h22'
    have hcoe12' : ((U₁ * U₂' : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₂ (-b₂) : Ideal (CoordRing45 k)) :
          FractionalIdeal S K) := by
      rw [Units.val_mul, hU₁_val, FractionalIdeal.coeIdeal_mul]
      rfl
    rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe12').mp h12' with
        ⟨w, hw_ne, hJ_eq⟩
    let σ : CoordRing45 k →+* CoordRing45 k :=
      { toFun := fun z => ⟨z.re, -z.im⟩
        map_one' := by
          apply QuadraticAlgebra.ext
          · rfl
          · simp [QuadraticAlgebra.im_one]
        map_mul' := fun z₁ z₂ => by
          apply QuadraticAlgebra.ext
          · simp
          · simp; ring
        map_zero' := by apply QuadraticAlgebra.ext <;> simp
        map_add' := fun z₁ z₂ => by
          apply QuadraticAlgebra.ext
          · rfl
          · exact neg_add _ _ }
    have hσ_mum : ∀ a b : Polynomial k,
        Ideal.map σ (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
      intro a b
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span]
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro _ ⟨z, hz, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [SetLike.mem_coe]
        rcases hz with rfl | rfl
        · have heq : σ ⟨a, 0⟩ = (⟨a, 0⟩ : CoordRing45 k) := by
            apply QuadraticAlgebra.ext <;> simp [σ]
          rw [heq]
          exact Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 k) {⟨-(-b), 1⟩})
        · have hneg := Submodule.neg_mem _
            (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 k)
              (Set.mem_singleton ⟨-(-b), 1⟩)))
          have heq : σ ⟨-b, 1⟩ = -(⟨-(-b), 1⟩ : CoordRing45 k) := by
            apply QuadraticAlgebra.ext <;> simp [σ]
          rw [heq]
          exact hneg
      · rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
        · have heq : σ (⟨a, 0⟩ : CoordRing45 k) = ⟨a, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp [σ]
          have hmem : σ (⟨a, 0⟩ : CoordRing45 k) ∈
              Ideal.span (σ '' {(⟨a, 0⟩ : CoordRing45 k), ⟨-b, 1⟩}) :=
            Ideal.subset_span (Set.mem_image_of_mem σ
              (Set.mem_insert (⟨a, 0⟩ : CoordRing45 k) {⟨-b, 1⟩}))
          rwa [heq] at hmem
        · have hneg := Submodule.neg_mem _ (Ideal.subset_span (Set.mem_image_of_mem σ
            (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 k) (Set.mem_singleton ⟨-b, 1⟩))))
          have heq : -σ (⟨-b, 1⟩ : CoordRing45 k) = ⟨-(-b), 1⟩ := by
            apply QuadraticAlgebra.ext <;> simp [σ]
          rwa [heq] at hneg
    have hJ_conj : j45MumfordIdeal a₁ (-b₁) * j45MumfordIdeal a₂ b₂ = Ideal.span {σ w} := by
      have hm := congrArg (Ideal.map σ) hJ_eq
      rw [Ideal.map_mul, hσ_mum, hσ_mum, neg_neg, Ideal.map_span, Set.image_singleton] at hm
      exact hm
    have hnorm_ideal : Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 k)} =
        Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 k)} := by
      have hwσ : w * σ w = ⟨QuadraticAlgebra.norm w, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.norm_def, zero_mul, add_zero, mul_neg]
          ring
        · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.im_mul, mul_neg]
          ring
      calc Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 k)}
          = Ideal.span {w * σ w} := by rw [hwσ]
        _ = Ideal.span {w} * Ideal.span {σ w} :=
          (Ideal.span_singleton_mul_span_singleton w (σ w)).symm
        _ = (j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₂ (-b₂)) *
            (j45MumfordIdeal a₁ (-b₁) * j45MumfordIdeal a₂ b₂) := by rw [← hJ_eq, ← hJ_conj]
        _ = (j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₁ (-b₁)) *
            (j45MumfordIdeal a₂ b₂ * j45MumfordIdeal a₂ (-b₂)) := by
            rw [mul_mul_mul_comm, mul_comm (j45MumfordIdeal a₂ (-b₂)) (j45MumfordIdeal a₂ b₂)]
        _ = Ideal.span {⟨a₁, 0⟩} * Ideal.span {⟨a₂, 0⟩} := by
            rw [h_conj a₁ b₁ ha₁ hdvd₁, h_conj a₂ b₂ ha₂ hdvd₂]
        _ = Ideal.span {⟨a₁ * a₂, 0⟩} := by
            rw [Ideal.span_singleton_mul_span_singleton,
              show (⟨a₁, 0⟩ : CoordRing45 k) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
                apply QuadraticAlgebra.ext <;> simp]
    have hdvd_n1 : a₁ * a₂ ∣ QuadraticAlgebra.norm w := by
      have hmem : (⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 k) ∈
          Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 k)} := by
        rw [← hnorm_ideal]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨z, hz⟩
      exact ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
    have hdvd_n2 : QuadraticAlgebra.norm w ∣ a₁ * a₂ := by
      have hmem : (⟨a₁ * a₂, 0⟩ : CoordRing45 k) ∈
          Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 k)} := by
        rw [hnorm_ideal]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨z, hz⟩
      exact ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
    have ha12_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁.ne_zero ha₂.ne_zero
    have hnw_ne : QuadraticAlgebra.norm w ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd_n2
      exact ha12_ne hdvd_n2
    have hdeg_norm : (QuadraticAlgebra.norm w).natDegree = a₁.natDegree + a₂.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd_n1 hnw_ne
      have h2' := Polynomial.natDegree_le_of_dvd hdvd_n2 ha12_ne
      rw [Polynomial.natDegree_mul ha₁.ne_zero ha₂.ne_zero] at h1 h2'
      omega
    have hwim : w.im = 0 := by
      by_contra hq0
      have hnorm_w : QuadraticAlgebra.norm w = w.re ^ 2 - curvePoly45 k * w.im ^ 2 := by
        rw [QuadraticAlgebra.norm_def]; simp [sq, mul_assoc]
      have hFq_deg : (curvePoly45 k * w.im ^ 2).natDegree = 5 + 2 * w.im.natDegree := by
        rw [Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0), Polynomial.natDegree_pow, hdegF]
      have hdeg_ge : 5 ≤ (QuadraticAlgebra.norm w).natDegree := by
        rw [hnorm_w]
        by_cases hp0 : w.re = 0
        · rw [hp0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hFq_deg]; omega
        · have hp_deg : (w.re ^ 2).natDegree = 2 * w.re.natDegree := Polynomial.natDegree_pow _ 2
          rcases lt_or_gt_of_ne
            (show (w.re ^ 2).natDegree ≠ (curvePoly45 k * w.im ^ 2).natDegree by omega) with
            hlt | hgt
          · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hFq_deg]; omega
          · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt]; omega
      omega
    set p : Polynomial k := w.re
    have hw_eq : w = ⟨p, 0⟩ := QuadraticAlgebra.ext rfl hwim
    have hp_ne : p ≠ 0 := fun h0 => hw_ne (by rw [hw_eq, h0]; rfl)
    have h2p_deg : 2 * p.natDegree = a₁.natDegree + a₂.natDegree := by
      have hnw : QuadraticAlgebra.norm w = p ^ 2 := by
        rw [hw_eq, QuadraticAlgebra.norm_def]; simp [sq]
      rw [hnw, Polynomial.natDegree_pow] at hdeg_norm
      exact hdeg_norm
    have hp_dvd1 : p ∣ a₁ := by
      have hmem : (⟨a₁, 0⟩ : CoordRing45 k) * ⟨-(-b₂), 1⟩ ∈ Ideal.span {w} := by
        rw [← hJ_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [Ideal.mem_span_singleton, hw_eq] at hmem
      rcases hmem with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, mul_one, zero_mul, add_zero] at him
      exact ⟨z.im, him⟩
    have hp_dvd2 : p ∣ a₂ := by
      have hmem : (⟨-b₁, 1⟩ : CoordRing45 k) * ⟨a₂, 0⟩ ∈ Ideal.span {w} := by
        rw [← hJ_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      rw [Ideal.mem_span_singleton, hw_eq] at hmem
      rcases hmem with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, one_mul, zero_add, add_zero] at him
      exact ⟨z.im, him⟩
    have hp_deg1 : p.natDegree ≤ a₁.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd1 ha₁.ne_zero
    have hp_deg2 : p.natDegree ≤ a₂.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd2 ha₂.ne_zero
    have hmonic_eq : ∀ a : Polynomial k, a.Monic → p ∣ a → a.natDegree = p.natDegree →
        a = p * Polynomial.C p.leadingCoeff⁻¹ := by
      intro a ha hpa hdeg_eq
      rcases hpa with ⟨t, ht⟩
      have ht_ne : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; exact ha.ne_zero ht
      have ht_deg : t.natDegree = 0 := by
        have := congrArg Polynomial.natDegree ht
        rw [Polynomial.natDegree_mul hp_ne ht_ne, hdeg_eq] at this
        omega
      have htC : t = Polynomial.C (t.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ht_deg
      have hlc : p.leadingCoeff * t.coeff 0 = 1 := by
        have := congrArg Polynomial.leadingCoeff ht
        rw [ha.leadingCoeff, Polynomial.leadingCoeff_mul, htC, Polynomial.leadingCoeff_C] at this
        exact this.symm
      rw [ht, htC, eq_inv_of_mul_eq_one_right hlc]
    have ha1_eq_p : a₁ = p * Polynomial.C p.leadingCoeff⁻¹ :=
      hmonic_eq a₁ ha₁ hp_dvd1 (by omega)
    have ha2_eq_p : a₂ = p * Polynomial.C p.leadingCoeff⁻¹ :=
      hmonic_eq a₂ ha₂ hp_dvd2 (by omega)
    have ha_eq : a₁ = a₂ := ha1_eq_p.trans ha2_eq_p.symm
    have hp_dvd_sub : p ∣ b₂ - b₁ := by
      have hmem : (⟨-b₁, 1⟩ : CoordRing45 k) * ⟨-(-b₂), 1⟩ ∈ Ideal.span {w} := by
        rw [← hJ_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [Ideal.mem_span_singleton, hw_eq] at hmem
      rcases hmem with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, mul_one, one_mul, zero_mul, add_zero, neg_neg] at him
      refine ⟨z.im, ?_⟩
      linear_combination him
    have ha1_dvd_sub : a₁ ∣ b₂ - b₁ := by
      rcases hp_dvd_sub with ⟨t, ht⟩
      refine ⟨Polynomial.C p.leadingCoeff * t, ?_⟩
      have hplc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hpc : Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff =
          (1 : Polynomial k) := by
        rw [← map_mul, inv_mul_cancel₀ hplc, map_one]
      rw [ha1_eq_p, ht]
      calc p * t = p * (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) * t := by
              rw [hpc, mul_one]
        _ = p * Polynomial.C p.leadingCoeff⁻¹ * (Polynomial.C p.leadingCoeff * t) := by ring
    have hb_eq : b₁ = b₂ := by
      have hsub_deg : (b₂ - b₁).degree < a₁.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le b₂ b₁) (max_lt (ha_eq ▸ hbd₂) hbd₁)
      have hsub0 : b₂ - b₁ = 0 := by
        by_contra hne
        exact not_le_of_gt hsub_deg (Polynomial.degree_le_of_dvd ha1_dvd_sub hne)
      exact (sub_eq_zero.mp hsub0).symm
    exact ⟨ha_eq, hb_eq⟩
  refine ⟨h_ded, h_hnf, h_conj, fun D => ?_⟩
  rcases h_exists D with ⟨p, hp_red, hp_cls⟩
  refine ⟨p, ⟨hp_red, hp_cls⟩, fun q ⟨hq_red, hq_cls⟩ => ?_⟩
  have ⟨h1, h2'⟩ := h_unique D q.1 q.2 p.1 p.2 hq_red hp_red hq_cls hp_cls
  exact Prod.ext h1 h2'

end SingmastersConjecture
