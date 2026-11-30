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
public import SingmastersConjecture.FourFive.CoordBound.Defs

/-!
# Cantor–Mumford Group Embedding into `J45 ℚ` (Pillar 5)

Proves `cantor_mumford_group_embedding`: embeds `MumfordRed45` bijectively into `J45 ℚ`, showing
compatibility with `cantorZero45`, `cantorNeg45`, `cantorAdd45`, and `j45Point`.
-/

@[expose] public section

namespace SingmastersConjecture


private noncomputable def mumfordIdeal45 (a b : Polynomial ℚ) : Ideal (CoordRing45 ℚ) :=
  Ideal.span {⟨a, 0⟩, ⟨-b, 1⟩}

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Bijective embedding of reduced Mumford divisors `MumfordRed45` into `J45 ℚ`. -/
theorem cantor_mumford_group_embedding :
    ∃ Φ : MumfordRed45 → J45 ℚ,
      Function.Injective Φ ∧
      (∀ (h0 : IsMumfordRed45 cantorZero45.1 cantorZero45.2),
        Φ ⟨cantorZero45, h0⟩ = 0) ∧
      (∀ (u y : ℚ) (hy : y ^ 2 = (curvePoly45 ℚ).eval u)
        (hsmooth : 2 * y ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u ≠ 0)
        (hpt : IsMumfordRed45 (Polynomial.X - Polynomial.C u) (Polynomial.C y)),
        Φ ⟨(Polynomial.X - Polynomial.C u, Polynomial.C y), hpt⟩ =
          j45Point u y hy hsmooth) ∧
      IsMumfordRed45 cantorZero45.1 cantorZero45.2 ∧
      (∀ D, IsMumfordRed45 D.1 D.2 →
        IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2) ∧
      (∀ D₁ D₂, IsMumfordRed45 D₁.1 D₁.2 → IsMumfordRed45 D₂.1 D₂.2 →
        IsMumfordRed45 (cantorAdd45 D₁ D₂).1 (cantorAdd45 D₁ D₂).2) ∧
      (∀ D (hD : IsMumfordRed45 D.1 D.2)
        (hneg : IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2),
        Φ ⟨cantorNeg45 D, hneg⟩ = -Φ ⟨D, hD⟩) ∧
      (∀ D₁ D₂ (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2)
        (hadd : IsMumfordRed45 (cantorAdd45 D₁ D₂).1 (cantorAdd45 D₁ D₂).2),
        Φ ⟨cantorAdd45 D₁ D₂, hadd⟩ = Φ ⟨D₁, h₁⟩ + Φ ⟨D₂, h₂⟩) :=
by
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let K := FractionRing (CoordRing45 ℚ)
  have hirred_f : Irreducible (polyF45 ℚ) := by
    have hlowZ : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heqZ : polyF45 ℤ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    have hdegZ : (polyF45 ℤ).natDegree = 5 := by
      rw [heqZ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlowZ), Polynomial.natDegree_X_pow]
    have hfZ_monic : (polyF45 ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegZ, heqZ, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_self, Polynomial.coeff_eq_zero_of_natDegree_lt hlowZ, add_zero]
    have hmapQ : Polynomial.map (Int.castRingHom ℚ) (polyF45 ℤ) = polyF45 ℚ := by
      simp [polyF45]
    rw [← hmapQ,
        ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive]
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (polyF45 ℤ)
      hfZ_monic
    let f2 : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
    have htwo2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl,
        show (2 : ZMod 2) = 0 from rfl, map_zero]
    have hmap2 : Polynomial.map (Int.castRingHom (ZMod 2)) (polyF45 ℤ) = f2 := by
      simp only [polyF45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      calc Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5
          = f2 + 2 * (-3 * Polynomial.X ^ 3 + 2 * Polynomial.X + 2) := by simp only [f2]; ring
        _ = f2 := by rw [htwo2, zero_mul, add_zero]
    rw [hmap2]
    have hlow2 : (Polynomial.X ^ 3 + (1 : Polynomial (ZMod 2))).natDegree < 5 := by
      compute_degree!
    have hf2_deg : f2.natDegree = 5 := by
      have heq2 : f2 = Polynomial.X ^ 5 + (Polynomial.X ^ 3 + 1) := by simp only [f2]; ring
      rw [heq2, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hlow2), Polynomial.natDegree_X_pow]
    have hf2_ne : f2 ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hf2_deg; omega
    have hf2_not_unit : ¬ IsUnit f2 := by
      intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨c, _, hc⟩
      rw [← hc, Polynomial.natDegree_C] at hf2_deg
      omega
    have hzmod2_eq_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hf2_0 : f2.eval 0 = 1 := by simp [f2]
    have hf2_1 : f2.eval 1 = 1 := by
      simp only [f2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      decide
    have hno_deg12 : ∀ r : Polynomial (ZMod 2), r ∣ f2 → 1 ≤ r.natDegree → r.natDegree ≤ 2 →
        False := by
      intro r hr_dvd hge1 hle2
      rcases hr_dvd with ⟨q, hq⟩
      have hr_ne : r ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hf2_ne hq
      have hr0 : r.eval 0 = 1 := by
        apply hzmod2_eq_one
        intro h0
        have := congrArg (Polynomial.eval 0) hq
        rw [hf2_0, Polynomial.eval_mul, h0, zero_mul] at this
        exact one_ne_zero this
      have hr1 : r.eval 1 = 1 := by
        apply hzmod2_eq_one
        intro h1
        have := congrArg (Polynomial.eval 1) hq
        rw [hf2_1, Polynomial.eval_mul, h1, zero_mul] at this
        exact one_ne_zero this
      have hrlc : r.leadingCoeff = 1 := hzmod2_eq_one _ (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
      have hc0 : r.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hr0]
      by_cases hdeg1 : r.natDegree = 1
      · have hr_eq : r = Polynomial.X + 1 := by
          have hc1 : r.coeff 1 = 1 := by rw [← hdeg1, ← Polynomial.leadingCoeff, hrlc]
          rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg1, Finset.sum_range_succ,
            Finset.sum_range_one, hc0, hc1]
          simp [add_comm]
        rw [hr_eq] at hr1
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hr1
        revert hr1; decide
      · have hdeg2 : r.natDegree = 2 := by omega
        have hr_form : r = Polynomial.X ^ 2 + Polynomial.C (r.coeff 1) * Polynomial.X + 1 := by
          have hc2 : r.coeff 2 = 1 := by rw [← hrlc, Polynomial.leadingCoeff, hdeg2]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow r, hdeg2]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc2]
          simp only [pow_zero, mul_one, pow_one, map_one, one_mul]
          ring
        have hc1 : r.coeff 1 = 1 := by
          have h := congrArg (Polynomial.eval 1) hr_form
          simp only [hr1, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, one_pow, mul_one] at h
          have hz : ∀ c : ZMod 2, (1 : ZMod 2) = 1 + c + 1 → c = 1 := by decide
          exact hz _ h
        have hr_eq : r = Polynomial.X ^ 2 + Polynomial.X + 1 := by
          rw [hr_form, hc1, map_one, one_mul]
        have hid : f2 = r * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) +
            Polynomial.X ^ 2 := by
          rw [hr_eq]
          calc f2 = (Polynomial.X ^ 2 + Polynomial.X + 1) *
                  (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X ^ 2 -
                  2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 +
                    Polynomial.X) := by
                simp only [f2]; ring
            _ = _ := by rw [htwo2, zero_mul, sub_zero]
        let s : Polynomial (ZMod 2) := q - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)
        have hs : Polynomial.X ^ 2 = r * s := by
          simp only [s]; linear_combination -(hq.symm.trans hid)
        have hx2_ne : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 0 :=
            pow_ne_zero 2 Polynomial.X_ne_zero
        have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact hx2_ne hs
        have hs_deg : s.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hs
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_mul hr_ne hs_ne, hdeg2] at this
          omega
        have hs_eq : s = 1 := by
          have hsc : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs_deg
          have hsc_ne : s.coeff 0 ≠ 0 := by
            intro h0; rw [hsc, h0, map_zero] at hs_ne; exact hs_ne rfl
          rw [hsc, hzmod2_eq_one _ hsc_ne, map_one]
        rw [hs_eq, mul_one, hr_eq] at hs
        have h0 := congrArg (Polynomial.eval 0) hs
        simp at h0
    refine ⟨hf2_not_unit, ?_⟩
    intro p q hpq
    have hp_ne : p ≠ 0 := by intro h0; rw [h0, zero_mul] at hpq; exact hf2_ne hpq
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpq; exact hf2_ne hpq
    have hdeg_sum : p.natDegree + q.natDegree = 5 := by
      have := congrArg Polynomial.natDegree hpq
      rw [hf2_deg, Polynomial.natDegree_mul hp_ne hq_ne] at this
      exact this.symm
    by_cases hp0 : p.natDegree = 0
    · left
      have hpc := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hpc_ne : p.coeff 0 ≠ 0 := by
        intro h0; rw [hpc, h0, map_zero] at hp_ne; exact hp_ne rfl
      rw [hpc]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hpc_ne)
    · by_cases hq0 : q.natDegree = 0
      · right
        have hqc := Polynomial.eq_C_of_natDegree_eq_zero hq0
        have hqc_ne : q.coeff 0 ≠ 0 := by
          intro h0; rw [hqc, h0, map_zero] at hq_ne; exact hq_ne rfl
        rw [hqc]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hqc_ne)
      · exfalso
        by_cases hp2 : p.natDegree ≤ 2
        · exact hno_deg12 p ⟨q, hpq⟩ (by omega) hp2
        · exact hno_deg12 q ⟨p, by rw [mul_comm]; exact hpq⟩ (by omega) (by omega)
  have h5_unit : IsUnit (5 : Polynomial ℚ) := by
    rw [show (5 : Polynomial ℚ) = Polynomial.C (5 : ℚ) from rfl]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have hFirred : Irreducible (curvePoly45 ℚ) := by
    change Irreducible ((5 : Polynomial ℚ) * polyF45 ℚ)
    exact (associated_unit_mul_left (polyF45 ℚ) 5 h5_unit).symm.irreducible hirred_f
  have hFsf : Squarefree (curvePoly45 ℚ) := hFirred.squarefree
  have hdegF : (curvePoly45 ℚ).natDegree = 5 := by
    have hX5 : ((5 : Polynomial ℚ) * Polynomial.X ^ 5).natDegree = 5 := by
      rw [show (5 : Polynomial ℚ) = Polynomial.C (5 : ℚ) from rfl,
        Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
    have hlow : (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25).natDegree < 5 :=
        by
      compute_degree!
    have heq : curvePoly45 ℚ =
        (5 : Polynomial ℚ) * Polynomial.X ^ 5 +
        (-(25 : Polynomial ℚ) * Polynomial.X ^ 3 + 20 * Polynomial.X + 25) := by
      simp only [curvePoly45, polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hFne : curvePoly45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegF; omega
  have hF_sub_sq : ∀ b : Polynomial ℚ,
      curvePoly45 ℚ - b ^ 2 ≠ 0 ∧
      (curvePoly45 ℚ - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
    intro b
    have hdeg : (curvePoly45 ℚ - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
      by_cases hb0 : b = 0
      · simp [hb0, hdegF]
      · have hbd : (b ^ 2).natDegree = 2 * b.natDegree := Polynomial.natDegree_pow b 2
        rcases lt_or_gt_of_ne (show (b ^ 2).natDegree ≠ (curvePoly45 ℚ).natDegree by omega) with
          hlt | hgt
        · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegF]; omega
        · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hgt, hbd]; omega
    refine ⟨?_, hdeg⟩
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hbezout : ∀ a b q : Polynomial ℚ, curvePoly45 ℚ - b ^ 2 = a * q →
      ∃ u v w : Polynomial ℚ, u * a + v * q + w * (2 * b) = 1 := by
    intro a b q hq
    let J : Ideal (Polynomial ℚ) := Ideal.span {a, q, 2 * b}
    let g : Polynomial ℚ := Submodule.IsPrincipal.generator J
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
      refine ⟨Polynomial.C (2 : ℚ)⁻¹ * t, ?_⟩
      have h2inv : Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) = 1 := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) from rfl, ← map_mul]; norm_num
      calc b = Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) * b := by rw [h2inv, one_mul]
        _ = Polynomial.C (2 : ℚ)⁻¹ * (2 * b) := by rw [mul_assoc]
        _ = Polynomial.C (2 : ℚ)⁻¹ * (g * t) := by rw [ht]
        _ = g * (Polynomial.C (2 : ℚ)⁻¹ * t) := by ring
    have hggF : g * g ∣ curvePoly45 ℚ := by
      have h1 : g * g ∣ a * q := mul_dvd_mul hga hgq
      have h2' : g * g ∣ b * b := mul_dvd_mul hgb hgb
      have hsum : a * q + b * b = curvePoly45 ℚ := by rw [← hq]; ring
      rw [← hsum]
      exact dvd_add h1 h2'
    have hg_unit : IsUnit g := hFsf g hggF
    have hJ_top : J = ⊤ := by
      rw [← hJ_eq]
      exact Ideal.span_singleton_eq_top.mpr hg_unit
    have h1_mem : (1 : Polynomial ℚ) ∈
        Submodule.span (Polynomial ℚ) (insert a ({q, 2 * b} : Set (Polynomial ℚ))) := by
      change (1 : Polynomial ℚ) ∈ J
      rw [hJ_top]; trivial
    rw [Submodule.mem_span_insert] at h1_mem
    rcases h1_mem with ⟨u, z, hz, h1eq⟩
    change z ∈ Ideal.span {q, 2 * b} at hz
    rw [Ideal.mem_span_pair] at hz
    rcases hz with ⟨v, w, hvw⟩
    refine ⟨u, v, w, ?_⟩
    rw [smul_eq_mul] at h1eq
    linear_combination -h1eq + hvw
  have hmum_cong : ∀ a b₁ b₂ t : Polynomial ℚ, b₁ - b₂ = a * t →
      mumfordIdeal45 a b₁ = mumfordIdeal45 a b₂ := by
    intro a b₁ b₂ t ht
    apply le_antisymm <;> rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_le] <;>
      rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hsub := Ideal.sub_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
          (Set.mem_singleton ⟨-b₂, 1⟩)))
        (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 ℚ) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-b₂, 1⟩})))
      convert hsub using 1
      apply QuadraticAlgebra.ext <;> simp
      linear_combination -ht
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hadd := Ideal.add_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
          (Set.mem_singleton ⟨-b₁, 1⟩)))
        (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 ℚ) _
          (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-b₁, 1⟩})))
      convert hadd using 1
      apply QuadraticAlgebra.ext <;> simp
      linear_combination ht
  have h_polyMonic : ∀ p : Polynomial ℚ, p ≠ 0 →
      (polyMonic45 p).Monic ∧
      (polyMonic45 p).natDegree = p.natDegree ∧
      p = Polynomial.C p.leadingCoeff * polyMonic45 p := by
    intro p hp
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    refine ⟨?_, ?_, ?_⟩
    · unfold polyMonic45
      rw [mul_comm]
      exact Polynomial.monic_mul_leadingCoeff_inv hp
    · unfold polyMonic45
      exact Polynomial.natDegree_C_mul (inv_ne_zero hlc)
    · unfold polyMonic45
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
  have h_conj : ∀ a b : Polynomial ℚ, a ∣ curvePoly45 ℚ - b ^ 2 →
      mumfordIdeal45 a b * mumfordIdeal45 a (-b) = Ideal.span {⟨a, 0⟩} := by
    intro a b hdvd
    rcases hdvd with ⟨q, hq⟩
    apply le_antisymm
    · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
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
      have he1 : (⟨a, 0⟩ : CoordRing45 ℚ) * ⟨a, 0⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he2 : (⟨-b, 1⟩ : CoordRing45 ℚ) * ⟨-(-b), 1⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3a : (⟨a, 0⟩ : CoordRing45 ℚ) * ⟨-(-b), 1⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3b : (⟨-b, 1⟩ : CoordRing45 ℚ) * ⟨a, 0⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a (-b) :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he3 := Ideal.sub_mem _ he3a he3b
      have hcomb := Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ) he1)
          (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 ℚ) he2))
        (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 ℚ) he3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_neg, neg_mul]
        linear_combination -a * huvw - v * hq
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_neg]
        ring
  let mkUnit : ∀ (a b : Polynomial ℚ), a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      (FractionalIdeal S K)ˣ := fun a b ha hdvd =>
    Units.mkOfMulEqOne
      (mumfordIdeal45 a b : FractionalIdeal S K)
      (FractionalIdeal.spanSingleton S
          (algebraMap (CoordRing45 ℚ) K ⟨a, 0⟩)⁻¹ *
        (mumfordIdeal45 a (-b) : FractionalIdeal S K))
      (by
        have hane : (⟨a, 0⟩ : CoordRing45 ℚ) ≠ 0 := fun h0 =>
          ha.ne_zero (congrArg QuadraticAlgebra.re h0)
        have hamap : algebraMap (CoordRing45 ℚ) K ⟨a, 0⟩ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, h_conj a b hdvd,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one])
  let σ : CoordRing45 ℚ →+* CoordRing45 ℚ :=
    { toFun := fun z => ⟨z.re, -z.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · rfl
        · simp [QuadraticAlgebra.im_one]
      map_mul' := fun z₁ z₂ => by apply QuadraticAlgebra.ext <;> (simp; try ring)
      map_zero' := by apply QuadraticAlgebra.ext <;> simp
      map_add' := fun z₁ z₂ => by apply QuadraticAlgebra.ext <;> (simp; try ring) }
  have hσ_mum : ∀ a b : Polynomial ℚ,
      Ideal.map σ (mumfordIdeal45 a b) = mumfordIdeal45 a (-b) := by
    intro a b
    have hσa : σ ⟨a, 0⟩ = ⟨a, 0⟩ := by apply QuadraticAlgebra.ext <;> simp [σ]
    rw [mumfordIdeal45, mumfordIdeal45, Ideal.map_span]
    apply le_antisymm <;> rw [Ideal.span_le]
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [SetLike.mem_coe]
      rcases hz with rfl | rfl
      · rw [hσa]; exact Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-(-b), 1⟩})
      · have hneg := Submodule.neg_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
            (Set.mem_singleton ⟨-(-b), 1⟩)))
        convert hneg using 1
        apply QuadraticAlgebra.ext <;> simp [σ]
    · rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
      · have hmem : σ ⟨a, 0⟩ ∈ Ideal.span (σ '' {(⟨a, 0⟩ : CoordRing45 ℚ), ⟨-b, 1⟩}) :=
          Ideal.subset_span (Set.mem_image_of_mem σ (Set.mem_insert _ _))
        rwa [hσa] at hmem
      · have hneg := Submodule.neg_mem _ (Ideal.subset_span (Set.mem_image_of_mem σ
          (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-b, 1⟩))))
        convert hneg using 1
        apply QuadraticAlgebra.ext <;> simp [σ]
  let Φ : MumfordRed45 → J45 ℚ :=
    fun D => Additive.ofMul (ClassGroup.mk _ (mkUnit D.1.1 D.1.2 D.2.1 D.2.2.2.2))
  have hΦ_inj : Function.Injective Φ := by
    intro D₁ D₂ hEq
    rcases D₁ with ⟨⟨a₁, b₁⟩, ⟨ha₁, hdeg₁, hbd₁, hdvd₁⟩⟩
    rcases D₂ with ⟨⟨a₂, b₂⟩, ⟨ha₂, hdeg₂, hbd₂, hdvd₂⟩⟩
    dsimp only at ha₁ hdeg₁ hbd₁ hdvd₁ ha₂ hdeg₂ hbd₂ hdvd₂
    have hmk12 : ClassGroup.mk _ (mkUnit a₁ b₁ ha₁ hdvd₁) =
        ClassGroup.mk _ (mkUnit a₂ b₂ ha₂ hdvd₂) :=
      Additive.ofMul.injective hEq
    have hdvd₂' : a₂ ∣ curvePoly45 ℚ - (-b₂) ^ 2 := by simpa [neg_sq] using hdvd₂
    let U₁ := mkUnit a₁ b₁ ha₁ hdvd₁
    let U₂ := mkUnit a₂ b₂ ha₂ hdvd₂
    let U₂' := mkUnit a₂ (-b₂) ha₂ hdvd₂'
    have h22' : ClassGroup.mk _ (U₂ * U₂') = 1 := by
      have hcoe : ((U₂ * U₂' : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((mumfordIdeal45 a₂ b₂ * mumfordIdeal45 a₂ (-b₂) : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S K) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      exact ⟨⟨a₂, 0⟩, fun h0 => ha₂.ne_zero (congrArg QuadraticAlgebra.re h0), h_conj a₂ b₂ hdvd₂⟩
    have h12' : ClassGroup.mk _ (U₁ * U₂') = 1 := by
      rw [map_mul, hmk12, ← map_mul]; exact h22'
    have hcoe12' : ((U₁ * U₂' : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ (-b₂) : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S K) := by
      rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe12').mp h12' with ⟨w, hw_ne, hJ_eq⟩
    have hJ_conj : mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ b₂ = Ideal.span {σ w} := by
      have hm := congrArg (Ideal.map σ) hJ_eq
      rw [Ideal.map_mul, hσ_mum, hσ_mum, neg_neg, Ideal.map_span, Set.image_singleton] at hm
      exact hm
    have hnorm_ideal : Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ)} =
        Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := by
      have hwσ : w * σ w = ⟨QuadraticAlgebra.norm w, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.norm_def, zero_mul, add_zero, mul_neg]
          ring
        · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.im_mul, mul_neg]
          ring
      calc Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ)}
          = Ideal.span {w * σ w} := by rw [hwσ]
        _ = Ideal.span {w} * Ideal.span {σ w} :=
          (Ideal.span_singleton_mul_span_singleton w (σ w)).symm
        _ = (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ (-b₂)) *
            (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ b₂) := by rw [← hJ_eq, ← hJ_conj]
        _ = (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₁ (-b₁)) *
            (mumfordIdeal45 a₂ b₂ * mumfordIdeal45 a₂ (-b₂)) := by
            rw [mul_mul_mul_comm, mul_comm (mumfordIdeal45 a₂ (-b₂)) (mumfordIdeal45 a₂ b₂)]
        _ = Ideal.span {⟨a₁, 0⟩} * Ideal.span {⟨a₂, 0⟩} := by
            rw [h_conj a₁ b₁ hdvd₁, h_conj a₂ b₂ hdvd₂]
        _ = Ideal.span {⟨a₁ * a₂, 0⟩} := by
            rw [Ideal.span_singleton_mul_span_singleton,
              show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
                apply QuadraticAlgebra.ext <;> simp]
    have hdvd_n1 : a₁ * a₂ ∣ QuadraticAlgebra.norm w := by
      have hmem : (⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ) ∈
          Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := by
        rw [← hnorm_ideal]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨z, hz⟩
      exact ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
    have hdvd_n2 : QuadraticAlgebra.norm w ∣ a₁ * a₂ := by
      have hmem : (⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ) ∈
          Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ)} := by
        rw [hnorm_ideal]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨z, hz⟩
      exact ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
    have ha12_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁.ne_zero ha₂.ne_zero
    have hnw_ne : QuadraticAlgebra.norm w ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hdvd_n2; exact ha12_ne hdvd_n2
    have hdeg_norm : (QuadraticAlgebra.norm w).natDegree = a₁.natDegree + a₂.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd_n1 hnw_ne
      have h2' := Polynomial.natDegree_le_of_dvd hdvd_n2 ha12_ne
      rw [Polynomial.natDegree_mul ha₁.ne_zero ha₂.ne_zero] at h1 h2'
      omega
    have hwim : w.im = 0 := by
      by_contra hq0
      have hnorm_w : QuadraticAlgebra.norm w = w.re ^ 2 - curvePoly45 ℚ * w.im ^ 2 := by
        rw [QuadraticAlgebra.norm_def]; simp [sq, mul_assoc]
      have hFq_deg : (curvePoly45 ℚ * w.im ^ 2).natDegree = 5 + 2 * w.im.natDegree := by
        rw [Polynomial.natDegree_mul hFne (pow_ne_zero 2 hq0), Polynomial.natDegree_pow, hdegF]
      have hdeg_ge : 5 ≤ (QuadraticAlgebra.norm w).natDegree := by
        rw [hnorm_w]
        by_cases hp0 : w.re = 0
        · rw [hp0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hFq_deg]; omega
        · have hp_deg : (w.re ^ 2).natDegree = 2 * w.re.natDegree := Polynomial.natDegree_pow _ 2
          rcases lt_or_gt_of_ne
            (show (w.re ^ 2).natDegree ≠ (curvePoly45 ℚ * w.im ^ 2).natDegree by omega) with
            hlt | hgt
          · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hFq_deg]; omega
          · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt]; omega
      omega
    set p : Polynomial ℚ := w.re
    have hw_eq : w = ⟨p, 0⟩ := QuadraticAlgebra.ext rfl hwim
    have hp_ne : p ≠ 0 := fun h0 => hw_ne (by rw [hw_eq, h0]; rfl)
    have h2p_deg : 2 * p.natDegree = a₁.natDegree + a₂.natDegree := by
      have hnw : QuadraticAlgebra.norm w = p ^ 2 := by
        rw [hw_eq, QuadraticAlgebra.norm_def]; simp [sq]
      rw [hnw, Polynomial.natDegree_pow] at hdeg_norm
      exact hdeg_norm
    have hp_dvd1 : p ∣ a₁ := by
      have hmem : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨-(-b₂), 1⟩ ∈ Ideal.span {w} := by
        rw [← hJ_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [Ideal.mem_span_singleton, hw_eq] at hmem
      rcases hmem with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, mul_one, zero_mul, add_zero] at him
      exact ⟨z.im, him⟩
    have hp_dvd2 : p ∣ a₂ := by
      have hmem : (⟨-b₁, 1⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ ∈ Ideal.span {w} := by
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
    have hmonic_eq : ∀ a : Polynomial ℚ, a.Monic → p ∣ a → a.natDegree = p.natDegree →
        a = p * Polynomial.C p.leadingCoeff⁻¹ := by
      intro a ha hpa hdeg_eq
      rcases hpa with ⟨t, ht⟩
      have ht_ne : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; exact ha.ne_zero ht
      have ht_deg : t.natDegree = 0 := by
        have := congrArg Polynomial.natDegree ht
        rw [Polynomial.natDegree_mul hp_ne ht_ne, hdeg_eq] at this; omega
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
      have hmem : (⟨-b₁, 1⟩ : CoordRing45 ℚ) * ⟨-(-b₂), 1⟩ ∈ Ideal.span {w} := by
        rw [← hJ_eq]
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [Ideal.mem_span_singleton, hw_eq] at hmem
      rcases hmem with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, mul_one, one_mul, zero_mul, add_zero, neg_neg] at him
      exact ⟨z.im, by linear_combination him⟩
    have ha1_dvd_sub : a₁ ∣ b₂ - b₁ := by
      rcases hp_dvd_sub with ⟨t, ht⟩
      refine ⟨Polynomial.C p.leadingCoeff * t, ?_⟩
      have hplc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hpc : Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff =
          (1 : Polynomial ℚ) := by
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
    exact Subtype.ext (Prod.ext ha_eq hb_eq)
  have h0_mem : IsMumfordRed45 cantorZero45.1 cantorZero45.2 := by
    refine ⟨Polynomial.monic_one, by simp [cantorZero45], ?_, one_dvd _⟩
    simp [cantorZero45]
  have hΦ_zero : ∀ (h0 : IsMumfordRed45 cantorZero45.1 cantorZero45.2),
      Φ ⟨cantorZero45, h0⟩ = 0 := by
    intro h0
    have hmk1 : ClassGroup.mk _ (mkUnit cantorZero45.1 cantorZero45.2 h0.1 h0.2.2.2) = 1 := by
      have hcoe : ((mkUnit cantorZero45.1 cantorZero45.2 h0.1 h0.2.2.2 :
          (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((mumfordIdeal45 1 0 : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨1, one_ne_zero, ?_⟩
      apply le_antisymm
      · rw [Ideal.span_singleton_one]; exact le_top
      · rw [Ideal.span_singleton_le_iff_mem]
        have h1 : (⟨1, 0⟩ : CoordRing45 ℚ) = 1 := rfl
        rw [← h1]
        exact Ideal.subset_span (Set.mem_insert _ _)
    exact congrArg Additive.ofMul hmk1
  have hΦ_pt : ∀ (u y : ℚ) (hy : y ^ 2 = (curvePoly45 ℚ).eval u)
      (hsmooth : 2 * y ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u ≠ 0)
      (hpt : IsMumfordRed45 (Polynomial.X - Polynomial.C u) (Polynomial.C y)),
      Φ ⟨(Polynomial.X - Polynomial.C u, Polynomial.C y), hpt⟩ = j45Point u y hy hsmooth := by
    intro u y hy hsmooth hpt
    have hU : mkUnit (Polynomial.X - Polynomial.C u) (Polynomial.C y) hpt.1 hpt.2.2.2 =
        j45PointUnit u y hy hsmooth := by
      apply Units.ext
      have h1 : ((mkUnit (Polynomial.X - Polynomial.C u) (Polynomial.C y) hpt.1 hpt.2.2.2 :
          (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          (mumfordIdeal45 (Polynomial.X -
            Polynomial.C u) (Polynomial.C y) : FractionalIdeal S K) := rfl
      have h2 : ((j45PointUnit u y hy hsmooth :
          (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          (j45PointIdeal u y : FractionalIdeal S K) := rfl
      rw [h1, h2]
      rfl
    exact congrArg (fun U => Additive.ofMul (ClassGroup.mk _ U)) hU
  have hneg_mem : ∀ D, IsMumfordRed45 D.1 D.2 →
      IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2 := by
    rintro ⟨a, b⟩ ⟨ha, hdeg, hbd, hdvd⟩
    refine ⟨ha, hdeg, ?_, ?_⟩
    · simpa [cantorNeg45, Polynomial.degree_neg] using hbd
    · simpa [cantorNeg45, neg_sq] using hdvd
  have hΦ_neg : ∀ D (hD : IsMumfordRed45 D.1 D.2)
      (hneg : IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2),
      Φ ⟨cantorNeg45 D, hneg⟩ = -Φ ⟨D, hD⟩ := by
    rintro ⟨a, b⟩ hD hneg
    rw [eq_neg_iff_add_eq_zero]
    change Additive.ofMul (ClassGroup.mk _ (mkUnit a (-b) hneg.1 hneg.2.2.2) *
      ClassGroup.mk _ (mkUnit a b hD.1 hD.2.2.2)) = 0
    rw [← map_mul]
    have hmk1 : ClassGroup.mk _ (mkUnit a (-b) hneg.1 hneg.2.2.2 * mkUnit a b hD.1 hD.2.2.2) = 1 :=
        by
      have hcoe : ((mkUnit a (-b) hneg.1 hneg.2.2.2 * mkUnit a b hD.1 hD.2.2.2 :
          (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((mumfordIdeal45 a (-b) * mumfordIdeal45 a b : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S K) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨⟨a, 0⟩, fun h0 => hD.1.ne_zero (congrArg QuadraticAlgebra.re h0), ?_⟩
      rw [mul_comm]
      exact h_conj a b hD.2.2.2
    exact congrArg Additive.ofMul hmk1
  have h_red_prod : ∀ (a b q : Polynomial ℚ), curvePoly45 ℚ - b ^ 2 = a * q →
      mumfordIdeal45 a b * mumfordIdeal45 (polyMonic45 q) b = Ideal.span {⟨-b, 1⟩} := by
    intro a b q hq
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact (hF_sub_sq b).1 hq
    let cq := q.leadingCoeff
    have hcq : cq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let a' := polyMonic45 q
    have hcinv : Polynomial.C cq⁻¹ * Polynomial.C cq = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hcq, map_one]
    have hqa' : q = Polynomial.C cq * a' := (h_polyMonic q hq_ne).2.2
    apply le_antisymm
    · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · refine ⟨⟨Polynomial.C cq⁻¹ * b, Polynomial.C cq⁻¹⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one, neg_mul]
          calc a * a' = (Polynomial.C cq⁻¹ * Polynomial.C cq) * (a * a') := by rw [hcinv, one_mul]
            _ = Polynomial.C cq⁻¹ * (a * (Polynomial.C cq * a')) := by ring
            _ = Polynomial.C cq⁻¹ * (a * q) := by rw [← hqa']
            _ = Polynomial.C cq⁻¹ * (curvePoly45 ℚ - b ^ 2) := by rw [← hq]
            _ = -(b * (Polynomial.C cq⁻¹ * b)) + curvePoly45 ℚ * Polynomial.C cq⁻¹ := by ring
        · simp only [QuadraticAlgebra.im_mul, mul_zero, add_zero, one_mul, neg_mul]; ring
      · exact dvd_mul_left _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
    · rw [Ideal.span_singleton_le_iff_mem]
      rcases hbezout a b q hq with ⟨u, v, w, huvw⟩
      have hg1 : (⟨a, 0⟩ : CoordRing45 ℚ) * ⟨-b, 1⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a' b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hg2 : (⟨Polynomial.C cq, 0⟩ : CoordRing45 ℚ) * (⟨-b, 1⟩ * ⟨a', 0⟩) ∈
          mumfordIdeal45 a b * mumfordIdeal45 a' b :=
        Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.subset_span (Set.mem_insert _ _)))
      have hg3a : (⟨Polynomial.C cq, 0⟩ : CoordRing45 ℚ) * (⟨a, 0⟩ * ⟨a', 0⟩) ∈
          mumfordIdeal45 a b * mumfordIdeal45 a' b :=
        Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
            (Ideal.subset_span (Set.mem_insert _ _)))
      have hg3b : (⟨-b, 1⟩ : CoordRing45 ℚ) * ⟨-b, 1⟩ ∈
          mumfordIdeal45 a b * mumfordIdeal45 a' b :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hg3 := Ideal.sub_mem _ hg3a hg3b
      have hcomb := Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ) hg1)
          (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 ℚ) hg2))
        (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 ℚ) hg3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_mul, mul_neg]
        linear_combination b * huvw + w * hq + (w * a - b * v) * hqa'
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg]
        linear_combination -huvw + v * hqa'
  have hcomp_step : ∀ (a₁ b₁ a₂ b₂ d s₁ s₂ s₃ q₃ a₃ raw : Polynomial ℚ),
      IsMumfordRed45 a₁ b₁ → IsMumfordRed45 a₂ b₂ →
      d ∣ a₁ → d ∣ a₂ → d ∣ b₁ + b₂ →
      s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d →
      d * d * q₃ = a₁ * a₂ →
      a₃ = polyMonic45 q₃ →
      d * raw = s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ) →
      a₃.Monic ∧ a₃.natDegree ≤ 4 ∧
      (raw %ₘ a₃).degree < a₃.degree ∧
      a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 ∧
      (∀ (ha₃ : a₃.Monic) (hdvd₃ : a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2)
         (h₁ : IsMumfordRed45 a₁ b₁) (h₂ : IsMumfordRed45 a₂ b₂),
        ClassGroup.mk _ (mkUnit a₃ (raw %ₘ a₃) ha₃ hdvd₃) =
          ClassGroup.mk _ (mkUnit a₁ b₁ h₁.1 h₁.2.2.2) *
          ClassGroup.mk _ (mkUnit a₂ b₂ h₂.1 h₂.2.2.2)) := by
    intro a₁ b₁ a₂ b₂ d s₁ s₂ s₃ q₃ a₃ raw ⟨ha₁, hdeg₁, _, hdvd₁⟩ ⟨ha₂, hdeg₂, _, hdvd₂⟩
      hd_dvd_a1 hd_dvd_a2 hd_dvd_b12 hbez hq₃_mul ha₃_def hraw
    have hd_ne : d ≠ 0 := fun h0 => ha₁.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_dvd_a1))
    have hdd_ne : d * d ≠ 0 := mul_ne_zero hd_ne hd_ne
    rcases hd_dvd_a1 with ⟨a₁', ha₁'⟩
    rcases hd_dvd_a2 with ⟨a₂', ha₂'⟩
    rcases hd_dvd_b12 with ⟨t_sum, ht_sum⟩
    have hq₃_eq : q₃ = a₁' * a₂' := by
      apply mul_left_cancel₀ hdd_ne
      rw [hq₃_mul, ha₁', ha₂']; ring
    have hq₃_ne : q₃ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq₃_mul; exact mul_ne_zero ha₁.ne_zero ha₂.ne_zero hq₃_mul.symm
    have ha₃_monic : a₃.Monic := ha₃_def ▸ (h_polyMonic q₃ hq₃_ne).1
    have ha₃_deg_eq : a₃.natDegree = q₃.natDegree := ha₃_def ▸ (h_polyMonic q₃ hq₃_ne).2.1
    let c₃ : ℚ := q₃.leadingCoeff
    have hc₃_ne : c₃ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₃_ne
    have hq₃_a₃ : q₃ = Polynomial.C c₃ * a₃ := ha₃_def ▸ (h_polyMonic q₃ hq₃_ne).2.2
    have ha₃_deg_le4 : a₃.natDegree ≤ 4 := by
      have hsum := congrArg Polynomial.natDegree hq₃_mul
      rw [Polynomial.natDegree_mul hdd_ne hq₃_ne,
          Polynomial.natDegree_mul ha₁.ne_zero ha₂.ne_zero] at hsum
      omega
    have ha2p_dvd : a₂' ∣ raw - b₂ := by
      have hid : d * (raw - b₂) = s₂ * a₂ * (b₁ - b₂) + s₃ * (curvePoly45 ℚ - b₂ ^ 2) := by
        linear_combination hraw + b₂ * hbez
      have hdvd_d : a₂ ∣ d * (raw - b₂) := by
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₂ s₂) _) (dvd_mul_of_dvd_right hdvd₂ s₃)
      rw [ha₂'] at hdvd_d
      exact (mul_dvd_mul_iff_left hd_ne).mp hdvd_d
    have ha1p_dvd : a₁' ∣ raw - b₁ := by
      have hid : d * (raw - b₁) = s₁ * a₁ * (b₂ - b₁) + s₃ * (curvePoly45 ℚ - b₁ ^ 2) := by
        linear_combination hraw + b₁ * hbez
      have hdvd_d : a₁ ∣ d * (raw - b₁) := by
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₁ s₁) _) (dvd_mul_of_dvd_right hdvd₁ s₃)
      rw [ha₁'] at hdvd_d
      exact (mul_dvd_mul_iff_left hd_ne).mp hdvd_d
    have hda3_dvd_cross : d * a₃ ∣ b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw := by
      have hid : d * (b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw) =
          s₁ * a₁ * (curvePoly45 ℚ - b₂ ^ 2) + s₂ * a₂ * (curvePoly45 ℚ - b₁ ^ 2) := by
        linear_combination (b₁ * b₂ + curvePoly45 ℚ) * (-hbez) - (b₁ + b₂) * hraw
      have hdvd_a12 : a₁ * a₂ ∣ d * (b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw) := by
        rw [hid]
        have h1 : a₁ * a₂ ∣ s₁ * a₁ * (curvePoly45 ℚ - b₂ ^ 2) := by
          rcases hdvd₂ with ⟨w, hw⟩; exact ⟨s₁ * w, by rw [hw]; ring⟩
        have h2 : a₁ * a₂ ∣ s₂ * a₂ * (curvePoly45 ℚ - b₁ ^ 2) := by
          rcases hdvd₁ with ⟨w, hw⟩; exact ⟨s₂ * w, by rw [hw]; ring⟩
        exact dvd_add h1 h2
      rw [← hq₃_mul, mul_assoc] at hdvd_a12
      have hdvd_dq3 : d * q₃ ∣ b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw :=
        (mul_dvd_mul_iff_left hd_ne).mp hdvd_a12
      rcases hdvd_dq3 with ⟨w, hw⟩
      exact ⟨Polynomial.C c₃ * w, by rw [hw, hq₃_a₃]; ring⟩
    have hdraw_mem : (⟨-(d * raw), d⟩ : CoordRing45 ℚ) ∈
        mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ := by
      have hm1 : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨-b₂, 1⟩ ∈
          mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hm2 : (⟨-b₁, 1⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ ∈
          mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have hm3 : (⟨-b₁, 1⟩ : CoordRing45 ℚ) * ⟨-b₂, 1⟩ ∈
          mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcomb := Ideal.sub_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨s₁, 0⟩ : CoordRing45 ℚ) hm1)
          (Ideal.mul_mem_left _ (⟨s₂, 0⟩ : CoordRing45 ℚ) hm2))
        (Ideal.mul_mem_left _ (⟨s₃, 0⟩ : CoordRing45 ℚ) hm3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_mul, mul_neg]
        linear_combination -hraw
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg]
        linear_combination -hbez
    have ha₃_dvd_raw : a₃ ∣ curvePoly45 ℚ - raw ^ 2 := by
      have hdraw_conj : (⟨-(d * raw), -d⟩ : CoordRing45 ℚ) ∈
          mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂) := by
        have hm := Ideal.mem_map_of_mem σ hdraw_mem
        rw [Ideal.map_mul, hσ_mum, hσ_mum] at hm
        exact hm
      have hprod_mem : (⟨-(d * raw), d⟩ : CoordRing45 ℚ) * ⟨-(d * raw), -d⟩ ∈
          (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂) *
          (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂)) :=
        Ideal.mul_mem_mul hdraw_mem hdraw_conj
      have hid_eq : (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂) *
          (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂)) =
          Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := by
        calc (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂) *
              (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂))
            = (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₁ (-b₁)) *
              (mumfordIdeal45 a₂ b₂ * mumfordIdeal45 a₂ (-b₂)) := by rw [mul_mul_mul_comm]
          _ = Ideal.span {⟨a₁, 0⟩} * Ideal.span {⟨a₂, 0⟩} := by
              rw [h_conj a₁ b₁ hdvd₁, h_conj a₂ b₂ hdvd₂]
          _ = Ideal.span {⟨a₁ * a₂, 0⟩} := by
              rw [Ideal.span_singleton_mul_span_singleton,
                show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
                  apply QuadraticAlgebra.ext <;> simp]
      rw [hid_eq, Ideal.mem_span_singleton] at hprod_mem
      rcases hprod_mem with ⟨z, hz⟩
      have hre := congrArg QuadraticAlgebra.re hz
      simp only [QuadraticAlgebra.re_mul, mul_zero, neg_mul, mul_neg, neg_neg] at hre
      have hdvd_dd : d * d * q₃ ∣ d * d * (curvePoly45 ℚ - raw ^ 2) := by
        rw [hq₃_mul]
        refine ⟨-z.re, ?_⟩
        linear_combination -hre
      have hdvd_q3 : q₃ ∣ curvePoly45 ℚ - raw ^ 2 :=
        (mul_dvd_mul_iff_left hdd_ne).mp hdvd_dd
      rcases hdvd_q3 with ⟨w, hw⟩
      exact ⟨Polynomial.C c₃ * w, by rw [hw, hq₃_a₃]; ring⟩
    have hcop_d : IsCoprime d (b₁ - b₂) := by
      rw [← EuclideanDomain.gcd_isUnit_iff]
      let g := EuclideanDomain.gcd d (b₁ - b₂)
      have hgd : g ∣ d := EuclideanDomain.gcd_dvd_left d (b₁ - b₂)
      have hgsub : g ∣ b₁ - b₂ := EuclideanDomain.gcd_dvd_right d (b₁ - b₂)
      have hgsum : g ∣ b₁ + b₂ := dvd_trans hgd ⟨t_sum, ht_sum⟩
      have hg2b1 : g ∣ 2 * b₁ := by
        have h := dvd_add hgsum hgsub
        have heq : b₁ + b₂ + (b₁ - b₂) = 2 * b₁ := by ring
        rwa [heq] at h
      have hgb1 : g ∣ b₁ := by
        rcases hg2b1 with ⟨t, ht⟩
        refine ⟨Polynomial.C (2 : ℚ)⁻¹ * t, ?_⟩
        have h2inv : Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) = 1 := by
          rw [show (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) from rfl, ← map_mul]; norm_num
        calc b₁ = Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) * b₁ := by rw [h2inv, one_mul]
          _ = Polynomial.C (2 : ℚ)⁻¹ * (2 * b₁) := by rw [mul_assoc]
          _ = Polynomial.C (2 : ℚ)⁻¹ * (g * t) := by rw [ht]
          _ = g * (Polynomial.C (2 : ℚ)⁻¹ * t) := by ring
      have hga1 : g ∣ a₁ := dvd_trans hgd ⟨a₁', ha₁'⟩
      have hgF : g ∣ curvePoly45 ℚ := by
        have h1 : g ∣ curvePoly45 ℚ - b₁ ^ 2 := dvd_trans hga1 hdvd₁
        have h2 : g ∣ b₁ ^ 2 := dvd_pow hgb1 (by norm_num)
        have h3 := dvd_add h1 h2
        simpa [sub_add_cancel] using h3
      rcases hgF with ⟨t, ht⟩
      rcases hFirred.isUnit_or_isUnit ht with hg_u | ht_u
      · exact hg_u
      · exfalso
        rcases Polynomial.isUnit_iff.mp ht_u with ⟨α, hα, hαeq⟩
        have hdeg_g : g.natDegree = 5 := by
          have := congrArg Polynomial.natDegree ht
          rw [hdegF, ← hαeq, Polynomial.natDegree_mul_C hα.ne_zero] at this
          exact this.symm
        have hle := Polynomial.natDegree_le_of_dvd hga1 ha₁.ne_zero
        omega
    have hcomp_ideal_raw : mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ =
        Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ raw := by
      have hc3inv : Polynomial.C c₃⁻¹ * Polynomial.C c₃ = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ hc₃_ne, map_one]
      apply le_antisymm
      · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [SetLike.mem_coe]
        have hgA : (⟨d, 0⟩ : CoordRing45 ℚ) * ⟨a₃, 0⟩ ∈
            Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ raw :=
          Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.subset_span (Set.mem_insert _ _))
        have hgB : (⟨d, 0⟩ : CoordRing45 ℚ) * ⟨-raw, 1⟩ ∈
            Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ raw :=
          Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · convert Ideal.mul_mem_left _ (⟨d * Polynomial.C c₃, 0⟩ : CoordRing45 ℚ) hgA using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
            rw [← hq₃_mul, hq₃_a₃]; ring
          · simp
        · rcases ha2p_dvd with ⟨w, hw⟩
          have hcomb := Ideal.add_mem _
            (Ideal.mul_mem_left _ (⟨a₁', 0⟩ : CoordRing45 ℚ) hgB)
            (Ideal.mul_mem_left _ (⟨Polynomial.C c₃ * w, 0⟩ : CoordRing45 ℚ) hgA)
          convert hcomb using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
              add_zero, mul_neg]
            have h1 : Polynomial.C c₃ * a₃ = a₁' * a₂' := hq₃_a₃.symm.trans hq₃_eq
            linear_combination -b₂ * ha₁' + d * a₁' * hw - d * w * h1
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              mul_one, add_zero]
            linear_combination ha₁'
        · rcases ha1p_dvd with ⟨w, hw⟩
          have hcomb := Ideal.add_mem _
            (Ideal.mul_mem_left _ (⟨a₂', 0⟩ : CoordRing45 ℚ) hgB)
            (Ideal.mul_mem_left _ (⟨Polynomial.C c₃ * w, 0⟩ : CoordRing45 ℚ) hgA)
          convert hcomb using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
              add_zero, mul_neg]
            have h1 : Polynomial.C c₃ * a₃ = a₁' * a₂' := hq₃_a₃.symm.trans hq₃_eq
            linear_combination -b₁ * ha₂' + d * a₂' * hw - d * w * h1
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              mul_one, one_mul, add_zero, zero_add]
            linear_combination ha₂'
        · rcases hda3_dvd_cross with ⟨H, hH⟩
          have hcomb := Ideal.add_mem _
            (Ideal.mul_mem_left _ (⟨-t_sum, 0⟩ : CoordRing45 ℚ) hgB)
            (Ideal.mul_mem_left _ (⟨H, 0⟩ : CoordRing45 ℚ) hgA)
          convert hcomb using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
              mul_one, add_zero, neg_mul, mul_neg, neg_neg]
            linear_combination hH + raw * ht_sum
          · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              mul_one, one_mul, add_zero, neg_mul]
            linear_combination -ht_sum
      · rw [mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
        rw [SetLike.mem_coe]
        rcases hx with rfl
        rcases hy with rfl | rfl
        · rcases hcop_d with ⟨u, v, huv⟩
          have hm0 : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ ∈
              mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
            Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
              (Ideal.subset_span (Set.mem_insert _ _))
          have hm1 : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨-b₂, 1⟩ ∈
              mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
            Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have hm2 : (⟨-b₁, 1⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ ∈
              mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ :=
            Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              (Ideal.subset_span (Set.mem_insert _ _))
          have hg2 := Ideal.sub_mem _
            (Ideal.mul_mem_left _ (⟨a₂', 0⟩ : CoordRing45 ℚ) hm1)
            (Ideal.mul_mem_left _ (⟨a₁', 0⟩ : CoordRing45 ℚ) hm2)
          have hcomb := Ideal.mul_mem_left _ (⟨Polynomial.C c₃⁻¹, 0⟩ : CoordRing45 ℚ)
            (Ideal.add_mem _
              (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ) hm0)
              (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 ℚ) hg2))
          convert hcomb using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
              mul_zero, zero_mul, add_zero, neg_mul, mul_neg]
            have h1 : Polynomial.C c₃ * a₃ = a₁' * a₂' := hq₃_a₃.symm.trans hq₃_eq
            calc d * a₃
                = (Polynomial.C c₃⁻¹ * Polynomial.C c₃) * (d * a₃) := by rw [hc3inv, one_mul]
              _ = Polynomial.C c₃⁻¹ * (d * (Polynomial.C c₃ * a₃)) := by ring
              _ = Polynomial.C c₃⁻¹ * (1 * (d * (a₁' * a₂'))) := by rw [h1, one_mul]
              _ = Polynomial.C c₃⁻¹ * ((u * d + v * (b₁ - b₂)) * (d * (a₁' * a₂'))) := by rw [huv]
              _ = Polynomial.C c₃⁻¹ * (u * (a₁ * a₂) +
                    v * (-(a₂' * (a₁ * b₂)) - -(a₁' * (b₁ * a₂)))) := by rw [ha₁', ha₂']; ring
          · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
              mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
            rw [ha₁', ha₂']; ring
        · convert hdraw_mem using 1
          apply QuadraticAlgebra.ext <;> simp
    have hb₃_deg : (raw %ₘ a₃).degree < a₃.degree := Polynomial.degree_modByMonic_lt raw ha₃_monic
    have hdiv_b₃ : raw %ₘ a₃ + a₃ * (raw /ₘ a₃) = raw := Polynomial.modByMonic_add_div raw a₃
    have ha₃_dvd_b₃ : a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 := by
      have hdiff : curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 =
          (curvePoly45 ℚ - raw ^ 2) + a₃ * ((raw /ₘ a₃) * (raw + raw %ₘ a₃)) := by
        linear_combination -(raw + raw %ₘ a₃) * hdiv_b₃
      rw [hdiff]
      exact dvd_add ha₃_dvd_raw (dvd_mul_right a₃ _)
    have hcomp_ideal : mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ =
        Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ (raw %ₘ a₃) := by
      rw [hcomp_ideal_raw,
          hmum_cong a₃ raw (raw %ₘ a₃) (raw /ₘ a₃) (by linear_combination -hdiv_b₃)]
    refine ⟨ha₃_monic, ha₃_deg_le4, hb₃_deg, ha₃_dvd_b₃, ?_⟩
    intro ha₃' hdvd₃' h₁' h₂'
    rw [← map_mul]
    symm
    have hd_el_ne : (⟨d, 0⟩ : CoordRing45 ℚ) ≠ 0 := fun h0 =>
      hd_ne (congrArg QuadraticAlgebra.re h0)
    have hd_map_ne : algebraMap (CoordRing45 ℚ) K ⟨d, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd_el_ne
    let y : Kˣ := Units.mk0 (algebraMap (CoordRing45 ℚ) K ⟨d, 0⟩)⁻¹ (inv_ne_zero hd_map_ne)
    rw [ClassGroup.mk_eq_mk]
    refine ⟨y, ?_⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_toPrincipalIdeal]
    change ((mumfordIdeal45 a₁ b₁ : FractionalIdeal S K) *
        (mumfordIdeal45 a₂ b₂ : FractionalIdeal S K)) *
        FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K ⟨d, 0⟩)⁻¹ =
      (mumfordIdeal45 a₃ (raw %ₘ a₃) : FractionalIdeal S K)
    rw [← FractionalIdeal.coeIdeal_mul, hcomp_ideal, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, mul_right_comm,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hd_map_ne,
      FractionalIdeal.spanSingleton_one, one_mul]
  have hred_step : ∀ (a₃ b₃ q' a' : Polynomial ℚ),
      a₃.Monic → ¬ (a₃.natDegree ≤ 2) → a₃.natDegree ≤ 4 →
      b₃.degree < a₃.degree → a₃ * q' = curvePoly45 ℚ - b₃ ^ 2 →
      a' = polyMonic45 q' →
      IsMumfordRed45 a' ((-b₃) %ₘ a') ∧
      (∀ (ha' : a'.Monic) (hdvd' : a' ∣ curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2)
         (ha₃ : a₃.Monic) (hdvd₃ : a₃ ∣ curvePoly45 ℚ - b₃ ^ 2),
        ClassGroup.mk _ (mkUnit a' ((-b₃) %ₘ a') ha' hdvd') =
          ClassGroup.mk _ (mkUnit a₃ b₃ ha₃ hdvd₃)) := by
    intro a₃ b₃ q' a' ha₃_monic hgt2 ha₃_le4 hb₃_deg hq'_mul ha'_def
    have hq'_ne : q' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq'_mul; exact (hF_sub_sq b₃).1 hq'_mul.symm
    have ha'_monic : a'.Monic := ha'_def ▸ (h_polyMonic q' hq'_ne).1
    have ha'_deg_eq : a'.natDegree = q'.natDegree := ha'_def ▸ (h_polyMonic q' hq'_ne).2.1
    have hq'_a' : q' = Polynomial.C q'.leadingCoeff * a' := ha'_def ▸ (h_polyMonic q' hq'_ne).2.2
    have hb₃_nat_lt : b₃.natDegree < a₃.natDegree := by
      by_cases hb0 : b₃ = 0
      · rw [hb0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree hb0, Polynomial.degree_eq_natDegree ha₃_monic.ne_zero]
          at hb₃_deg
        exact_mod_cast hb₃_deg
    have ha'_deg_le2 : a'.natDegree ≤ 2 := by
      have hsum_deg : a₃.natDegree + a'.natDegree = max 5 (2 * b₃.natDegree) := by
        rw [ha'_deg_eq, ← Polynomial.natDegree_mul ha₃_monic.ne_zero hq'_ne, hq'_mul]
        exact (hF_sub_sq b₃).2
      omega
    have ha'_dvd_b₃ : a' ∣ curvePoly45 ℚ - b₃ ^ 2 := by
      set cq' : ℚ := q'.leadingCoeff
      refine ⟨a₃ * Polynomial.C cq', ?_⟩
      calc curvePoly45 ℚ - b₃ ^ 2 = a₃ * q' := hq'_mul.symm
        _ = a₃ * (Polynomial.C cq' * a') := by rw [hq'_a']
        _ = a' * (a₃ * Polynomial.C cq') := by ring
    have ha'_dvd_nb₃ : a' ∣ curvePoly45 ℚ - (-b₃) ^ 2 := by simpa [neg_sq] using ha'_dvd_b₃
    have hb'_deg : ((-b₃) %ₘ a').degree < a'.degree :=
        Polynomial.degree_modByMonic_lt (-b₃) ha'_monic
    have hdiv_b' : (-b₃) %ₘ a' + a' * ((-b₃) /ₘ a') = -b₃ :=
        Polynomial.modByMonic_add_div (-b₃) a'
    have ha'_dvd_b' : a' ∣ curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2 := by
      have hdiff : curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2 =
          (curvePoly45 ℚ - b₃ ^ 2) + a' * (((-b₃) /ₘ a') * (-b₃ + (-b₃) %ₘ a')) := by
        linear_combination -(-b₃ + (-b₃) %ₘ a') * hdiv_b'
      rw [hdiff]
      exact dvd_add ha'_dvd_b₃ (dvd_mul_right a' _)
    refine ⟨⟨ha'_monic, ha'_deg_le2, hb'_deg, ha'_dvd_b'⟩, ?_⟩
    intro ha' hdvd' ha₃ hdvd₃
    let U₃ := mkUnit a₃ b₃ ha₃ hdvd₃
    let U_mid := mkUnit a' b₃ ha'_monic ha'_dvd_b₃
    let U_neg := mkUnit a' (-b₃) ha'_monic ha'_dvd_nb₃
    let U' := mkUnit a' ((-b₃) %ₘ a') ha' hdvd'
    have hU_neg_eq : U_neg = U' := by
      apply Units.ext
      change (mumfordIdeal45 a' (-b₃) : FractionalIdeal S K) =
        (mumfordIdeal45 a' ((-b₃) %ₘ a') : FractionalIdeal S K)
      rw [hmum_cong a' (-b₃) ((-b₃) %ₘ a') ((-b₃) /ₘ a') (by linear_combination -hdiv_b')]
    have h3m : ClassGroup.mk _ (U₃ * U_mid) = 1 := by
      have hcoe : ((U₃ * U_mid : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((mumfordIdeal45 a₃ b₃ * mumfordIdeal45 a' b₃ : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S K) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨⟨-b₃, 1⟩, fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0), ?_⟩
      rw [ha'_def]
      exact h_red_prod a₃ b₃ q' hq'_mul.symm
    have hmn : ClassGroup.mk _ (U_mid * U_neg) = 1 := by
      have hcoe : ((U_mid * U_neg : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((mumfordIdeal45 a' b₃ * mumfordIdeal45 a' (-b₃) : Ideal (CoordRing45 ℚ)) :
            FractionalIdeal S K) := by
        rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      exact ⟨⟨a', 0⟩, fun h0 => ha'_monic.ne_zero (congrArg QuadraticAlgebra.re h0),
        h_conj a' b₃ ha'_dvd_b₃⟩
    rw [map_mul] at h3m hmn
    change ClassGroup.mk _ U' = ClassGroup.mk _ U₃
    rw [← hU_neg_eq]
    calc ClassGroup.mk _ U_neg
        = (ClassGroup.mk _ U₃ * ClassGroup.mk _ U_mid) * ClassGroup.mk _ U_neg := by
            rw [h3m, one_mul]
      _ = ClassGroup.mk _ U₃ * (ClassGroup.mk _ U_mid * ClassGroup.mk _ U_neg) := by
            rw [mul_assoc]
      _ = ClassGroup.mk _ U₃ := by rw [hmn, mul_one]
  have hadd_all : ∀ D₁ D₂ (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2),
      ∃ hadd : IsMumfordRed45 (cantorAdd45 D₁ D₂).1 (cantorAdd45 D₁ D₂).2,
        Φ ⟨cantorAdd45 D₁ D₂, hadd⟩ = Φ ⟨D₁, h₁⟩ + Φ ⟨D₂, h₂⟩ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
    let d₁ := EuclideanDomain.gcd a₁ a₂
    let e₁ := EuclideanDomain.gcdA a₁ a₂
    let e₂ := EuclideanDomain.gcdB a₁ a₂
    let d := EuclideanDomain.gcd d₁ (b₁ + b₂)
    let c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
    let c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
    let s₁ := c₁ * e₁
    let s₂ := c₁ * e₂
    let s₃ := c₂
    let q₃ := (a₁ * a₂) / (d * d)
    let a₃ := polyMonic45 q₃
    let raw := (s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d
    let b₃ := raw %ₘ a₃
    have hd_dvd_d1 : d ∣ d₁ := EuclideanDomain.gcd_dvd_left d₁ (b₁ + b₂)
    have hd_dvd_b12 : d ∣ b₁ + b₂ := EuclideanDomain.gcd_dvd_right d₁ (b₁ + b₂)
    have hd_dvd_a1 : d ∣ a₁ := dvd_trans hd_dvd_d1 (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hd_dvd_a2 : d ∣ a₂ := dvd_trans hd_dvd_d1 (EuclideanDomain.gcd_dvd_right a₁ a₂)
    have hd_ne : d ≠ 0 := fun h0 => h₁.1.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_dvd_a1))
    have hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d := by
      have h1 : d₁ = a₁ * e₁ + a₂ * e₂ := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
      have h2 : d = d₁ * c₁ + (b₁ + b₂) * c₂ := EuclideanDomain.gcd_eq_gcd_ab d₁ (b₁ + b₂)
      rw [h2, h1]; simp only [s₁, s₂, s₃]; ring
    have hdd_dvd : d * d ∣ a₁ * a₂ := mul_dvd_mul hd_dvd_a1 hd_dvd_a2
    have hq₃_mul : d * d * q₃ = a₁ * a₂ :=
      EuclideanDomain.mul_div_cancel' (mul_ne_zero hd_ne hd_ne) hdd_dvd
    have hd_dvd_N : d ∣ s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ) := by
      have hbf : b₁ * b₂ + curvePoly45 ℚ = b₁ * (b₁ + b₂) + (curvePoly45 ℚ - b₁ ^ 2) := by ring
      have hd_bf : d ∣ b₁ * b₂ + curvePoly45 ℚ := by
        rw [hbf]
        exact dvd_add (dvd_mul_of_dvd_right hd_dvd_b12 b₁) (dvd_trans hd_dvd_a1 h₁.2.2.2)
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_dvd_a1 s₁) b₂)
                 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_dvd_a2 s₂) b₁))
        (dvd_mul_of_dvd_right hd_bf s₃)
    have hraw : d * raw = s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ) :=
      EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_N
    rcases hcomp_step a₁ b₁ a₂ b₂ d s₁ s₂ s₃ q₃ a₃ raw h₁ h₂ hd_dvd_a1 hd_dvd_a2 hd_dvd_b12
      hbez hq₃_mul rfl hraw with ⟨ha₃_monic, ha₃_le4, hb₃_deg, ha₃_dvd_b₃, hmk_comp⟩
    have hres : cantorAdd45 (a₁, b₁) (a₂, b₂) =
        if a₃.natDegree ≤ 2 then (a₃, b₃)
        else (polyMonic45 ((curvePoly45 ℚ - b₃ ^ 2) / a₃),
              (-b₃) %ₘ polyMonic45 ((curvePoly45 ℚ - b₃ ^ 2) / a₃)) := rfl
    rw [hres]
    split_ifs with hle2
    · refine ⟨⟨ha₃_monic, hle2, hb₃_deg, ha₃_dvd_b₃⟩, ?_⟩
      exact congrArg Additive.ofMul (hmk_comp ha₃_monic ha₃_dvd_b₃ h₁ h₂)
    · let q' := (curvePoly45 ℚ - b₃ ^ 2) / a₃
      let a' := polyMonic45 q'
      have hq'_mul : a₃ * q' = curvePoly45 ℚ - b₃ ^ 2 :=
        EuclideanDomain.mul_div_cancel' ha₃_monic.ne_zero ha₃_dvd_b₃
      rcases hred_step a₃ b₃ q' a' ha₃_monic hle2 ha₃_le4 hb₃_deg hq'_mul rfl with
        ⟨hred', hmk_red⟩
      refine ⟨hred', ?_⟩
      exact congrArg Additive.ofMul
        ((hmk_red hred'.1 hred'.2.2.2 ha₃_monic ha₃_dvd_b₃).trans
          (hmk_comp ha₃_monic ha₃_dvd_b₃ h₁ h₂))
  refine ⟨Φ, hΦ_inj, hΦ_zero, hΦ_pt, h0_mem, hneg_mem,
    fun D₁ D₂ h₁ h₂ => (hadd_all D₁ D₂ h₁ h₂).1,
    hΦ_neg,
    fun D₁ D₂ h₁ h₂ hadd => ?_⟩
  exact (hadd_all D₁ D₂ h₁ h₂).2

end SingmastersConjecture
