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
public import SingmastersConjecture.FourFive.CoordBound.CantorHelpers

/-!
# Cantor–Mumford Group Embedding into `J45 ℚ` (Pillar 5)

Proves `cantor_mumford_group_embedding`: embeds `MumfordRed45` bijectively into `J45 ℚ`, showing
compatibility with `cantorZero45`, `cantorNeg45`, `cantorAdd45`, and `j45Point`.
-/

@[expose] public section

namespace SingmastersConjecture

section

open Polynomial

private noncomputable abbrev S45 := nonZeroDivisors (CoordRing45 ℚ)
private noncomputable abbrev K45F := FractionRing (CoordRing45 ℚ)

private noncomputable def mumfordIdeal45 (a b : (ℚ)[X]) : Ideal (CoordRing45 ℚ) :=
  Ideal.span {⟨a, 0⟩, ⟨-b, 1⟩}

private lemma memA45 (a b : (ℚ)[X]) : (⟨a, 0⟩ : CoordRing45 ℚ) ∈ mumfordIdeal45 a b :=
  Ideal.subset_span (Set.mem_insert _ _)

private lemma memB45 (a b : (ℚ)[X]) : (⟨-b, 1⟩ : CoordRing45 ℚ) ∈ mumfordIdeal45 a b :=
  Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ) (Set.mem_singleton _))

private lemma curvePoly45_irred_aux : Irreducible (curvePoly45 ℚ) :=
  (associated_unit_mul_left (polyF45 ℚ) 5
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num)))).symm.irreducible irred_polyF45_45

private lemma curvePoly45_natDeg_aux : (curvePoly45 ℚ).natDegree = 5 := by
  rw [show curvePoly45 ℚ = C (5 : ℚ) * polyF45 ℚ from rfl, natDegree_C_mul (by norm_num),
    polyF45_natDegree_45]

private lemma curvePoly45_sub_sq_aux (b : (ℚ)[X]) :
    curvePoly45 ℚ - b ^ 2 ≠ 0 ∧ (curvePoly45 ℚ - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
  have hdegF := curvePoly45_natDeg_aux
  have hdeg : (curvePoly45 ℚ - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
    by_cases hb0 : b = 0
    · simp [hb0, hdegF]
    · have hbd : (b ^ 2).natDegree = 2 * b.natDegree := natDegree_pow b 2
      rcases lt_or_gt_of_ne (show (b ^ 2).natDegree ≠ (curvePoly45 ℚ).natDegree by omega) with h | h
      · rw [natDegree_sub_eq_left_of_natDegree_lt h, hdegF]; omega
      · rw [natDegree_sub_eq_right_of_natDegree_lt h, hbd]; omega
  exact ⟨fun h0 => by rw [h0, natDegree_zero] at hdeg; omega, hdeg⟩

private lemma mumford_bezout_aux (a b q : (ℚ)[X]) (hq : curvePoly45 ℚ - b ^ 2 = a * q) :
    ∃ u v w : (ℚ)[X], u * a + v * q + w * (2 * b) = 1 := by
  let J : Ideal (ℚ)[X] := Ideal.span {a, q, 2 * b}
  let g := Submodule.IsPrincipal.generator J
  have hJ : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hga : g ∣ a := Ideal.mem_span_singleton.mp (hJ.symm ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hgq : g ∣ q := Ideal.mem_span_singleton.mp
    (hJ.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert _ _)))
  have hg2b : g ∣ 2 * b := Ideal.mem_span_singleton.mp (hJ.symm ▸ Ideal.subset_span
    (Set.mem_insert_of_mem a (Set.mem_insert_of_mem q (Set.mem_singleton (2 * b)))))
  have hgb : g ∣ b := by
    rcases hg2b with ⟨t, ht⟩; refine ⟨C (2 : ℚ)⁻¹ * t, ?_⟩
    have h2 : C (2 : ℚ)⁻¹ * (2 : (ℚ)[X]) = 1 := by
      rw [show (2 : (ℚ)[X]) = C (2 : ℚ) from rfl, ← map_mul]; norm_num
    calc b = C (2 : ℚ)⁻¹ * (2 * b) := by rw [← mul_assoc, h2, one_mul]
      _ = g * (C (2 : ℚ)⁻¹ * t) := by rw [ht]; ring
  have hggF : g * g ∣ curvePoly45 ℚ := by
    rw [show curvePoly45 ℚ = a * q + b * b by rw [← hq]; ring]
    exact dvd_add (mul_dvd_mul hga hgq) (mul_dvd_mul hgb hgb)
  have h1 : (1 : (ℚ)[X]) ∈ Submodule.span (ℚ)[X] (insert a ({q, 2 * b} : Set (ℚ)[X])) := by
    change (1 : (ℚ)[X]) ∈ J
    rw [← hJ, Ideal.span_singleton_eq_top.mpr (curvePoly45_irred_aux.squarefree g hggF)]; trivial
  rw [Submodule.mem_span_insert] at h1; rcases h1 with ⟨u, z, hz, h1eq⟩
  rw [Ideal.mem_span_pair] at hz; rcases hz with ⟨v, w, hvw⟩
  rw [smul_eq_mul] at h1eq; exact ⟨u, v, w, by linear_combination -h1eq + hvw⟩

private lemma mumford_cong_aux (a b₁ b₂ t : (ℚ)[X]) (ht : b₁ - b₂ = a * t) :
    mumfordIdeal45 a b₁ = mumfordIdeal45 a b₂ := by
  apply le_antisymm <;> rw [mumfordIdeal45, Ideal.span_le] <;> rintro z (rfl | rfl) <;>
    rw [SetLike.mem_coe]
  · exact memA45 a b₂
  · convert Ideal.sub_mem _ (memB45 a b₂) (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 ℚ) _
      (memA45 a b₂)) using 1
    apply QuadraticAlgebra.ext <;> simp; linear_combination -ht
  · exact memA45 a b₁
  · convert Ideal.add_mem _ (memB45 a b₁) (Ideal.mul_mem_right (⟨t, 0⟩ : CoordRing45 ℚ) _
      (memA45 a b₁)) using 1
    apply QuadraticAlgebra.ext <;> simp; linear_combination ht

private lemma mumford_conj_aux (a b : (ℚ)[X]) (hdvd : a ∣ curvePoly45 ℚ - b ^ 2) :
    mumfordIdeal45 a b * mumfordIdeal45 a (-b) = Ideal.span {⟨a, 0⟩} := by
  rcases hdvd with ⟨q, hq⟩; apply le_antisymm
  · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · refine ⟨⟨q, 0⟩, ?_⟩; apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_one, mul_zero, add_zero, neg_neg, neg_mul]
        linear_combination hq
      · simp
  · rw [Ideal.span_singleton_le_iff_mem]
    rcases mumford_bezout_aux a b q hq with ⟨u, v, w, huvw⟩
    have hcomb := Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memA45 a b) (memA45 a (-b))))
        (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memB45 a b) (memB45 a (-b)))))
      (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 ℚ) (Ideal.sub_mem _
        (Ideal.mul_mem_mul (memA45 a b) (memB45 a (-b)))
        (Ideal.mul_mem_mul (memB45 a b) (memA45 a (-b)))))
    convert hcomb using 1; apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        mul_zero, zero_mul, mul_one, add_zero, neg_neg, neg_mul]
      linear_combination -a * huvw - v * hq
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_neg]; ring

private noncomputable def mkMumUnit45 (a b : (ℚ)[X]) (ha : a.Monic)
    (hdvd : a ∣ curvePoly45 ℚ - b ^ 2) : (FractionalIdeal S45 K45F)ˣ :=
  Units.mkOfMulEqOne (mumfordIdeal45 a b : FractionalIdeal S45 K45F)
    (FractionalIdeal.spanSingleton S45 (algebraMap (CoordRing45 ℚ) K45F ⟨a, 0⟩)⁻¹ *
      (mumfordIdeal45 a (-b) : FractionalIdeal S45 K45F)) (by
    have hane : (⟨a, 0⟩ : CoordRing45 ℚ) ≠ 0 := fun h0 =>
      ha.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hamap : algebraMap (CoordRing45 ℚ) K45F ⟨a, 0⟩ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hane
    rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, mumford_conj_aux a b hdvd,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ hamap, FractionalIdeal.spanSingleton_one])

private noncomputable def conjSigma45 : CoordRing45 ℚ →+* CoordRing45 ℚ where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := QuadraticAlgebra.ext rfl neg_zero
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> (simp; try ring)
  map_zero' := QuadraticAlgebra.ext rfl neg_zero
  map_add' _ _ := QuadraticAlgebra.ext (by simp) (by simp; ring)

private lemma ideal_map_conj_mumford45 (a b : (ℚ)[X]) :
    Ideal.map conjSigma45 (mumfordIdeal45 a b) = mumfordIdeal45 a (-b) := by
  have hσa : conjSigma45 ⟨a, 0⟩ = ⟨a, 0⟩ := QuadraticAlgebra.ext rfl neg_zero
  have hσb : conjSigma45 ⟨-b, 1⟩ = -⟨-(-b), 1⟩ :=
    QuadraticAlgebra.ext (neg_neg (-b)).symm rfl
  apply le_antisymm
  · rw [mumfordIdeal45, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz; rw [SetLike.mem_coe]
    rcases hz with rfl | rfl
    · rw [hσa]; exact memA45 a (-b)
    · rw [hσb]; exact neg_mem (memB45 a (-b))
  · rw [mumfordIdeal45, Ideal.span_le]
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz; rw [SetLike.mem_coe]
    rcases hz with rfl | rfl
    · have hm := Ideal.mem_map_of_mem conjSigma45 (memA45 a b)
      rwa [hσa] at hm
    · rw [show (⟨-(-b), 1⟩ : CoordRing45 ℚ) = -(conjSigma45 ⟨-b, 1⟩) by
        rw [hσb, neg_neg (⟨-(-b), 1⟩ : CoordRing45 ℚ)]]
      exact neg_mem (Ideal.mem_map_of_mem conjSigma45 (memB45 a b))

private lemma ce_inj_aux {a₁ b₁ a₂ b₂ : (ℚ)[X]} (ha₁ : a₁.Monic) (hdeg₁ : a₁.natDegree ≤ 2)
    (hbd₁ : b₁.degree < a₁.degree) (hdvd₁ : a₁ ∣ curvePoly45 ℚ - b₁ ^ 2) (ha₂ : a₂.Monic)
    (hdeg₂ : a₂.natDegree ≤ 2) (hbd₂ : b₂.degree < a₂.degree) (hdvd₂ : a₂ ∣ curvePoly45 ℚ - b₂ ^ 2)
    (hmk12 : ClassGroup.mk _ (mkMumUnit45 a₁ b₁ ha₁ hdvd₁) =
      ClassGroup.mk _ (mkMumUnit45 a₂ b₂ ha₂ hdvd₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hdvd₂' : a₂ ∣ curvePoly45 ℚ - (-b₂) ^ 2 := by simpa [neg_sq] using hdvd₂
  let U₁ := mkMumUnit45 a₁ b₁ ha₁ hdvd₁
  let U₂ := mkMumUnit45 a₂ b₂ ha₂ hdvd₂
  let U₂' := mkMumUnit45 a₂ (-b₂) ha₂ hdvd₂'
  have h22' : ClassGroup.mk _ (U₂ * U₂') = 1 := by
    have hcoe : ((U₂ * U₂' : (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
        ((mumfordIdeal45 a₂ b₂ * mumfordIdeal45 a₂ (-b₂) : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S45 K45F) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr
      ⟨⟨a₂, 0⟩, fun h0 => ha₂.ne_zero (congrArg QuadraticAlgebra.re h0),
        mumford_conj_aux a₂ b₂ hdvd₂⟩
  have hcoe12' : ((U₁ * U₂' : (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
      ((mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ (-b₂) : Ideal (CoordRing45 ℚ)) :
        FractionalIdeal S45 K45F) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
  rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe12').mp
    (by rw [map_mul, hmk12, ← map_mul]; exact h22') with ⟨w, hw_ne, hJ_eq⟩
  have hJ_conj : mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ b₂ = Ideal.span {conjSigma45 w} := by
    have hm := congrArg (Ideal.map conjSigma45) hJ_eq
    rwa [Ideal.map_mul, ideal_map_conj_mumford45, ideal_map_conj_mumford45, neg_neg, Ideal.map_span,
      Set.image_singleton] at hm
  have hwσ : w * conjSigma45 w = ⟨QuadraticAlgebra.norm w, 0⟩ := by
    apply QuadraticAlgebra.ext
    · simp only [conjSigma45, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.norm_def, zero_mul, add_zero, mul_neg]; ring
    · simp only [conjSigma45, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_mul, mul_neg]; ring
  have hnorm_ideal : Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ)} =
      Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := calc
    Ideal.span {(⟨QuadraticAlgebra.norm w, 0⟩ : CoordRing45 ℚ)}
        = Ideal.span {w * conjSigma45 w} := by rw [hwσ]
    _ = Ideal.span {w} * Ideal.span {conjSigma45 w} :=
          (Ideal.span_singleton_mul_span_singleton _ _).symm
    _ = (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ (-b₂)) *
          (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ b₂) := by rw [← hJ_eq, ← hJ_conj]
    _ = (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₁ (-b₁)) *
          (mumfordIdeal45 a₂ b₂ * mumfordIdeal45 a₂ (-b₂)) := by
          rw [mul_mul_mul_comm, mul_comm (mumfordIdeal45 a₂ (-b₂))]
    _ = Ideal.span {⟨a₁, 0⟩} * Ideal.span {⟨a₂, 0⟩} := by
          rw [mumford_conj_aux a₁ b₁ hdvd₁, mumford_conj_aux a₂ b₂ hdvd₂]
    _ = Ideal.span {⟨a₁ * a₂, 0⟩} := by
          rw [Ideal.span_singleton_mul_span_singleton,
            show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
              apply QuadraticAlgebra.ext <;> simp]
  have hdvd_n : ∀ u v : (ℚ)[X], Ideal.span {(⟨u, 0⟩ : CoordRing45 ℚ)} = Ideal.span {⟨v, 0⟩} →
      v ∣ u := fun u v huv => by
    rcases Ideal.mem_span_singleton.mp (huv ▸ Ideal.subset_span (Set.mem_singleton _)) with ⟨z, hz⟩
    exact ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
  have hdvd_n1 : a₁ * a₂ ∣ QuadraticAlgebra.norm w := hdvd_n _ _ hnorm_ideal
  have hdvd_n2 : QuadraticAlgebra.norm w ∣ a₁ * a₂ := hdvd_n _ _ hnorm_ideal.symm
  have ha12_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁.ne_zero ha₂.ne_zero
  have hnw_ne : QuadraticAlgebra.norm w ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hdvd_n2; exact ha12_ne hdvd_n2
  have hdeg_norm : (QuadraticAlgebra.norm w).natDegree = a₁.natDegree + a₂.natDegree := by
    have h1 := natDegree_le_of_dvd hdvd_n1 hnw_ne; have h2' := natDegree_le_of_dvd hdvd_n2 ha12_ne
    rw [natDegree_mul ha₁.ne_zero ha₂.ne_zero] at h1 h2'; omega
  have hwim : w.im = 0 := by
    by_contra hq0
    have hnorm_w : QuadraticAlgebra.norm w = w.re ^ 2 - curvePoly45 ℚ * w.im ^ 2 := by
      rw [QuadraticAlgebra.norm_def]; simp [sq, mul_assoc]
    have hFq_deg : (curvePoly45 ℚ * w.im ^ 2).natDegree = 5 + 2 * w.im.natDegree := by
      rw [natDegree_mul curvePoly45_irred_aux.ne_zero (pow_ne_zero 2 hq0), natDegree_pow,
        curvePoly45_natDeg_aux]
    have hdeg_ge : 5 ≤ (QuadraticAlgebra.norm w).natDegree := by
      rw [hnorm_w]
      by_cases hp0 : w.re = 0
      · rw [hp0, zero_pow (by norm_num), zero_sub, natDegree_neg, hFq_deg]; omega
      · have hp_deg : (w.re ^ 2).natDegree = 2 * w.re.natDegree := natDegree_pow _ 2
        rcases lt_or_gt_of_ne (show (w.re ^ 2).natDegree ≠ (curvePoly45 ℚ * w.im ^ 2).natDegree by
            omega) with hlt | hgt
        · rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hFq_deg]; omega
        · rw [natDegree_sub_eq_left_of_natDegree_lt hgt]; omega
    omega
  set p : (ℚ)[X] := w.re
  have hw_eq : w = ⟨p, 0⟩ := QuadraticAlgebra.ext rfl hwim
  have hp_ne : p ≠ 0 := fun h0 => hw_ne (by rw [hw_eq, h0]; rfl)
  have h2p_deg : 2 * p.natDegree = a₁.natDegree + a₂.natDegree := by
    have hnw : QuadraticAlgebra.norm w = p ^ 2 := by
      rw [hw_eq, QuadraticAlgebra.norm_def]; simp [sq]
    rwa [hnw, natDegree_pow] at hdeg_norm
  have him_dvd : ∀ z : CoordRing45 ℚ, z ∈ Ideal.span {w} → p ∣ z.im := fun z hz => by
    rcases Ideal.mem_span_singleton.mp (hw_eq ▸ hz) with ⟨t, ht⟩
    have him := congrArg QuadraticAlgebra.im ht
    simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero] at him; exact ⟨t.im, him⟩
  have hp_dvd1 : p ∣ a₁ := by
    have hm := him_dvd _ (hJ_eq ▸ Ideal.mul_mem_mul (memA45 a₁ b₁) (memB45 a₂ (-b₂)))
    simpa [QuadraticAlgebra.im_mul] using hm
  have hp_dvd2 : p ∣ a₂ := by
    have hm := him_dvd _ (hJ_eq ▸ Ideal.mul_mem_mul (memB45 a₁ b₁) (memA45 a₂ (-b₂)))
    simpa [QuadraticAlgebra.im_mul] using hm
  have hp_deg1 := natDegree_le_of_dvd hp_dvd1 ha₁.ne_zero
  have hp_deg2 := natDegree_le_of_dvd hp_dvd2 ha₂.ne_zero
  have hmonic_eq : ∀ a : (ℚ)[X], a.Monic → p ∣ a → a.natDegree = p.natDegree →
      a = p * C p.leadingCoeff⁻¹ := fun a ha ⟨t, ht⟩ hdeg_eq => by
    have ht_ne : t ≠ 0 := fun h0 => ha.ne_zero (by rw [ht, h0, mul_zero])
    have ht_deg : t.natDegree = 0 := by
      have := congrArg natDegree ht; rw [natDegree_mul hp_ne ht_ne, hdeg_eq] at this; omega
    have htC := eq_C_of_natDegree_eq_zero ht_deg
    have hlc : p.leadingCoeff * t.coeff 0 = 1 := by
      have := congrArg leadingCoeff ht
      rw [ha.leadingCoeff, leadingCoeff_mul, htC, leadingCoeff_C] at this; exact this.symm
    rw [ht, htC, eq_inv_of_mul_eq_one_right hlc]
  have ha1_eq_p := hmonic_eq a₁ ha₁ hp_dvd1 (by omega)
  have ha_eq : a₁ = a₂ := ha1_eq_p.trans (hmonic_eq a₂ ha₂ hp_dvd2 (by omega)).symm
  have hp_dvd_sub : p ∣ b₂ - b₁ := by
    have hm := him_dvd _ (hJ_eq ▸ Ideal.mul_mem_mul (memB45 a₁ b₁) (memB45 a₂ (-b₂)))
    simp only [QuadraticAlgebra.im_mul, mul_one, one_mul, add_zero, neg_neg] at hm
    rcases hm with ⟨t, ht⟩; exact ⟨t, by linear_combination ht⟩
  have ha1_dvd_sub : a₁ ∣ b₂ - b₁ := by
    rcases hp_dvd_sub with ⟨t, ht⟩; refine ⟨C p.leadingCoeff * t, ?_⟩
    have hpc : C p.leadingCoeff⁻¹ * C p.leadingCoeff = (1 : (ℚ)[X]) := by
      rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne), map_one]
    rw [ha1_eq_p, ht]
    calc p * t = p * (C p.leadingCoeff⁻¹ * C p.leadingCoeff) * t := by rw [hpc, mul_one]
      _ = p * C p.leadingCoeff⁻¹ * (C p.leadingCoeff * t) := by ring
  have hb_eq : b₁ = b₂ := by
    have hsub_deg := (degree_sub_le b₂ b₁).trans_lt (max_lt (ha_eq ▸ hbd₂) hbd₁)
    have hsub0 : b₂ - b₁ = 0 := by
      by_contra hne; exact not_le_of_gt hsub_deg (degree_le_of_dvd ha1_dvd_sub hne)
    exact (sub_eq_zero.mp hsub0).symm
  exact ⟨ha_eq, hb_eq⟩

private lemma ce_red_prod_aux (a b q : (ℚ)[X]) (hq : curvePoly45 ℚ - b ^ 2 = a * q) :
    mumfordIdeal45 a b * mumfordIdeal45 (polyMonic45 q) b = Ideal.span {⟨-b, 1⟩} := by
  have hq_ne : q ≠ 0 := fun h0 =>
    (curvePoly45_sub_sq_aux b).1 (by rw [h0, mul_zero] at hq; exact hq)
  let cq := q.leadingCoeff; have hcq : cq ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
  let a' := polyMonic45 q
  have hcinv : C cq⁻¹ * C cq = (1 : (ℚ)[X]) := by rw [← map_mul, inv_mul_cancel₀ hcq, map_one]
  have hqa' : q = C cq * a' := by
    dsimp only [a']
    rw [polyMonic45, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcq, map_one, one_mul]
  apply le_antisymm
  · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · refine ⟨⟨C cq⁻¹ * b, C cq⁻¹⟩, ?_⟩; apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one, neg_mul]
        calc a * a' = (C cq⁻¹ * C cq) * (a * a') := by rw [hcinv, one_mul]
          _ = C cq⁻¹ * (a * (C cq * a')) := by ring
          _ = C cq⁻¹ * (curvePoly45 ℚ - b ^ 2) := by rw [← hqa', ← hq]
          _ = -(b * (C cq⁻¹ * b)) + curvePoly45 ℚ * C cq⁻¹ := by ring
      · simp only [QuadraticAlgebra.im_mul, mul_zero, add_zero, one_mul, neg_mul]; ring
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    rcases mumford_bezout_aux a b q hq with ⟨u, v, w, huvw⟩
    have hcomb := Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memA45 a b) (memB45 a' b)))
        (Ideal.mul_mem_left _ (⟨v * C cq, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memB45 a b) (memA45 a' b))))
      (Ideal.mul_mem_left _ (⟨w, 0⟩ : CoordRing45 ℚ) (Ideal.sub_mem _
        (Ideal.mul_mem_left _ (⟨C cq, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memA45 a b) (memA45 a' b)))
        (Ideal.mul_mem_mul (memB45 a b) (memB45 a' b))))
    convert hcomb using 1; apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
        mul_zero, zero_mul, mul_one, add_zero, neg_mul, mul_neg]
      linear_combination b * huvw + w * hq + (w * a - b * v) * hqa'
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg]
      linear_combination -huvw + v * hqa'

private lemma ce_comp_step_aux (a₁ b₁ a₂ b₂ d s₁ s₂ s₃ q₃ a₃ raw : (ℚ)[X])
    (h₁ : IsMumfordRed45 a₁ b₁) (h₂ : IsMumfordRed45 a₂ b₂)
    (hd_dvd_a1 : d ∣ a₁) (hd_dvd_a2 : d ∣ a₂) (hd_dvd_b12 : d ∣ b₁ + b₂)
    (hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d)
    (hq₃_mul : d * d * q₃ = a₁ * a₂) (ha₃_def : a₃ = polyMonic45 q₃)
    (hraw : d * raw = s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) :
    a₃.Monic ∧ a₃.natDegree ≤ 4 ∧ (raw %ₘ a₃).degree < a₃.degree ∧
    a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 ∧
    (∀ (ha₃ : a₃.Monic) (hdvd₃ : a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2)
       (h₁ : IsMumfordRed45 a₁ b₁) (h₂ : IsMumfordRed45 a₂ b₂),
      ClassGroup.mk _ (mkMumUnit45 a₃ (raw %ₘ a₃) ha₃ hdvd₃) =
        ClassGroup.mk _ (mkMumUnit45 a₁ b₁ h₁.1 h₁.2.2.2) *
        ClassGroup.mk _ (mkMumUnit45 a₂ b₂ h₂.1 h₂.2.2.2)) := by
  rcases h₁ with ⟨ha₁, hdeg₁, _, hdvd₁⟩; rcases h₂ with ⟨ha₂, hdeg₂, _, hdvd₂⟩
  have hd_ne : d ≠ 0 := fun h0 => ha₁.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_dvd_a1))
  have hdd_ne : d * d ≠ 0 := mul_ne_zero hd_ne hd_ne
  rcases hd_dvd_a1 with ⟨a₁', ha₁'⟩; rcases hd_dvd_a2 with ⟨a₂', ha₂'⟩
  rcases hd_dvd_b12 with ⟨t_sum, ht_sum⟩
  have hq₃_eq : q₃ = a₁' * a₂' := mul_left_cancel₀ hdd_ne (by rw [hq₃_mul, ha₁', ha₂']; ring)
  have hq₃_ne : q₃ ≠ 0 := fun h0 =>
    mul_ne_zero ha₁.ne_zero ha₂.ne_zero (by rw [h0, mul_zero] at hq₃_mul; exact hq₃_mul.symm)
  have ha₃_monic : a₃.Monic := ha₃_def ▸ polyMonic45_monic hq₃_ne
  let c₃ : ℚ := q₃.leadingCoeff
  have hc₃_ne : c₃ ≠ 0 := leadingCoeff_ne_zero.mpr hq₃_ne
  have hq₃_a₃ : q₃ = C c₃ * a₃ := by
    rw [ha₃_def, polyMonic45, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₃_ne, map_one, one_mul]
  have ha₃_deg_le4 : a₃.natDegree ≤ 4 := by
    have hsum := congrArg natDegree hq₃_mul
    rw [natDegree_mul hdd_ne hq₃_ne, natDegree_mul ha₁.ne_zero ha₂.ne_zero,
      ← polyMonic45_natDegree hq₃_ne, ← ha₃_def] at hsum
    omega
  have ha2p_dvd : a₂' ∣ raw - b₂ := (mul_dvd_mul_iff_left hd_ne).mp <| by
    rw [← ha₂', show d * (raw - b₂) = s₂ * a₂ * (b₁ - b₂) + s₃ * (curvePoly45 ℚ - b₂ ^ 2) by
      linear_combination hraw + b₂ * hbez]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₂ s₂) _) (dvd_mul_of_dvd_right hdvd₂ s₃)
  have ha1p_dvd : a₁' ∣ raw - b₁ := (mul_dvd_mul_iff_left hd_ne).mp <| by
    rw [← ha₁', show d * (raw - b₁) = s₁ * a₁ * (b₂ - b₁) + s₃ * (curvePoly45 ℚ - b₁ ^ 2) by
      linear_combination hraw + b₁ * hbez]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left a₁ s₁) _) (dvd_mul_of_dvd_right hdvd₁ s₃)
  have hda3_dvd_cross : d * a₃ ∣ b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw := by
    have hid : d * (b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw) =
        s₁ * a₁ * (curvePoly45 ℚ - b₂ ^ 2) + s₂ * a₂ * (curvePoly45 ℚ - b₁ ^ 2) := by
      linear_combination (b₁ * b₂ + curvePoly45 ℚ) * (-hbez) - (b₁ + b₂) * hraw
    have hdvd_a12 : d * (d * q₃) ∣ d * (b₁ * b₂ + curvePoly45 ℚ - (b₁ + b₂) * raw) := by
      rw [← mul_assoc, hq₃_mul, hid]
      exact dvd_add (by rcases hdvd₂ with ⟨w, hw⟩; exact ⟨s₁ * w, by rw [hw]; ring⟩)
        (by rcases hdvd₁ with ⟨w, hw⟩; exact ⟨s₂ * w, by rw [hw]; ring⟩)
    rcases (mul_dvd_mul_iff_left hd_ne).mp hdvd_a12 with ⟨w, hw⟩
    exact ⟨C c₃ * w, by rw [hw, hq₃_a₃]; ring⟩
  have hdraw_mem : (⟨-(d * raw), d⟩ : CoordRing45 ℚ) ∈
      mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ := by
    have hcomb := Ideal.sub_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (⟨s₁, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memA45 a₁ b₁) (memB45 a₂ b₂)))
        (Ideal.mul_mem_left _ (⟨s₂, 0⟩ : CoordRing45 ℚ)
          (Ideal.mul_mem_mul (memB45 a₁ b₁) (memA45 a₂ b₂))))
      (Ideal.mul_mem_left _ (⟨s₃, 0⟩ : CoordRing45 ℚ)
        (Ideal.mul_mem_mul (memB45 a₁ b₁) (memB45 a₂ b₂)))
    convert hcomb using 1; apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        mul_zero, zero_mul, mul_one, add_zero, neg_mul, mul_neg]; linear_combination -hraw
    · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, mul_neg]; linear_combination -hbez
  have ha₃_dvd_raw : a₃ ∣ curvePoly45 ℚ - raw ^ 2 := by
    have hdraw_conj : (⟨-(d * raw), -d⟩ : CoordRing45 ℚ) ∈
        mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂) := by
      have hm := Ideal.mem_map_of_mem conjSigma45 hdraw_mem
      rwa [Ideal.map_mul, ideal_map_conj_mumford45, ideal_map_conj_mumford45] at hm
    have hid_eq : (mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂) *
        (mumfordIdeal45 a₁ (-b₁) * mumfordIdeal45 a₂ (-b₂)) =
        Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ)} := by
      rw [mul_mul_mul_comm, mumford_conj_aux a₁ b₁ hdvd₁, mumford_conj_aux a₂ b₂ hdvd₂,
        Ideal.span_singleton_mul_span_singleton,
        show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
          apply QuadraticAlgebra.ext <;> simp]
    rcases Ideal.mem_span_singleton.mp
        (hid_eq ▸ Ideal.mul_mem_mul hdraw_mem hdraw_conj) with ⟨z, hz⟩
    have hre := congrArg QuadraticAlgebra.re hz
    simp only [QuadraticAlgebra.re_mul, mul_zero, neg_mul, mul_neg, neg_neg] at hre
    have hdvd_dd : d * d * q₃ ∣ d * d * (curvePoly45 ℚ - raw ^ 2) := by
      rw [hq₃_mul]; exact ⟨-z.re, by linear_combination -hre⟩
    rcases (mul_dvd_mul_iff_left hdd_ne).mp hdvd_dd with ⟨w, hw⟩
    exact ⟨C c₃ * w, by rw [hw, hq₃_a₃]; ring⟩
  have hcop_d : IsCoprime d (b₁ - b₂) := by
    rw [← EuclideanDomain.gcd_isUnit_iff]; set g := EuclideanDomain.gcd d (b₁ - b₂)
    have hgb1 : g ∣ b₁ := by
      rcases dvd_add (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) ⟨t_sum, ht_sum⟩)
        (EuclideanDomain.gcd_dvd_right d (b₁ - b₂)) with ⟨t, ht⟩
      rw [show b₁ + b₂ + (b₁ - b₂) = 2 * b₁ by ring] at ht
      refine ⟨C (2 : ℚ)⁻¹ * t, ?_⟩
      have h2inv : C (2 : ℚ)⁻¹ * (2 : (ℚ)[X]) = 1 := by
        rw [show (2 : (ℚ)[X]) = C (2 : ℚ) from rfl, ← map_mul]; norm_num
      calc b₁ = C (2 : ℚ)⁻¹ * (2 * b₁) := by rw [← mul_assoc, h2inv, one_mul]
        _ = g * (C (2 : ℚ)⁻¹ * t) := by rw [ht]; ring
    have hga1 : g ∣ a₁ := dvd_trans (EuclideanDomain.gcd_dvd_left _ _) ⟨a₁', ha₁'⟩
    have hgF : g ∣ curvePoly45 ℚ := by
      rw [← sub_add_cancel (curvePoly45 ℚ) (b₁ ^ 2)]
      exact dvd_add (dvd_trans hga1 hdvd₁) (dvd_pow hgb1 two_ne_zero)
    rcases hgF with ⟨t, ht⟩; rcases curvePoly45_irred_aux.isUnit_or_isUnit ht with h | h
    · exact h
    · exfalso; rcases isUnit_iff.mp h with ⟨α, hα, hαeq⟩
      have := congrArg natDegree ht
      rw [curvePoly45_natDeg_aux, ← hαeq, natDegree_mul_C hα.ne_zero] at this
      have := natDegree_le_of_dvd hga1 ha₁.ne_zero; omega
  have hcomp_ideal_raw : mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ =
      Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ raw := by
    have hc3inv : C c₃⁻¹ * C c₃ = (1 : (ℚ)[X]) := by rw [← map_mul, inv_mul_cancel₀ hc₃_ne, map_one]
    apply le_antisymm
    · rw [mumfordIdeal45, mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy; rw [SetLike.mem_coe]
      have hgA := Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (⟨d, 0⟩ : CoordRing45 ℚ)))
        (memA45 a₃ raw)
      have hgB := Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton (⟨d, 0⟩ : CoordRing45 ℚ)))
        (memB45 a₃ raw)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · convert Ideal.mul_mem_left _ (⟨d * C c₃, 0⟩ : CoordRing45 ℚ) hgA using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; rw [← hq₃_mul, hq₃_a₃]; ring
        · simp
      · rcases ha2p_dvd with ⟨w, hw⟩
        convert Ideal.add_mem _ (Ideal.mul_mem_left _ (⟨a₁', 0⟩ : CoordRing45 ℚ) hgB)
          (Ideal.mul_mem_left _ (⟨C c₃ * w, 0⟩ : CoordRing45 ℚ) hgA) using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero,
            mul_neg]
          linear_combination -b₂ * ha₁' + d * a₁' * hw - d * w * (hq₃_a₃.symm.trans hq₃_eq)
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, mul_one,
            add_zero]; linear_combination ha₁'
      · rcases ha1p_dvd with ⟨w, hw⟩
        convert Ideal.add_mem _ (Ideal.mul_mem_left _ (⟨a₂', 0⟩ : CoordRing45 ℚ) hgB)
          (Ideal.mul_mem_left _ (⟨C c₃ * w, 0⟩ : CoordRing45 ℚ) hgA) using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero,
            mul_neg]
          linear_combination -b₁ * ha₂' + d * a₂' * hw - d * w * (hq₃_a₃.symm.trans hq₃_eq)
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, mul_one,
            one_mul, add_zero, zero_add]; linear_combination ha₂'
      · rcases hda3_dvd_cross with ⟨H, hH⟩
        convert Ideal.add_mem _ (Ideal.mul_mem_left _ (⟨-t_sum, 0⟩ : CoordRing45 ℚ) hgB)
          (Ideal.mul_mem_left _ (⟨H, 0⟩ : CoordRing45 ℚ) hgA) using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, zero_mul, mul_one,
            add_zero, neg_mul, mul_neg, neg_neg]; linear_combination hH + raw * ht_sum
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul, mul_one,
            one_mul, add_zero, neg_mul]; linear_combination -ht_sum
    · rw [mumfordIdeal45, Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy; rw [SetLike.mem_coe]
      rcases hx with rfl; rcases hy with rfl | rfl
      · rcases hcop_d with ⟨u, v, huv⟩
        have hm0 := Ideal.mul_mem_mul (memA45 a₁ b₁) (memA45 a₂ b₂)
        have hm1 := Ideal.mul_mem_mul (memA45 a₁ b₁) (memB45 a₂ b₂)
        have hm2 := Ideal.mul_mem_mul (memB45 a₁ b₁) (memA45 a₂ b₂)
        convert Ideal.mul_mem_left _ (⟨C c₃⁻¹, 0⟩ : CoordRing45 ℚ)
          (Ideal.add_mem _ (Ideal.mul_mem_left _ (⟨u, 0⟩ : CoordRing45 ℚ) hm0)
            (Ideal.mul_mem_left _ (⟨v, 0⟩ : CoordRing45 ℚ) (Ideal.sub_mem _
              (Ideal.mul_mem_left _ (⟨a₂', 0⟩ : CoordRing45 ℚ) hm1)
              (Ideal.mul_mem_left _ (⟨a₁', 0⟩ : CoordRing45 ℚ) hm2)))) using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
            mul_zero, zero_mul, add_zero, neg_mul, mul_neg]
          have h1 : C c₃ * a₃ = a₁' * a₂' := hq₃_a₃.symm.trans hq₃_eq
          calc d * a₃ = (C c₃⁻¹ * C c₃) * (d * a₃) := by rw [hc3inv, one_mul]
            _ = C c₃⁻¹ * (1 * (d * (a₁' * a₂'))) := by rw [← h1]; ring
            _ = C c₃⁻¹ * ((u * d + v * (b₁ - b₂)) * (d * (a₁' * a₂'))) := by rw [huv]
            _ = C c₃⁻¹ * (u * (a₁ * a₂) + v * (-(a₂' * (a₁ * b₂)) - -(a₁' * (b₁ * a₂)))) := by
                  rw [ha₁', ha₂']; ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
            mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]; rw [ha₁', ha₂']; ring
      · convert hdraw_mem using 1; apply QuadraticAlgebra.ext <;> simp
  have hb₃_deg := degree_modByMonic_lt raw ha₃_monic
  have hdiv_b₃ := modByMonic_add_div raw a₃
  have ha₃_dvd_b₃ : a₃ ∣ curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 := by
    rw [show curvePoly45 ℚ - (raw %ₘ a₃) ^ 2 =
        (curvePoly45 ℚ - raw ^ 2) + a₃ * ((raw /ₘ a₃) * (raw + raw %ₘ a₃)) by
      linear_combination -(raw + raw %ₘ a₃) * hdiv_b₃]
    exact dvd_add ha₃_dvd_raw (dvd_mul_right a₃ _)
  have hcomp_ideal : mumfordIdeal45 a₁ b₁ * mumfordIdeal45 a₂ b₂ =
      Ideal.span {(⟨d, 0⟩ : CoordRing45 ℚ)} * mumfordIdeal45 a₃ (raw %ₘ a₃) := by
    rw [hcomp_ideal_raw,
      mumford_cong_aux a₃ raw (raw %ₘ a₃) (raw /ₘ a₃) (by linear_combination -hdiv_b₃)]
  refine ⟨ha₃_monic, ha₃_deg_le4, hb₃_deg, ha₃_dvd_b₃, fun ha₃' hdvd₃' h₁' h₂' => ?_⟩
  rw [← map_mul]; symm
  have hd_map_ne : algebraMap (CoordRing45 ℚ) K45F ⟨d, 0⟩ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 =>
      hd_ne (congrArg QuadraticAlgebra.re h0)
  rw [ClassGroup.mk_eq_mk]
  refine ⟨Units.mk0 (algebraMap (CoordRing45 ℚ) K45F ⟨d, 0⟩)⁻¹ (inv_ne_zero hd_map_ne), ?_⟩
  apply Units.ext; rw [Units.val_mul, Units.val_mul, coe_toPrincipalIdeal]
  change ((mumfordIdeal45 a₁ b₁ : FractionalIdeal S45 K45F) *
      (mumfordIdeal45 a₂ b₂ : FractionalIdeal S45 K45F)) *
      FractionalIdeal.spanSingleton S45 (algebraMap (CoordRing45 ℚ) K45F ⟨d, 0⟩)⁻¹ =
    (mumfordIdeal45 a₃ (raw %ₘ a₃) : FractionalIdeal S45 K45F)
  rw [← FractionalIdeal.coeIdeal_mul, hcomp_ideal, FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.coeIdeal_span_singleton, mul_right_comm,
    FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hd_map_ne,
    FractionalIdeal.spanSingleton_one, one_mul]

private lemma ce_red_step_aux (a₃ b₃ q' a' : (ℚ)[X]) (ha₃_monic : a₃.Monic)
    (hgt2 : ¬ (a₃.natDegree ≤ 2)) (ha₃_le4 : a₃.natDegree ≤ 4) (hb₃_deg : b₃.degree < a₃.degree)
    (hq'_mul : a₃ * q' = curvePoly45 ℚ - b₃ ^ 2) (ha'_def : a' = polyMonic45 q') :
    IsMumfordRed45 a' ((-b₃) %ₘ a') ∧
    (∀ (ha' : a'.Monic) (hdvd' : a' ∣ curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2)
       (ha₃ : a₃.Monic) (hdvd₃ : a₃ ∣ curvePoly45 ℚ - b₃ ^ 2),
      ClassGroup.mk _ (mkMumUnit45 a' ((-b₃) %ₘ a') ha' hdvd') =
        ClassGroup.mk _ (mkMumUnit45 a₃ b₃ ha₃ hdvd₃)) := by
  have hq'_ne : q' ≠ 0 := fun h0 =>
    (curvePoly45_sub_sq_aux b₃).1 (by rw [h0, mul_zero] at hq'_mul; exact hq'_mul.symm)
  have ha'_monic : a'.Monic := ha'_def ▸ polyMonic45_monic hq'_ne
  have ha'_deg_eq : a'.natDegree = q'.natDegree := ha'_def ▸ polyMonic45_natDegree hq'_ne
  have hq'_a' : q' = C q'.leadingCoeff * a' := by
    rw [ha'_def, polyMonic45, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq'_ne), map_one, one_mul]
  have hb₃_nat_lt : b₃.natDegree < a₃.natDegree := by
    by_cases hb0 : b₃ = 0
    · rw [hb0, natDegree_zero]; omega
    · rw [degree_eq_natDegree hb0, degree_eq_natDegree ha₃_monic.ne_zero] at hb₃_deg
      exact_mod_cast hb₃_deg
  have ha'_deg_le2 : a'.natDegree ≤ 2 := by
    have hsum_deg : a₃.natDegree + a'.natDegree = max 5 (2 * b₃.natDegree) := by
      rw [ha'_deg_eq, ← natDegree_mul ha₃_monic.ne_zero hq'_ne, hq'_mul]
      exact (curvePoly45_sub_sq_aux b₃).2
    omega
  have ha'_dvd_b₃ : a' ∣ curvePoly45 ℚ - b₃ ^ 2 :=
    ⟨a₃ * C q'.leadingCoeff, by linear_combination -hq'_mul + a₃ * hq'_a'⟩
  have ha'_dvd_nb₃ : a' ∣ curvePoly45 ℚ - (-b₃) ^ 2 := by simpa [neg_sq] using ha'_dvd_b₃
  have hb'_deg := degree_modByMonic_lt (-b₃) ha'_monic
  have hdiv_b' := modByMonic_add_div (-b₃) a'
  have ha'_dvd_b' : a' ∣ curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2 := by
    rw [show curvePoly45 ℚ - ((-b₃) %ₘ a') ^ 2 =
        (curvePoly45 ℚ - b₃ ^ 2) + a' * (((-b₃) /ₘ a') * (-b₃ + (-b₃) %ₘ a')) by
      linear_combination -(-b₃ + (-b₃) %ₘ a') * hdiv_b']
    exact dvd_add ha'_dvd_b₃ (dvd_mul_right a' _)
  refine ⟨⟨ha'_monic, ha'_deg_le2, hb'_deg, ha'_dvd_b'⟩, fun ha' hdvd' ha₃ hdvd₃ => ?_⟩
  let U₃ := mkMumUnit45 a₃ b₃ ha₃ hdvd₃
  let U_mid := mkMumUnit45 a' b₃ ha'_monic ha'_dvd_b₃
  let U_neg := mkMumUnit45 a' (-b₃) ha'_monic ha'_dvd_nb₃
  let U' := mkMumUnit45 a' ((-b₃) %ₘ a') ha' hdvd'
  have hU_neg_eq : U_neg = U' := Units.ext <| by
    change (mumfordIdeal45 a' (-b₃) : FractionalIdeal S45 K45F) =
      (mumfordIdeal45 a' ((-b₃) %ₘ a') : FractionalIdeal S45 K45F)
    rw [mumford_cong_aux a' (-b₃) ((-b₃) %ₘ a') ((-b₃) /ₘ a') (by linear_combination -hdiv_b')]
  have h3m : ClassGroup.mk _ (U₃ * U_mid) = 1 := by
    have hcoe : ((U₃ * U_mid : (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
        ((mumfordIdeal45 a₃ b₃ * mumfordIdeal45 a' b₃ : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S45 K45F) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨⟨-b₃, 1⟩,
      fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0),
      ha'_def ▸ ce_red_prod_aux a₃ b₃ q' hq'_mul.symm⟩
  have hmn : ClassGroup.mk _ (U_mid * U_neg) = 1 := by
    have hcoe : ((U_mid * U_neg : (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
        ((mumfordIdeal45 a' b₃ * mumfordIdeal45 a' (-b₃) : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S45 K45F) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨⟨a', 0⟩,
      fun h0 => ha'_monic.ne_zero (congrArg QuadraticAlgebra.re h0),
      mumford_conj_aux a' b₃ ha'_dvd_b₃⟩
  rw [map_mul] at h3m hmn; change ClassGroup.mk _ U' = ClassGroup.mk _ U₃; rw [← hU_neg_eq]
  calc ClassGroup.mk _ U_neg
      = (ClassGroup.mk _ U₃ * ClassGroup.mk _ U_mid) * ClassGroup.mk _ U_neg := by rw [h3m, one_mul]
    _ = ClassGroup.mk _ U₃ * (ClassGroup.mk _ U_mid * ClassGroup.mk _ U_neg) := by rw [mul_assoc]
    _ = ClassGroup.mk _ U₃ := by rw [hmn, mul_one]

end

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
  let Φ : MumfordRed45 → J45 ℚ :=
    fun D => Additive.ofMul (ClassGroup.mk _ (mkMumUnit45 D.1.1 D.1.2 D.2.1 D.2.2.2.2))
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, hdeg₁, hbd₁, hdvd₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨ha₂, hdeg₂, hbd₂, hdvd₂⟩⟩ hEq
    dsimp only at ha₁ hdeg₁ hbd₁ hdvd₁ ha₂ hdeg₂ hbd₂ hdvd₂
    have ⟨h1, h2⟩ := ce_inj_aux ha₁ hdeg₁ hbd₁ hdvd₁ ha₂ hdeg₂ hbd₂ hdvd₂
      (Additive.ofMul.injective hEq)
    exact Subtype.ext (Prod.ext h1 h2)
  have hΦ_zero : ∀ h0 : IsMumfordRed45 cantorZero45.1 cantorZero45.2, Φ ⟨cantorZero45, h0⟩ = 0 :=
    fun h0 => congrArg Additive.ofMul <| by
      have hcoe : ((mkMumUnit45 cantorZero45.1 cantorZero45.2 h0.1 h0.2.2.2 :
          (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
          ((mumfordIdeal45 1 0 : Ideal (CoordRing45 ℚ)) : FractionalIdeal S45 K45F) := rfl
      rw [ClassGroup.mk_eq_one_of_coe_ideal hcoe]
      refine ⟨1, one_ne_zero, le_antisymm (by rw [Ideal.span_singleton_one]; exact le_top) ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact (show (1 : CoordRing45 ℚ) = ⟨1, 0⟩ from rfl) ▸ memA45 1 0
  have hΦ_pt : ∀ (u y : ℚ) (hy : y ^ 2 = (curvePoly45 ℚ).eval u)
      (hsmooth : 2 * y ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u ≠ 0)
      (hpt : IsMumfordRed45 (Polynomial.X - Polynomial.C u) (Polynomial.C y)),
      Φ ⟨(Polynomial.X - Polynomial.C u, Polynomial.C y), hpt⟩ = j45Point u y hy hsmooth :=
    fun u y hy hsmooth hpt => congrArg (fun U => Additive.ofMul (ClassGroup.mk _ U))
      (Units.ext rfl : mkMumUnit45 _ _ hpt.1 hpt.2.2.2 = j45PointUnit u y hy hsmooth)
  have hΦ_neg : ∀ D (hD : IsMumfordRed45 D.1 D.2)
      (hneg : IsMumfordRed45 (cantorNeg45 D).1 (cantorNeg45 D).2),
      Φ ⟨cantorNeg45 D, hneg⟩ = -Φ ⟨D, hD⟩ := by
    rintro ⟨a, b⟩ hD hneg; rw [eq_neg_iff_add_eq_zero]
    change Additive.ofMul (ClassGroup.mk _ (mkMumUnit45 a (-b) hneg.1 hneg.2.2.2) *
      ClassGroup.mk _ (mkMumUnit45 a b hD.1 hD.2.2.2)) = 0
    have hcoe : ((mkMumUnit45 a (-b) hneg.1 hneg.2.2.2 * mkMumUnit45 a b hD.1 hD.2.2.2 :
        (FractionalIdeal S45 K45F)ˣ) : FractionalIdeal S45 K45F) =
        ((mumfordIdeal45 a (-b) * mumfordIdeal45 a b : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S45 K45F) := by rw [Units.val_mul, FractionalIdeal.coeIdeal_mul]; rfl
    rw [← map_mul]; exact congrArg Additive.ofMul ((ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr
      ⟨⟨a, 0⟩, fun h0 => hD.1.ne_zero (congrArg QuadraticAlgebra.re h0),
        by rw [mul_comm]; exact mumford_conj_aux a b hD.2.2.2⟩)
  have hadd_all : ∀ D₁ D₂ (h₁ : IsMumfordRed45 D₁.1 D₁.2) (h₂ : IsMumfordRed45 D₂.1 D₂.2),
      ∃ hadd : IsMumfordRed45 (cantorAdd45 D₁ D₂).1 (cantorAdd45 D₁ D₂).2,
        Φ ⟨cantorAdd45 D₁ D₂, hadd⟩ = Φ ⟨D₁, h₁⟩ + Φ ⟨D₂, h₂⟩ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
    let d₁ := EuclideanDomain.gcd a₁ a₂
    let e₁ := EuclideanDomain.gcdA a₁ a₂; let e₂ := EuclideanDomain.gcdB a₁ a₂
    let d := EuclideanDomain.gcd d₁ (b₁ + b₂)
    let c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂); let c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
    let s₁ := c₁ * e₁; let s₂ := c₁ * e₂; let s₃ := c₂
    let q₃ := (a₁ * a₂) / (d * d); let a₃ := polyMonic45 q₃
    let raw := (s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d
    let b₃ := raw %ₘ a₃
    have hd_d1 := EuclideanDomain.gcd_dvd_left d₁ (b₁ + b₂)
    have hd_b12 := EuclideanDomain.gcd_dvd_right d₁ (b₁ + b₂)
    have hd_a1 := dvd_trans hd_d1 (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hd_a2 := dvd_trans hd_d1 (EuclideanDomain.gcd_dvd_right a₁ a₂)
    have hd_ne : d ≠ 0 := fun h0 => h₁.1.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_a1))
    have hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d := by
      have h1 := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
      have h2 := EuclideanDomain.gcd_eq_gcd_ab d₁ (b₁ + b₂)
      dsimp only [d, d₁, e₁, e₂, c₁, c₂, s₁, s₂, s₃] at h2 ⊢
      linear_combination -h2 - EuclideanDomain.gcdA (EuclideanDomain.gcd a₁ a₂) (b₁ + b₂) * h1
    have hq₃_mul : d * d * q₃ = a₁ * a₂ :=
      EuclideanDomain.mul_div_cancel' (mul_ne_zero hd_ne hd_ne) (mul_dvd_mul hd_a1 hd_a2)
    have hraw : d * raw = s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ) :=
      EuclideanDomain.mul_div_cancel' hd_ne <| dvd_add (dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a1 s₁) b₂)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_a2 s₂) b₁)) <|
        dvd_mul_of_dvd_right (by
          rw [show b₁ * b₂ + curvePoly45 ℚ = b₁ * (b₁ + b₂) + (curvePoly45 ℚ - b₁ ^ 2) by ring]
          exact dvd_add (dvd_mul_of_dvd_right hd_b12 b₁) (dvd_trans hd_a1 h₁.2.2.2)) s₃
    rcases ce_comp_step_aux a₁ b₁ a₂ b₂ d s₁ s₂ s₃ q₃ a₃ raw h₁ h₂ hd_a1 hd_a2 hd_b12
      hbez hq₃_mul rfl hraw with ⟨ha₃_monic, ha₃_le4, hb₃_deg, ha₃_dvd_b₃, hmk_comp⟩
    have hres : cantorAdd45 (a₁, b₁) (a₂, b₂) = if a₃.natDegree ≤ 2 then (a₃, b₃)
        else (polyMonic45 ((curvePoly45 ℚ - b₃ ^ 2) / a₃),
              (-b₃) %ₘ polyMonic45 ((curvePoly45 ℚ - b₃ ^ 2) / a₃)) := rfl
    rw [hres]; split_ifs with hle2
    · exact ⟨⟨ha₃_monic, hle2, hb₃_deg, ha₃_dvd_b₃⟩,
        congrArg Additive.ofMul (hmk_comp ha₃_monic ha₃_dvd_b₃ h₁ h₂)⟩
    · let q' := (curvePoly45 ℚ - b₃ ^ 2) / a₃
      rcases ce_red_step_aux a₃ b₃ q' (polyMonic45 q') ha₃_monic hle2 ha₃_le4 hb₃_deg
        (EuclideanDomain.mul_div_cancel' ha₃_monic.ne_zero ha₃_dvd_b₃) rfl with ⟨hred', hmk_red⟩
      exact ⟨hred', congrArg Additive.ofMul
        ((hmk_red hred'.1 hred'.2.2.2 ha₃_monic ha₃_dvd_b₃).trans
          (hmk_comp ha₃_monic ha₃_dvd_b₃ h₁ h₂))⟩
  exact ⟨Φ, hΦ_inj, hΦ_zero, hΦ_pt, isMumfordRed45_zero, fun _ => isMumfordRed45_neg,
    fun D₁ D₂ h₁ h₂ => (hadd_all D₁ D₂ h₁ h₂).1, hΦ_neg,
    fun D₁ D₂ h₁ h₂ _ => (hadd_all D₁ D₂ h₁ h₂).2⟩

end SingmastersConjecture
