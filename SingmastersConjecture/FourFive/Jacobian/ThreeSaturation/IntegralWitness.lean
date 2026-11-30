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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_saturation_integral_witness (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b)
    (a₀ b_A : Polynomial (ZLoc45 q))
    (ha : a₀.map (ZLoc45 q).subtype = a)
    (hb : b_A.map (ZLoc45 q).subtype = b) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) :=
by
  have ha₀_monic : a₀.Monic :=
    Polynomial.monic_of_injective Subtype.val_injective (by rw [ha]; exact hab.1)
  have ha₀_bar_monic : (a₀.map (redZLoc45 q)).Monic :=
    Polynomial.Monic.map (redZLoc45 q) ha₀_monic
  have ha₀_bar_ne : a₀.map (redZLoc45 q) ≠ 0 := ha₀_bar_monic.ne_zero
  refine ⟨ha₀_bar_ne, ?_⟩
  let F_A : Polynomial (ZLoc45 q) := curvePoly45 (ZLoc45 q)
  have hF_sub : F_A.map (ZLoc45 q).subtype = curvePoly45 ℚ := by
    simp [F_A, curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow]
  have hF_mod : F_A.map (redZLoc45 q) = curvePoly45 (ZMod q) := by
    simp [F_A, curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow]
  let q_A : Polynomial (ZLoc45 q) := (F_A - b_A ^ 2) /ₘ a₀
  let r_A : Polynomial (ZLoc45 q) := (F_A - b_A ^ 2) %ₘ a₀
  have hr_sub : r_A.map (ZLoc45 q).subtype = (curvePoly45 ℚ - b ^ 2) %ₘ a := by
    dsimp only [r_A]
    rw [Polynomial.map_modByMonic (ZLoc45 q).subtype ha₀_monic,
      Polynomial.map_sub, Polynomial.map_pow, hF_sub, hb, ha]
  have hr_mod0 : (curvePoly45 ℚ - b ^ 2) %ₘ a = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hab.1).mpr hab.2.2.2
  have hr_zero : r_A = 0 := by
    apply Polynomial.map_injective (ZLoc45 q).subtype Subtype.val_injective
    rw [hr_sub, hr_mod0, Polynomial.map_zero]
  have hF_eq : F_A - b_A ^ 2 = a₀ * q_A := by
    have hdiv := Polynomial.modByMonic_add_div (F_A - b_A ^ 2) a₀
    change r_A + a₀ * q_A = F_A - b_A ^ 2 at hdiv
    rw [hr_zero, zero_add] at hdiv
    exact hdiv.symm
  let Isat : Ideal (CoordRing45Loc q) := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b)
  let Ibarsat : Ideal (CoordRing45Loc q) :=
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))
  have ha₀_in_I : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈ Isat := by
    rw [Ideal.mem_comap]
    have hq : coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a, 0⟩ := by
      apply QuadraticAlgebra.ext
      · change a₀.map (ZLoc45 q).subtype = a
        exact ha
      · change (0 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype = 0
        simp
    rw [hq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have ha₀_in_Ibar : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈ Ibarsat := by
    rw [Ideal.mem_comap]
    have hq : coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a, 0⟩ := by
      apply QuadraticAlgebra.ext
      · change a₀.map (ZLoc45 q).subtype = a
        exact ha
      · change (0 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype = 0
        simp
    rw [hq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hmb_in_I : (⟨-b_A, 1⟩ : CoordRing45Loc q) ∈ Isat := by
    rw [Ideal.mem_comap]
    have hq : coordRing45LocToQ q ⟨-b_A, 1⟩ = ⟨-b, 1⟩ := by
      apply QuadraticAlgebra.ext
      · change (-b_A).map (ZLoc45 q).subtype = -b
        rw [Polynomial.map_neg, hb]
      · change (1 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype = 1
        simp
    rw [hq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hb_in_Ibar : (⟨b_A, 1⟩ : CoordRing45Loc q) ∈ Ibarsat := by
    rw [Ideal.mem_comap]
    have hq : coordRing45LocToQ q ⟨b_A, 1⟩ = ⟨-(-b), 1⟩ := by
      apply QuadraticAlgebra.ext
      · change b_A.map (ZLoc45 q).subtype = -(-b)
        rw [hb, neg_neg]
      · change (1 : Polynomial (ZLoc45 q)).map (ZLoc45 q).subtype = 1
        simp
    rw [hq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hprod1 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨a₀, 0⟩ ∈ Isat * Ibarsat :=
    Ideal.mul_mem_mul ha₀_in_I ha₀_in_Ibar
  have hprod2 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨q_A, 0⟩ ∈ Isat * Ibarsat := by
    have heq : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨q_A, 0⟩ = ⟨-b_A, 1⟩ * ⟨b_A, 1⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one]
        change a₀ * q_A = (-b_A) * b_A + F_A
        rw [← hF_eq]
        ring
      · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero]
        ring
    rw [heq]
    exact Ideal.mul_mem_mul hmb_in_I hb_in_Ibar
  have hprod3 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨2 * b_A, 0⟩ ∈ Isat * Ibarsat := by
    have heq : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨2 * b_A, 0⟩ =
        ⟨a₀, 0⟩ * ⟨b_A, 1⟩ - ⟨-b_A, 1⟩ * ⟨a₀, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, zero_mul,
          add_zero]
        ring
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
          mul_one, one_mul, add_zero]
        ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul ha₀_in_I hb_in_Ibar)
      (Ideal.mul_mem_mul hmb_in_I ha₀_in_Ibar)
  let a_bar : Polynomial (ZMod q) := a₀.map (redZLoc45 q)
  let b_bar : Polynomial (ZMod q) := b_A.map (redZLoc45 q)
  let q_bar : Polynomial (ZMod q) := q_A.map (redZLoc45 q)
  have hF_bar : a_bar * q_bar + b_bar ^ 2 = 5 * polyF45 (ZMod q) := by
    have hmap := congrArg (Polynomial.map (redZLoc45 q)) hF_eq
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hF_mod] at hmap
    change curvePoly45 (ZMod q) - b_bar ^ 2 = a_bar * q_bar at hmap
    change a_bar * q_bar + b_bar ^ 2 = curvePoly45 (ZMod q)
    rw [← hmap]
    ring
  let J : Ideal (Polynomial (ZMod q)) := Ideal.span {a_bar, q_bar, 2 * b_bar}
  let g : Polynomial (ZMod q) := Submodule.IsPrincipal.generator J
  have hJ_gen : Ideal.span {g} = J :=
    Submodule.IsPrincipal.span_singleton_generator J
  have hg_dvd_a : g ∣ a_bar := by
    rw [← Ideal.mem_span_singleton, hJ_gen]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hg_dvd_q : g ∣ q_bar := by
    rw [← Ideal.mem_span_singleton, hJ_gen]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hg_dvd_2b : g ∣ 2 * b_bar := by
    rw [← Ideal.mem_span_singleton, hJ_gen]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton
        _)))
  have h2inv : Polynomial.C (2 : ZMod q)⁻¹ * (2 : Polynomial (ZMod q)) = 1 := by
    rw [← map_ofNat (Polynomial.C : ZMod q →+* Polynomial (ZMod q)) 2,
      ← Polynomial.C_mul, inv_mul_cancel₀ h2, Polynomial.C_1]
  have hg_dvd_b : g ∣ b_bar := by
    rcases hg_dvd_2b with ⟨r, hr⟩
    refine ⟨Polynomial.C (2 : ZMod q)⁻¹ * r, ?_⟩
    calc
      b_bar = Polynomial.C (2 : ZMod q)⁻¹ * 2 * b_bar := by rw [h2inv, one_mul]
      _ = Polynomial.C (2 : ZMod q)⁻¹ * (2 * b_bar) := by ring
      _ = Polynomial.C (2 : ZMod q)⁻¹ * (g * r) := by rw [hr]
      _ = g * (Polynomial.C (2 : ZMod q)⁻¹ * r) := by ring
  have hg_dvd_5F : g * g ∣ 5 * polyF45 (ZMod q) := by
    rw [← hF_bar]
    exact dvd_add (mul_dvd_mul hg_dvd_a hg_dvd_q)
      (by rw [sq]; exact mul_dvd_mul hg_dvd_b hg_dvd_b)
  have h5ne : (5 : ZMod q) ≠ 0 := Fact.out
  have h5inv : Polynomial.C (5 : ZMod q)⁻¹ * (5 : Polynomial (ZMod q)) = 1 := by
    rw [← map_ofNat (Polynomial.C : ZMod q →+* Polynomial (ZMod q)) 5,
      ← Polynomial.C_mul, inv_mul_cancel₀ h5ne, Polynomial.C_1]
  have hg_dvd_F : g * g ∣ polyF45 (ZMod q) := by
    rcases hg_dvd_5F with ⟨s, hs⟩
    refine ⟨Polynomial.C (5 : ZMod q)⁻¹ * s, ?_⟩
    calc
      polyF45 (ZMod q) = Polynomial.C (5 : ZMod q)⁻¹ * 5 * polyF45 (ZMod q) := by
        rw [h5inv, one_mul]
      _ = Polynomial.C (5 : ZMod q)⁻¹ * (5 * polyF45 (ZMod q)) := by ring
      _ = Polynomial.C (5 : ZMod q)⁻¹ * (g * g * s) := by rw [hs]
      _ = g * g * (Polynomial.C (5 : ZMod q)⁻¹ * s) := by ring
  have hg_unit : IsUnit g := hsf g hg_dvd_F
  have hJ_top : J = ⊤ := by
    rw [← hJ_gen]
    exact Ideal.span_singleton_eq_top.mpr hg_unit
  have h1_in_J : (1 : Polynomial (ZMod q)) ∈
      Submodule.span (Polynomial (ZMod q)) (insert a_bar {q_bar, 2 * b_bar}) := by
    change (1 : Polynomial (ZMod q)) ∈ J
    rw [hJ_top]
    trivial
  rw [Submodule.mem_span_insert] at h1_in_J
  rcases h1_in_J with ⟨u_bar, z, hz_span, h1_eq⟩
  change z ∈ Ideal.span {q_bar, 2 * b_bar} at hz_span
  rw [Ideal.mem_span_pair] at hz_span
  rcases hz_span with ⟨v_bar, w_bar, hz_eq⟩
  have hbez : u_bar * a_bar + v_bar * q_bar + w_bar * (2 * b_bar) = 1 := by
    rw [smul_eq_mul, ← hz_eq] at h1_eq
    linear_combination -h1_eq
  have hred_surj : Function.Surjective (redZLoc45 q) := by
    intro y
    exact ⟨(y.val : ZLoc45 q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  obtain ⟨u_A, hu_A⟩ := Polynomial.map_surjective (redZLoc45 q) hred_surj u_bar
  obtain ⟨v_A, hv_A⟩ := Polynomial.map_surjective (redZLoc45 q) hred_surj v_bar
  obtain ⟨w_A, hw_A⟩ := Polynomial.map_surjective (redZLoc45 q) hred_surj w_bar
  let u : CoordRing45Loc q :=
    ⟨u_A, 0⟩ * ⟨a₀, 0⟩ + ⟨v_A, 0⟩ * ⟨q_A, 0⟩ + ⟨w_A, 0⟩ * ⟨2 * b_A, 0⟩
  have hmod_mk : ∀ p : Polynomial (ZLoc45 q),
      coordRing45LocToMod q ⟨p, 0⟩ = ⟨p.map (redZLoc45 q), 0⟩ := by
    intro p
    apply QuadraticAlgebra.ext <;> simp [coordRing45LocToMod]
  refine ⟨u, ?_, ?_⟩
  · dsimp only [u]
    rw [map_add, map_add, map_mul, map_mul, map_mul,
      hmod_mk, hmod_mk, hmod_mk, hmod_mk, hmod_mk, hmod_mk]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero,
        add_zero, QuadraticAlgebra.re_one]
      have h2b_map : (2 * b_A).map (redZLoc45 q) = 2 * b_bar := by
        simp [b_bar, Polynomial.map_mul]
      change u_A.map (redZLoc45 q) * a_bar + v_A.map (redZLoc45 q) * q_bar +
        w_A.map (redZLoc45 q) * (2 * b_A).map (redZLoc45 q) = 1
      rw [hu_A, hv_A, hw_A, h2b_map]
      exact hbez
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
        add_zero, QuadraticAlgebra.im_one]
  · have hmul_eq : (⟨a₀, 0⟩ : CoordRing45Loc q) * u =
        ⟨u_A, 0⟩ * (⟨a₀, 0⟩ * ⟨a₀, 0⟩) +
        ⟨v_A, 0⟩ * (⟨a₀, 0⟩ * ⟨q_A, 0⟩) +
        ⟨w_A, 0⟩ * (⟨a₀, 0⟩ * ⟨2 * b_A, 0⟩) := by
      dsimp only [u]
      ring
    rw [hmul_eq]
    exact Ideal.add_mem _
      (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hprod1)
        (Ideal.mul_mem_left _ _ hprod2))
      (Ideal.mul_mem_left _ _ hprod3)

end SingmastersConjecture
