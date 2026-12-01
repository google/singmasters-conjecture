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
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.LocHelpers
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.Case4

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Colon-ideal saturation over CoordRing45Loc q uses several algebraic steps.
theorem j45_saturation_colon_reduction (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (a b : Polynomial ℚ) (hIIbar_a : j45MumfordIdeal a b * j45MumfordIdeal a (-b) =
      Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ)})
    (a₀ : Polynomial (ZLoc45 q)) (ha₀_nz : a₀.map (redZLoc45 q) ≠ 0)
    (ha₀_eq : ∃ k : ℕ, a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * a)
    (hu : ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))) :
    Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
    Ideal.span {⟨a₀, 0⟩} := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  let ι_Q := coordRing45LocToQ q
  let π_q := coordRing45LocToMod q
  let I := j45MumfordIdeal a b
  let Ibar := j45MumfordIdeal a (-b)
  let Isat := Ideal.comap ι_Q I
  let Ibarsat := Ideal.comap ι_Q Ibar
  have hIIbar : I * Ibar = Ideal.span {ι_Q ⟨a₀, 0⟩} := by
    rw [hIIbar_a]; rcases ha₀_eq with ⟨k, hk⟩
    have hι : ι_Q ⟨a₀, 0⟩ = ⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ :=
      QuadraticAlgebra.ext hk (by simp [ι_Q, coordRing45LocToQ])
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · refine ⟨⟨Polynomial.C (((q : ℚ) ^ k)⁻¹), 0⟩, ?_⟩
      rw [hι]; apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero k hq_ne),
          Polynomial.C_1, one_mul]
      · simp
    · refine ⟨⟨Polynomial.C ((q : ℚ) ^ k), 0⟩, ?_⟩
      rw [hι]; apply QuadraticAlgebra.ext
      · simp; ring
      · simp
  have hle : Isat * Ibarsat ≤ Ideal.span {(⟨a₀, 0⟩ : CoordRing45Loc q)} := by
    have ha₀_mod : π_q ⟨a₀, 0⟩ ≠ 0 := fun h0 => ha₀_nz (congrArg QuadraticAlgebra.re h0)
    rw [← loc_prin_sat q ha₀_mod]
    exact Ideal.le_comap_map.trans (Ideal.comap_mono <| by
      rw [← hIIbar, Ideal.map_mul]; exact Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le)
  have hclear_prod : ∀ w ∈ I * Ibar, ∃ (N : ℕ) (wA : CoordRing45Loc q),
      wA ∈ Isat * Ibarsat ∧ (q : CoordRing45 ℚ) ^ N * w = ι_Q wA := fun w hw =>
    Submodule.mul_induction_on hw
      (fun x hx y hy => by
        rcases loc_clear_q q x with ⟨m₁, xA, hxA⟩
        rcases loc_clear_q q y with ⟨m₂, yA, hyA⟩
        refine ⟨m₁ + m₂, xA * yA, Ideal.mul_mem_mul
          (by rw [Ideal.mem_comap, ← hxA]; exact I.mul_mem_left _ hx)
          (by rw [Ideal.mem_comap, ← hyA]; exact Ibar.mul_mem_left _ hy), ?_⟩
        rw [pow_add, map_mul, ← hxA, ← hyA]; ring)
      (fun x y ⟨N₁, xA, hx_in, hx_eq⟩ ⟨N₂, yA, hy_in, hy_eq⟩ => by
        set N := max N₁ N₂
        refine ⟨N, (q : CoordRing45Loc q) ^ (N - N₁) * xA + (q : CoordRing45Loc q) ^ (N - N₂) * yA,
          Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx_in) (Ideal.mul_mem_left _ _ hy_in), ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hx_eq, ← hy_eq,
          ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left N₁ N₂),
          ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right N₁ N₂), mul_add])
  rcases hclear_prod (ι_Q ⟨a₀, 0⟩) (hIIbar ▸ Ideal.subset_span rfl) with ⟨N, wA, hw_mem, hw_eq⟩
  have hqN_a₀ : (q : CoordRing45Loc q) ^ N * ⟨a₀, 0⟩ ∈ Isat * Ibarsat := by
    have heq : (q : CoordRing45Loc q) ^ N * ⟨a₀, 0⟩ = wA :=
      locToQ_inj q (by rw [map_mul, map_pow, map_natCast, hw_eq])
    rwa [heq]
  have hge : Ideal.span {(⟨a₀, 0⟩ : CoordRing45Loc q)} ≤ Isat * Ibarsat := by
    rw [Ideal.span_singleton_le_iff_mem]
    rcases hu with ⟨u, hu_mod, hu_mem⟩
    rcases loc_red_eq_zero (by rw [map_sub, map_one, hu_mod, sub_self] : π_q (1 - u) = 0) with
      ⟨h, hh⟩
    let S : CoordRing45Loc q := ∑ j ∈ Finset.range N, ((q : CoordRing45Loc q) * h) ^ j
    have hgeom : S * ((q : CoordRing45Loc q) * h - 1) = ((q : CoordRing45Loc q) * h) ^ N - 1 :=
      geom_sum_mul _ N
    have h1 : (1 : CoordRing45Loc q) = u * S + (q : CoordRing45Loc q) ^ N * h ^ N := by
      have hsub : (q : CoordRing45Loc q) * h - 1 = -u := by linear_combination -hh
      rw [hsub, mul_pow] at hgeom; linear_combination hgeom
    have ha₀_comb : (⟨a₀, 0⟩ : CoordRing45Loc q) =
        (⟨a₀, 0⟩ * u) * S + ((q : CoordRing45Loc q) ^ N * ⟨a₀, 0⟩) * h ^ N := by
      linear_combination (⟨a₀, 0⟩ : CoordRing45Loc q) * h1
    rw [ha₀_comb]
    exact Ideal.add_mem _ (Ideal.mul_mem_right S _ hu_mem) (Ideal.mul_mem_right (h ^ N) _ hqN_a₀)
  exact le_antisymm hle hge

set_option maxHeartbeats 1000000 in
-- Integral-case Bezout lift witness over ZLoc45 q needs extra algebraic heartbeats.
theorem j45_saturation_integral_witness (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b)
    (a₀ b_A : Polynomial (ZLoc45 q))
    (ha : a₀.map (ZLoc45 q).subtype = a) (hb : b_A.map (ZLoc45 q).subtype = b) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
  have ha₀_monic : a₀.Monic :=
    Polynomial.monic_of_injective Subtype.val_injective (ha.symm ▸ hab.1)
  refine ⟨(ha₀_monic.map (redZLoc45 q)).ne_zero, ?_⟩
  let F_A := curvePoly45 (ZLoc45 q)
  have hF_sub : F_A.map (ZLoc45 q).subtype = curvePoly45 ℚ := by simp [F_A, curvePoly45, polyF45]
  have hF_mod : F_A.map (redZLoc45 q) = curvePoly45 (ZMod q) := by simp [F_A, curvePoly45, polyF45]
  let q_A := (F_A - b_A ^ 2) /ₘ a₀
  have hr0 : (F_A - b_A ^ 2) %ₘ a₀ = 0 :=
    Polynomial.map_injective (ZLoc45 q).subtype Subtype.val_injective <| by
      rw [Polynomial.map_modByMonic _ ha₀_monic, Polynomial.map_sub, Polynomial.map_pow,
        hF_sub, hb, ha, Polynomial.map_zero, Polynomial.modByMonic_eq_zero_iff_dvd hab.1]
      exact hab.2.2.2
  have hF_eq : F_A - b_A ^ 2 = a₀ * q_A := by
    have h := Polynomial.modByMonic_add_div (F_A - b_A ^ 2) a₀
    rw [hr0, zero_add] at h; exact h.symm
  set Isat := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b)
  set Ibarsat := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))
  have ha₀_in : ∀ b' : Polynomial ℚ, (⟨a₀, 0⟩ : CoordRing45Loc q) ∈
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b') := fun _ => by
    rw [Ideal.mem_comap, show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a, 0⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, ha]]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hmb_in : (⟨-b_A, 1⟩ : CoordRing45Loc q) ∈ Isat := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q ⟨-b_A, 1⟩ = ⟨-b, 1⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, hb]]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hb_in : (⟨b_A, 1⟩ : CoordRing45Loc q) ∈ Ibarsat := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q ⟨b_A, 1⟩ = ⟨-(-b), 1⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, hb]]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hprod1 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨a₀, 0⟩ ∈ Isat * Ibarsat :=
    Ideal.mul_mem_mul (ha₀_in b) (ha₀_in (-b))
  have hprod2 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨q_A, 0⟩ ∈ Isat * Ibarsat := by
    rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨q_A, 0⟩ = ⟨-b_A, 1⟩ * ⟨b_A, 1⟩ by
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_one]
        change a₀ * q_A = (-b_A) * b_A + F_A; linear_combination -hF_eq
      · simp]
    exact Ideal.mul_mem_mul hmb_in hb_in
  have hprod3 : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨2 * b_A, 0⟩ ∈ Isat * Ibarsat := by
    rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨2 * b_A, 0⟩ =
        ⟨a₀, 0⟩ * ⟨b_A, 1⟩ - ⟨-b_A, 1⟩ * ⟨a₀, 0⟩ by
      apply QuadraticAlgebra.ext
      · simp; ring
      · simp]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul (ha₀_in b) hb_in)
      (Ideal.mul_mem_mul hmb_in (ha₀_in (-b)))
  let a_bar := a₀.map (redZLoc45 q); let b_bar := b_A.map (redZLoc45 q)
  let q_bar := q_A.map (redZLoc45 q)
  have hF_bar : a_bar * q_bar + b_bar ^ 2 = 5 * polyF45 (ZMod q) := by
    have h := congrArg (Polynomial.map (redZLoc45 q)) hF_eq
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, hF_mod] at h
    change curvePoly45 (ZMod q) - b_bar ^ 2 = a_bar * q_bar at h
    change a_bar * q_bar + b_bar ^ 2 = curvePoly45 (ZMod q); linear_combination -h
  let J : Ideal (Polynomial (ZMod q)) := Ideal.span {a_bar, q_bar, 2 * b_bar}
  let g := Submodule.IsPrincipal.generator J
  have hJ : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hga : g ∣ a_bar := Ideal.mem_span_singleton.mp (hJ ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hgq : g ∣ q_bar := Ideal.mem_span_singleton.mp
    (hJ ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hg2b : g ∣ 2 * b_bar := Ideal.mem_span_singleton.mp
    (hJ ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hgb : g ∣ b_bar := by
    rcases hg2b with ⟨r, hr⟩
    refine ⟨Polynomial.C (2 : ZMod q)⁻¹ * r, ?_⟩
    have hinv : Polynomial.C (2 : ZMod q)⁻¹ * (2 : Polynomial (ZMod q)) = 1 := by
      rw [show (2 : Polynomial (ZMod q)) = Polynomial.C 2 from rfl, ← Polynomial.C_mul,
        inv_mul_cancel₀ h2, Polynomial.C_1]
    linear_combination -b_bar * hinv + Polynomial.C (2 : ZMod q)⁻¹ * hr
  have hgF : g * g ∣ polyF45 (ZMod q) := by
    rcases (hF_bar ▸ dvd_add (mul_dvd_mul hga hgq)
      (by rw [sq]; exact mul_dvd_mul hgb hgb) : g * g ∣ 5 * polyF45 (ZMod q)) with ⟨s, hs⟩
    refine ⟨Polynomial.C (5 : ZMod q)⁻¹ * s, ?_⟩
    have hinv : Polynomial.C (5 : ZMod q)⁻¹ * (5 : Polynomial (ZMod q)) = 1 := by
      rw [show (5 : Polynomial (ZMod q)) = Polynomial.C 5 from rfl, ← Polynomial.C_mul,
        inv_mul_cancel₀ (Fact.out : (5 : ZMod q) ≠ 0), Polynomial.C_1]
    linear_combination -polyF45 (ZMod q) * hinv + Polynomial.C (5 : ZMod q)⁻¹ * hs
  have h1_in : (1 : Polynomial (ZMod q)) ∈ J := by
    rw [← hJ, Ideal.span_singleton_eq_top.mpr (hsf g hgF)]; trivial
  rcases Submodule.mem_span_insert.mp h1_in with ⟨u_bar, z, hz, h1eq⟩
  rcases Ideal.mem_span_pair.mp (hz : z ∈ Ideal.span {q_bar, 2 * b_bar}) with ⟨v_bar, w_bar, hvw⟩
  have hbez : u_bar * a_bar + v_bar * q_bar + w_bar * (2 * b_bar) = 1 := by
    rw [smul_eq_mul, ← hvw] at h1eq; linear_combination -h1eq
  obtain ⟨u_A, hu_A⟩ := Polynomial.map_surjective _ (redZLoc45_surj q) u_bar
  obtain ⟨v_A, hv_A⟩ := Polynomial.map_surjective _ (redZLoc45_surj q) v_bar
  obtain ⟨w_A, hw_A⟩ := Polynomial.map_surjective _ (redZLoc45_surj q) w_bar
  let u : CoordRing45Loc q := ⟨u_A * a₀ + v_A * q_A + w_A * (2 * b_A), 0⟩
  refine ⟨u, ?_, ?_⟩
  · apply QuadraticAlgebra.ext
    · change (u_A * a₀ + v_A * q_A + w_A * (2 * b_A)).map (redZLoc45 q) = 1
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, hu_A, hv_A, hw_A]
      exact hbez
    · simp [coordRing45LocToMod, u, QuadraticAlgebra.im_one]
  · rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * u = ⟨u_A, 0⟩ * (⟨a₀, 0⟩ * ⟨a₀, 0⟩) +
        ⟨v_A, 0⟩ * (⟨a₀, 0⟩ * ⟨q_A, 0⟩) + ⟨w_A, 0⟩ * (⟨a₀, 0⟩ * ⟨2 * b_A, 0⟩) by
      apply QuadraticAlgebra.ext
      · simp [u]; ring
      · simp [u]]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hprod1)
      (Ideal.mul_mem_left _ _ hprod2)) (Ideal.mul_mem_left _ _ hprod3)

set_option maxHeartbeats 1000000 in
-- Case 2 (integral a, non-integral b) saturation witness needs extra heartbeats.
theorem j45_saturation_case2_witness (q : ℕ) [Fact q.Prime]
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (a₀ : Polynomial (ZLoc45 q)) (ha : a₀.map (ZLoc45 q).subtype = a)
    (hb_nint : b.coeff 1 ∉ ZLoc45 q ∨ b.coeff 0 ∉ ZLoc45 q) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
  have ha₀_monic : a₀.Monic :=
    Polynomial.monic_of_injective Subtype.val_injective (ha.symm ▸ hab.1)
  let a₀_bar := a₀.map (redZLoc45 q)
  have ha₀_bar_ne : a₀_bar ≠ 0 := (ha₀_monic.map (redZLoc45 q)).ne_zero
  have ha₀_bar_deg : a₀_bar.natDegree = 2 := by
    rw [ha₀_monic.natDegree_map,
      ← Polynomial.natDegree_map_eq_of_injective (f := (ZLoc45 q).subtype) Subtype.val_injective,
      ha, hdeg]
  set b₁ := b.coeff 1; set b₀ := b.coeff 0
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := ts_poly_deg_lt2_eq <| by
    have hda : a.degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
    exact hda ▸ hab.2.2.1
  set t₁ := b₁.den.factorization q; set t₀ := b₀.den.factorization q; set t := max t₁ t₀
  have ht_pos : 1 ≤ t := hb_nint.elim
    (fun h => le_trans (zloc_pow_mul_red_ne_zero b₁ h).1 (le_max_left _ _))
    (fun h => le_trans (zloc_pow_mul_red_ne_zero b₀ h).1 (le_max_right _ _))
  let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ t * b₁, zloc_pow_mul_mem b₁ t (le_max_left _ _)⟩
  let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ t * b₀, zloc_pow_mul_mem b₀ t (le_max_right _ _)⟩
  have hc_nz : redZLoc45 q c₁ ≠ 0 ∨ redZLoc45 q c₀ ≠ 0 := by
    rcases le_total t₀ t₁ with hle | hle
    · have ht1 : t = t₁ := max_eq_left hle
      have hni : b₁ ∉ ZLoc45 q := fun h => by
        have := Nat.factorization_eq_zero_of_not_dvd h; omega
      have hne := (zloc_pow_mul_red_ne_zero b₁ hni).2 (zloc_pow_mul_mem b₁ t₁ le_rfl)
      exact Or.inl <| by convert hne using 2; exact Subtype.ext (by dsimp [c₁]; rw [ht1])
    · have ht0 : t = t₀ := max_eq_right hle
      have hni : b₀ ∉ ZLoc45 q := fun h => by
        have := Nat.factorization_eq_zero_of_not_dvd h; omega
      have hne := (zloc_pow_mul_red_ne_zero b₀ hni).2 (zloc_pow_mul_mem b₀ t₀ le_rfl)
      exact Or.inr <| by convert hne using 2; exact Subtype.ext (by dsimp [c₀]; rw [ht0])
  let b_A : Polynomial (ZLoc45 q) := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hbA_Q : b_A.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ t) * b := by
    rw [hb_eq]; simp only [b_A, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Subring.coe_subtype, c₁, c₀, Polynomial.C_mul]; ring
  let b_bar := b_A.map (redZLoc45 q)
  have hb_bar_eq : b_bar = Polynomial.C (redZLoc45 q c₁) * Polynomial.X +
      Polynomial.C (redZLoc45 q c₀) := by simp [b_bar, b_A]
  have hb_bar_ne : b_bar ≠ 0 := fun h0 => hc_nz.elim
    (fun h1 => h1 <| by
      simpa [hb_bar_eq] using congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) h0)
    (fun h0' => h0' <| by
      simpa [hb_bar_eq] using congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) h0)
  have hb_bar_deg : b_bar.natDegree ≤ 1 := by
    rw [hb_bar_eq]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  let qt : ZLoc45 q := (q : ZLoc45 q) ^ t
  let P := Polynomial.C (qt ^ 2) * curvePoly45 (ZLoc45 q) - b_A ^ 2
  let Q₀ := P /ₘ a₀
  have hP_map : P.map (ZLoc45 q).subtype =
      Polynomial.C (((q : ℚ) ^ t) ^ 2) * (curvePoly45 ℚ - b ^ 2) := by
    have hF : (curvePoly45 (ZLoc45 q)).map (ZLoc45 q).subtype = curvePoly45 ℚ := by
      simp [curvePoly45, polyF45]
    simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      map_pow, hF, hbA_Q, qt, Subring.coe_subtype, Subring.coe_natCast]; ring
  have hr0 : P %ₘ a₀ = 0 := Polynomial.map_injective (ZLoc45 q).subtype Subtype.val_injective <| by
    rw [Polynomial.map_modByMonic _ ha₀_monic, ha, hP_map, Polynomial.map_zero,
      Polynomial.modByMonic_eq_zero_iff_dvd hab.1]
    exact dvd_mul_of_dvd_right hab.2.2.2 _
  have haQ : a₀ * Q₀ = P := by
    have h := Polynomial.modByMonic_add_div P a₀; rw [hr0, zero_add] at h; exact h
  let w : CoordRing45Loc q := ⟨-b_A, Polynomial.C qt⟩
  let wbar : CoordRing45Loc q := ⟨b_A, Polynomial.C qt⟩
  have hw_mem : w ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q w = ⟨Polynomial.C ((q : ℚ) ^ t), 0⟩ * ⟨-b, 1⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, w, hbA_Q, qt]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hwbar_mem : wbar ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
    rw [Ideal.mem_comap, show coordRing45LocToQ q wbar =
        ⟨Polynomial.C ((q : ℚ) ^ t), 0⟩ * ⟨-(-b), 1⟩ by
      apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, wbar, hbA_Q, qt]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have haQ_mem : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨Q₀, 0⟩ ∈
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) := by
    rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨Q₀, 0⟩ = w * wbar by
      apply QuadraticAlgebra.ext
      · simp only [w, wbar, QuadraticAlgebra.re_mul, mul_zero, add_zero, haQ, P, sq,
          Polynomial.C_mul]
        ring
      · simp [w, wbar]; ring]
    exact Ideal.mul_mem_mul hw_mem hwbar_mem
  have hqt2 : redZLoc45 q (qt ^ 2) = 0 := by
    simp [qt, zero_pow (by omega : t ≠ 0)]
  let Q₀_bar := Q₀.map (redZLoc45 q)
  have hbar : a₀_bar * Q₀_bar = -(b_bar ^ 2) := by
    have h := congrArg (Polynomial.map (redZLoc45 q)) haQ
    simp only [P, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
      hqt2, Polynomial.C_0, zero_mul, zero_sub] at h
    exact h
  have hQ₀_ne : Q₀_bar ≠ 0 := fun h0 =>
    neg_ne_zero.mpr (pow_ne_zero 2 hb_bar_ne) (by rw [← hbar, h0, mul_zero])
  have hQ₀_deg : Q₀_bar.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hbar
    rw [Polynomial.natDegree_mul ha₀_bar_ne hQ₀_ne, ha₀_bar_deg,
      Polynomial.natDegree_neg, Polynomial.natDegree_pow] at h; omega
  set lam := Q₀_bar.coeff 0
  have hQ₀_C : Q₀_bar = Polynomial.C lam := Polynomial.eq_C_of_natDegree_eq_zero hQ₀_deg
  have hlam_ne : lam ≠ 0 := fun h0 => hQ₀_ne (by rw [hQ₀_C, h0, map_zero])
  obtain ⟨η, hη⟩ := redZLoc45_surj q lam⁻¹
  refine ⟨ha₀_bar_ne, ⟨Polynomial.C η * Q₀, 0⟩, ?_, ?_⟩
  · apply QuadraticAlgebra.ext
    · change (Polynomial.C η * Q₀).map (redZLoc45 q) = 1
      rw [Polynomial.map_mul, Polynomial.map_C, hη, show Q₀.map (redZLoc45 q) = Q₀_bar from rfl,
        hQ₀_C, ← Polynomial.C_mul, inv_mul_cancel₀ hlam_ne, Polynomial.C_1]
    · simp [coordRing45LocToMod, QuadraticAlgebra.im_one]
  · rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨Polynomial.C η * Q₀, 0⟩ =
        ⟨Polynomial.C η, 0⟩ * (⟨a₀, 0⟩ * ⟨Q₀, 0⟩) by
      apply QuadraticAlgebra.ext
      · simp; ring
      · simp]
    exact Ideal.mul_mem_left _ _ haQ_mem

set_option maxHeartbeats 1000000 in
-- Case-splitting across degree 0, 1, 2 Mumford ideals needs extra heartbeats.
theorem j45_mumford_q_saturation (h_mumQ : J45MumfordRep ℚ)
    (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) :
    ∃ a₀ : Polynomial (ZLoc45 q),
      a₀.map (redZLoc45 q) ≠ 0 ∧
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
      Ideal.span {⟨a₀, 0⟩} := by
  have hIIbar : j45MumfordIdeal a b * j45MumfordIdeal a (-b) = Ideal.span {⟨a, 0⟩} :=
    h_mumQ.2.2.1 a b hab.1 hab.2.2.2
  have hcase3 : ∀ (k : ℕ) (a₀ : Polynomial (ZLoc45 q)),
      a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * a →
      ∀ (lam : ZMod q), lam ≠ 0 → a₀.map (redZLoc45 q) = Polynomial.C lam →
      ∃ a₀' : Polynomial (ZLoc45 q), a₀'.map (redZLoc45 q) ≠ 0 ∧
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) = Ideal.span {⟨a₀', 0⟩} := by
    intro k a₀ ha₀_eq lam hlam ha₀_bar
    have ha₀_nz : a₀.map (redZLoc45 q) ≠ 0 := by rw [ha₀_bar]; exact Polynomial.C_ne_zero.mpr hlam
    obtain ⟨η, hη⟩ := redZLoc45_surj q lam⁻¹
    have ha₀_in : ∀ b' : Polynomial ℚ, (⟨a₀, 0⟩ : CoordRing45Loc q) ∈
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b') := fun _ => by
      rw [Ideal.mem_comap, show coordRing45LocToQ q ⟨a₀, 0⟩ =
          ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ by
        apply QuadraticAlgebra.ext <;> simp [coordRing45LocToQ, ha₀_eq]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    refine ⟨a₀, ha₀_nz, j45_saturation_colon_reduction q a b hIIbar a₀ ha₀_nz ⟨k, ha₀_eq⟩
      ⟨⟨Polynomial.C η * a₀, 0⟩, ?_, ?_⟩⟩
    · apply QuadraticAlgebra.ext
      · change (Polynomial.C η * a₀).map (redZLoc45 q) = 1
        rw [Polynomial.map_mul, Polynomial.map_C, hη, ha₀_bar, ← Polynomial.C_mul,
          inv_mul_cancel₀ hlam, Polynomial.C_1]
      · simp [coordRing45LocToMod, QuadraticAlgebra.im_one]
    · rw [show (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨Polynomial.C η * a₀, 0⟩ =
          ⟨Polynomial.C η, 0⟩ * (⟨a₀, 0⟩ * ⟨a₀, 0⟩) by
        apply QuadraticAlgebra.ext
        · simp; ring
        · simp]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (ha₀_in b) (ha₀_in (-b)))
  have hdeg_cases : a.natDegree = 0 ∨ a.natDegree = 1 ∨ a.natDegree = 2 := by
    have := hab.2.1; omega
  rcases hdeg_cases with ha0 | ha1 | ha2
  · have ha1' : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hab.1 ha0
    exact hcase3 0 1 (by simp [ha1']) 1 one_ne_zero (by simp)
  · set u_rt := -a.coeff 0; set y₀ := b.coeff 0
    have ha_eq : a = Polynomial.X - Polynomial.C u_rt := poly_deg1_eq hab.1 ha1
    have hb_eq : b = Polynomial.C y₀ := ts_poly_deg_lt1_eq <| by
      have hda : a.degree = (1 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, ha1]; rfl
      exact hda ▸ hab.2.2.1
    by_cases hu : u_rt ∈ ZLoc45 q
    · have hy_sq : y₀ ^ 2 = (curvePoly45 ℚ).eval u_rt := by
        have h := Polynomial.dvd_iff_isRoot.mp (ha_eq ▸ hb_eq ▸ hab.2.2.2)
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_C] at h
        linarith
      have hev_mem : (curvePoly45 ℚ).eval u_rt ∈ ZLoc45 q := by
        simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
        exact (ZLoc45 q).mul_mem (natCast_mem _ 5) ((ZLoc45 q).add_mem ((ZLoc45 q).add_mem
          ((ZLoc45 q).sub_mem ((ZLoc45 q).pow_mem hu 5)
            ((ZLoc45 q).mul_mem (natCast_mem _ 5) ((ZLoc45 q).pow_mem hu 3)))
          ((ZLoc45 q).mul_mem (natCast_mem _ 4) hu)) (natCast_mem _ 5))
      have hy : y₀ ∈ ZLoc45 q := zloc_quad_integral (β₁ := 0) (β₀ := -⟨_, hev_mem⟩) <| by
        simp; linarith [hy_sq]
      let a₀ := Polynomial.X - Polynomial.C (⟨u_rt, hu⟩ : ZLoc45 q)
      have ha₀ : a₀.map (ZLoc45 q).subtype = a := by rw [ha_eq]; simp [a₀]
      have ⟨hnz, hwu⟩ := j45_saturation_integral_witness q h2 hsf a b hab a₀
        (Polynomial.C ⟨y₀, hy⟩) ha₀ (by rw [hb_eq]; simp)
      exact ⟨a₀, hnz, j45_saturation_colon_reduction q a b hIIbar a₀ hnz
        ⟨0, by simpa using ha₀⟩ hwu⟩
    · set k := u_rt.den.factorization q
      have hk := zloc_pow_mul_red_ne_zero u_rt hu
      let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k * u_rt, zloc_pow_mul_mem u_rt k le_rfl⟩
      let a₀ := Polynomial.C ((q : ZLoc45 q) ^ k) * Polynomial.X - Polynomial.C c₀
      exact hcase3 k a₀ (by rw [ha_eq]; simp [a₀, c₀, mul_sub]) (-redZLoc45 q c₀)
        (neg_ne_zero.mpr (hk.2 _)) (by simp [a₀, show k ≠ 0 by omega])
  · set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ :=
      poly_deg2_eq hab.1 ha2
    have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := ts_poly_deg_lt2_eq <| by
      have hda : a.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, ha2]; rfl
      exact hda ▸ hab.2.2.1
    by_cases hs : s₁ ∈ ZLoc45 q ∧ s₂ ∈ ZLoc45 q
    · let a₀ := Polynomial.X ^ 2 - Polynomial.C (⟨s₁, hs.1⟩ : ZLoc45 q) * Polynomial.X +
        Polynomial.C (⟨s₂, hs.2⟩ : ZLoc45 q)
      have ha₀ : a₀.map (ZLoc45 q).subtype = a := by rw [ha_eq]; simp [a₀]
      by_cases hb : b₁ ∈ ZLoc45 q ∧ b₀ ∈ ZLoc45 q
      · have ⟨hnz, hwu⟩ := j45_saturation_integral_witness q h2 hsf a b hab a₀
          (Polynomial.C ⟨b₁, hb.1⟩ * Polynomial.X + Polynomial.C ⟨b₀, hb.2⟩) ha₀
          (by rw [hb_eq]; simp)
        exact ⟨a₀, hnz, j45_saturation_colon_reduction q a b hIIbar a₀ hnz
          ⟨0, by simpa using ha₀⟩ hwu⟩
      · have hb_nint : b.coeff 1 ∉ ZLoc45 q ∨ b.coeff 0 ∉ ZLoc45 q := by
          by_contra h; push Not at h; exact hb h
        have ⟨hnz, hwu⟩ := j45_saturation_case2_witness q a b hab ha2 a₀ ha₀ hb_nint
        exact ⟨a₀, hnz, j45_saturation_colon_reduction q a b hIIbar a₀ hnz
          ⟨0, by simpa using ha₀⟩ hwu⟩
    · set k₁ := s₁.den.factorization q; set k₂ := s₂.den.factorization q
      by_cases hk12 : k₁ < k₂
      · have hs₂ : s₂ ∉ ZLoc45 q := fun h => by
          have := Nat.factorization_eq_zero_of_not_dvd h; omega
        let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ k₂ * s₁, zloc_pow_mul_mem s₁ k₂ hk12.le⟩
        let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k₂ * s₂, zloc_pow_mul_mem s₂ k₂ le_rfl⟩
        let a₀ := Polynomial.C ((q : ZLoc45 q) ^ k₂) * Polynomial.X ^ 2 -
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
        exact hcase3 k₂ a₀ (by rw [ha_eq]; simp [a₀, c₁, c₀, mul_add, mul_sub]; ring)
          (redZLoc45 q c₀) ((zloc_pow_mul_red_ne_zero s₂ hs₂).2 _)
          (by simp [a₀, c₁, zloc_pow_mul_red_eq_zero s₁ k₂ hk12, show k₂ ≠ 0 by omega])
      · have hs₁ : s₁ ∉ ZLoc45 q := fun h => hs ⟨h, by
          have := Nat.factorization_eq_zero_of_not_dvd h
          simpa using zloc_pow_mul_mem s₂ 0 (by omega)⟩
        have hk1 := zloc_pow_mul_red_ne_zero s₁ hs₁
        let c₁ : ZLoc45 q := ⟨(q : ℚ) ^ k₁ * s₁, zloc_pow_mul_mem s₁ k₁ le_rfl⟩
        let c₀ : ZLoc45 q := ⟨(q : ℚ) ^ k₁ * s₂, zloc_pow_mul_mem s₂ k₁ (by omega)⟩
        let a₀ := Polynomial.C ((q : ZLoc45 q) ^ k₁) * Polynomial.X ^ 2 -
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
        have ⟨hnz, hwu⟩ := j45_saturation_case4_witness q h2 hsf a b hab ha2 k₁ hk1.1 c₁ c₀
          (hk1.2 _) rfl rfl a₀ rfl
        exact ⟨a₀, hnz, j45_saturation_colon_reduction q a b hIIbar a₀ hnz
          ⟨k₁, by rw [ha_eq]; simp [a₀, c₁, c₀, mul_add, mul_sub]; ring⟩ hwu⟩

end SingmastersConjecture
