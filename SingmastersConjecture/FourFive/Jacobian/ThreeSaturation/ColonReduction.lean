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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_saturation_colon_reduction (q : ℕ) [Fact q.Prime]
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b)
    (a₀ : Polynomial (ZLoc45 q))
    (ha₀_nz : a₀.map (redZLoc45 q) ≠ 0)
    (ha₀_eq : ∃ k : ℕ, a₀.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ k) * a)
    (hu : ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))) :
    Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
    Ideal.span {⟨a₀, 0⟩} :=
by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_ne0_nat : q ≠ 0 := hq_prime.ne_zero
  have hq_ne0_Q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0_nat
  let ι_Z : ZLoc45 q →+* ℚ := (ZLoc45 q).subtype
  let π_Z : ZLoc45 q →+* ZMod q := redZLoc45 q
  let ι_Q : CoordRing45Loc q →+* CoordRing45 ℚ := coordRing45LocToQ q
  let π_q : CoordRing45Loc q →+* CoordRing45 (ZMod q) := coordRing45LocToMod q
  let q_A : ZLoc45 q := (q : ZLoc45 q)
  let q_poly : CoordRing45Loc q := ⟨Polynomial.C q_A, 0⟩
  let q_Q : CoordRing45 ℚ := ⟨Polynomial.C (q : ℚ), 0⟩
  let I : Ideal (CoordRing45 ℚ) := j45MumfordIdeal a b
  let Ibar : Ideal (CoordRing45 ℚ) := j45MumfordIdeal a (-b)
  let Isat : Ideal (CoordRing45Loc q) := Ideal.comap ι_Q I
  let Ibarsat : Ideal (CoordRing45Loc q) := Ideal.comap ι_Q Ibar
  have hιZ_inj : Function.Injective ι_Z := Subring.subtype_injective (ZLoc45 q)
  have : IsDomain (ZLoc45 q) := Function.Injective.isDomain ι_Z hιZ_inj
  have hqA_ne0 : q_A ≠ 0 := by
    intro h0
    have h1 := congrArg ι_Z h0
    rw [map_natCast, map_zero] at h1
    exact hq_ne0_Q h1
  have hCqA_ne0 : Polynomial.C q_A ≠ 0 := fun h0 => hqA_ne0 (Polynomial.C_eq_zero.mp h0)
  have hι_inj : Function.Injective ι_Q := by
    intro z₁ z₂ h
    have hre : z₁.re.map ι_Z = z₂.re.map ι_Z := congrArg QuadraticAlgebra.re h
    have him : z₁.im.map ι_Z = z₂.im.map ι_Z := congrArg QuadraticAlgebra.im h
    exact QuadraticAlgebra.ext
      (Polynomial.map_injective ι_Z hιZ_inj hre)
      (Polynomial.map_injective ι_Z hιZ_inj him)
  have hqpoly_toQ : ι_Q q_poly = q_Q := by
    apply QuadraticAlgebra.ext
    · change (Polynomial.C q_A).map ι_Z = Polynomial.C (q : ℚ)
      rw [Polynomial.map_C, map_natCast]
    · change (0 : Polynomial (ZLoc45 q)).map ι_Z = 0
      simp
  have hqpoly_pow_toQ : ∀ m : ℕ, ι_Q (q_poly ^ m) = q_Q ^ m := by
    intro m
    rw [map_pow, hqpoly_toQ]
  have hqQ_pow : ∀ m : ℕ, q_Q ^ m = ⟨Polynomial.C ((q : ℚ) ^ m), 0⟩ := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, map_one]
      rfl
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero, q_Q]
        rw [← Polynomial.C_mul]
      · simp [q_Q]
  have hqpoly_mul : ∀ z : CoordRing45Loc q,
      q_poly * z = ⟨Polynomial.C q_A * z.re, Polynomial.C q_A * z.im⟩ := by
    intro z
    apply QuadraticAlgebra.ext
    · simp [q_poly]
    · simp [q_poly]
  have hqQ_mul : ∀ w : CoordRing45 ℚ, ∀ m : ℕ,
      q_Q ^ m * w = ⟨Polynomial.C ((q : ℚ) ^ m) * w.re, Polynomial.C ((q : ℚ) ^ m) * w.im⟩ := by
    intro w m
    rw [hqQ_pow m]
    apply QuadraticAlgebra.ext <;> simp
  have hqpoly_mod : π_q q_poly = 0 := by
    apply QuadraticAlgebra.ext
    · change (Polynomial.C q_A).map π_Z = 0
      have hqZ : π_Z q_A = 0 := by
        change redZLoc45 q (q : ZLoc45 q) = 0
        rw [map_natCast, ZMod.natCast_self]
      rw [Polynomial.map_C, hqZ, map_zero]
    · change (0 : Polynomial (ZLoc45 q)).map π_Z = 0
      simp
  have hker_scalar : ∀ c : ZLoc45 q, π_Z c = 0 → ∃ y : ZLoc45 q, c = q_A * y := by
    intro c hc0
    have hden_ne : (c.1.den : ZMod q) ≠ 0 :=
      fun h0 => c.2 ((ZMod.natCast_eq_zero_iff c.1.den q).mp h0)
    have hinv_ne : ((c.1.den : ZMod q))⁻¹ ≠ 0 := inv_ne_zero hden_ne
    have hnum_zmod : (c.1.num : ZMod q) = 0 := by
      have hmul : (c.1.num : ZMod q) * ((c.1.den : ZMod q))⁻¹ = 0 := hc0
      exact (mul_eq_zero.mp hmul).resolve_right hinv_ne
    have hq_dvd_num : (q : ℤ) ∣ c.1.num :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd c.1.num q).mp hnum_zmod
    rcases hq_dvd_num with ⟨m, hm⟩
    let y_rat : ℚ := Rat.divInt m (c.1.den : ℤ)
    have hy_dvd : y_rat.den ∣ c.1.den := by
      dsimp only [y_rat]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd m (c.1.den : ℤ))
    have hy_mem : y_rat ∈ ZLoc45 q := fun hdvd => c.2 (dvd_trans hdvd hy_dvd)
    refine ⟨⟨y_rat, hy_mem⟩, ?_⟩
    apply Subtype.ext
    change c.1 = ι_Z q_A * y_rat
    rw [map_natCast]
    have hcden_ne : (c.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.1.den_nz
    calc c.1 = (c.1.num : ℚ) / (c.1.den : ℚ) := (Rat.num_div_den c.1).symm
      _ = (((q : ℤ) * m : ℤ) : ℚ) / (c.1.den : ℚ) := by rw [hm]
      _ = (q : ℚ) * ((m : ℚ) / (c.1.den : ℚ)) := by push_cast; ring
      _ = (q : ℚ) * y_rat := by
          dsimp only [y_rat]
          rw [Rat.divInt_eq_div]
          push_cast
          rfl
  have hker_poly : ∀ p : Polynomial (ZLoc45 q), p.map π_Z = 0 →
      ∃ p' : Polynomial (ZLoc45 q), Polynomial.C q_A * p' = p := by
    intro p hp
    have hcoeff : ∀ i : ℕ, ∃ y : ZLoc45 q, p.coeff i = q_A * y := by
      intro i
      apply hker_scalar
      have hci := congrArg (fun f : Polynomial (ZMod q) => f.coeff i) hp
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hci
      exact hci
    choose y hy using hcoeff
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (y i) * Polynomial.X ^ i, ?_⟩
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C q_A * (Polynomial.C (y i) * Polynomial.X ^ i)
        = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← map_mul Polynomial.C, ← hy i]
      _ = p := (Polynomial.as_sum_range_C_mul_X_pow p).symm
  have hker_ring : ∀ z : CoordRing45Loc q, π_q z = 0 →
      ∃ h : CoordRing45Loc q, q_poly * h = z := by
    intro z hz
    have hre0 : z.re.map π_Z = 0 := congrArg QuadraticAlgebra.re hz
    have him0 : z.im.map π_Z = 0 := congrArg QuadraticAlgebra.im hz
    rcases hker_poly z.re hre0 with ⟨h_re, hh_re⟩
    rcases hker_poly z.im him0 with ⟨h_im, hh_im⟩
    refine ⟨⟨h_re, h_im⟩, ?_⟩
    rw [hqpoly_mul]
    exact QuadraticAlgebra.ext hh_re hh_im
  have hpow_mem : ∀ (x : ℚ) (m : ℕ), x.den.factorization q ≤ m → (q : ℚ) ^ m * x ∈ ZLoc45 q := by
    intro x m hm
    set e := x.den.factorization q
    set d₀ := x.den / q ^ e
    have hfac_eq : q ^ e * d₀ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den q
    have hd₀_ndvd : ¬ q ∣ d₀ := Nat.not_dvd_ordCompl hq_prime x.den_nz
    have hd₀_ne0 : d₀ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hfac_eq
      exact x.den_nz hfac_eq.symm
    set r := m - e
    have hm_eq : m = e + r := by omega
    have hz_eq : (q : ℚ) ^ m * x = Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) := by
      have hdenQ : (x.den : ℚ) = (q : ℚ) ^ e * (d₀ : ℚ) := by exact_mod_cast hfac_eq.symm
      have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne0
      have hqeQ : (q : ℚ) ^ e ≠ 0 := pow_ne_zero e hq_ne0_Q
      calc (q : ℚ) ^ m * x
          = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / (x.den : ℚ)) := by rw [hm_eq, Rat.num_div_den]
        _ = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / ((q : ℚ) ^ e * (d₀ : ℚ))) := by rw [hdenQ]
        _ = (((q : ℤ) ^ r * x.num : ℤ) : ℚ) / (d₀ : ℚ) := by
            rw [pow_add]; push_cast; field_simp
        _ = (Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) : ℚ) := (Rat.divInt_eq_div _ _).symm
    have hz_dvd : (Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ)).den ∣ d₀ :=
      Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    change ¬ q ∣ ((q : ℚ) ^ m * x).den
    rw [hz_eq]
    exact fun hd => hd₀_ndvd (dvd_trans hd hz_dvd)
  have hclear_ring : ∀ w : CoordRing45 ℚ, ∃ (m : ℕ) (w_A : CoordRing45Loc q),
      q_Q ^ m * w = ι_Q w_A := by
    intro w
    let m1 := (Finset.range (w.re.natDegree + 1)).sup
      (fun i => (w.re.coeff i).den.factorization q)
    let m2 := (Finset.range (w.im.natDegree + 1)).sup
      (fun i => (w.im.coeff i).den.factorization q)
    let m := max m1 m2
    have hmem_re : ∀ i ∈ Finset.range (w.re.natDegree + 1),
        (q : ℚ) ^ m * w.re.coeff i ∈ ZLoc45 q := by
      intro i hi
      exact hpow_mem _ m (le_trans
        (Finset.le_sup (f := fun j => (w.re.coeff j).den.factorization q) hi)
        (le_max_left _ _))
    have hmem_im : ∀ i ∈ Finset.range (w.im.natDegree + 1),
        (q : ℚ) ^ m * w.im.coeff i ∈ ZLoc45 q := by
      intro i hi
      exact hpow_mem _ m (le_trans
        (Finset.le_sup (f := fun j => (w.im.coeff j).den.factorization q) hi)
        (le_max_right _ _))
    let coeff_re : ℕ → ZLoc45 q := fun i =>
      if hi : i ∈ Finset.range (w.re.natDegree + 1) then
        ⟨(q : ℚ) ^ m * w.re.coeff i, hmem_re i hi⟩
      else 0
    let coeff_im : ℕ → ZLoc45 q := fun i =>
      if hi : i ∈ Finset.range (w.im.natDegree + 1) then
        ⟨(q : ℚ) ^ m * w.im.coeff i, hmem_im i hi⟩
      else 0
    let w_re : Polynomial (ZLoc45 q) :=
      ∑ i ∈ Finset.range (w.re.natDegree + 1), Polynomial.C (coeff_re i) * Polynomial.X ^ i
    let w_im : Polynomial (ZLoc45 q) :=
      ∑ i ∈ Finset.range (w.im.natDegree + 1), Polynomial.C (coeff_im i) * Polynomial.X ^ i
    have hmap_re : w_re.map ι_Z = Polynomial.C ((q : ℚ) ^ m) * w.re := by
      dsimp only [w_re]
      rw [Polynomial.map_sum]
      calc ∑ i ∈ Finset.range (w.re.natDegree + 1),
            Polynomial.map ι_Z (Polynomial.C (coeff_re i) * Polynomial.X ^ i)
          = ∑ i ∈ Finset.range (w.re.natDegree + 1),
              Polynomial.C ((q : ℚ) ^ m) * (Polynomial.C (w.re.coeff i) * Polynomial.X ^ i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
            have hci : ι_Z (coeff_re i) = (q : ℚ) ^ m * w.re.coeff i := by
              dsimp only [coeff_re]
              rw [dif_pos hi]
              rfl
            rw [hci, map_mul Polynomial.C, mul_assoc]
        _ = Polynomial.C ((q : ℚ) ^ m) *
              ∑ i ∈ Finset.range (w.re.natDegree + 1), Polynomial.C (w.re.coeff i) *
                Polynomial.X ^ i := by
            rw [← Finset.mul_sum]
        _ = Polynomial.C ((q : ℚ) ^ m) * w.re := by
            rw [← Polynomial.as_sum_range_C_mul_X_pow w.re]
    have hmap_im : w_im.map ι_Z = Polynomial.C ((q : ℚ) ^ m) * w.im := by
      dsimp only [w_im]
      rw [Polynomial.map_sum]
      calc ∑ i ∈ Finset.range (w.im.natDegree + 1),
            Polynomial.map ι_Z (Polynomial.C (coeff_im i) * Polynomial.X ^ i)
          = ∑ i ∈ Finset.range (w.im.natDegree + 1),
              Polynomial.C ((q : ℚ) ^ m) * (Polynomial.C (w.im.coeff i) * Polynomial.X ^ i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
            have hci : ι_Z (coeff_im i) = (q : ℚ) ^ m * w.im.coeff i := by
              dsimp only [coeff_im]
              rw [dif_pos hi]
              rfl
            rw [hci, map_mul Polynomial.C, mul_assoc]
        _ = Polynomial.C ((q : ℚ) ^ m) *
              ∑ i ∈ Finset.range (w.im.natDegree + 1), Polynomial.C (w.im.coeff i) *
                Polynomial.X ^ i := by
            rw [← Finset.mul_sum]
        _ = Polynomial.C ((q : ℚ) ^ m) * w.im := by
            rw [← Polynomial.as_sum_range_C_mul_X_pow w.im]
    refine ⟨m, ⟨w_re, w_im⟩, ?_⟩
    rw [hqQ_mul]
    exact QuadraticAlgebra.ext hmap_re.symm hmap_im.symm
  have hsf_Q : Squarefree (polyF45 ℚ) := by
    let U : Polynomial ℚ :=
      3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625
    let V : Polynomial ℚ :=
      (-730) * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
        125 * Polynomial.X + 284
    have hderiv : (polyF45 ℚ).derivative =
        5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
      simp [polyF45, map_ofNat]; ring
    have hbez : U * polyF45 ℚ + V * (polyF45 ℚ).derivative = Polynomial.C (29261 : ℚ) := by
      rw [hderiv]; simp only [U, V, polyF45, map_ofNat]; ring
    intro g hg
    rcases hg with ⟨r, hr⟩
    have hgd1 : g ∣ polyF45 ℚ := ⟨g * r, by rw [hr]; ring⟩
    have hgd2 : g ∣ (polyF45 ℚ).derivative := by
      have hd := congrArg Polynomial.derivative hr
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
      refine ⟨g.derivative * r + g.derivative * r + g * r.derivative, ?_⟩
      rw [hd]; ring
    have hgd3 : g ∣ Polynomial.C (29261 : ℚ) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hgd1 U) (dvd_mul_of_dvd_right hgd2 V)
    have hgd4 : g ∣ 1 := by
      rcases hgd3 with ⟨w, hw⟩
      refine ⟨w * Polynomial.C (29261 : ℚ)⁻¹, ?_⟩
      have hc : Polynomial.C (29261 : ℚ) * Polynomial.C (29261 : ℚ)⁻¹ = 1 := by
        rw [← map_mul]; norm_num
      calc (1 : Polynomial ℚ) = Polynomial.C (29261 : ℚ) * Polynomial.C (29261 : ℚ)⁻¹ := hc.symm
        _ = g * w * Polynomial.C (29261 : ℚ)⁻¹ := by rw [hw]
        _ = g * (w * Polynomial.C (29261 : ℚ)⁻¹) := by ring
    exact isUnit_of_dvd_one hgd4
  have hFsf_Q : Squarefree (curvePoly45 ℚ) := by
    intro g hg
    apply hsf_Q g
    rcases hg with ⟨t, ht⟩
    refine ⟨Polynomial.C (5 : ℚ)⁻¹ * t, ?_⟩
    have h5inv : Polynomial.C (5 : ℚ)⁻¹ * (5 : Polynomial ℚ) = 1 := by
      rw [show (5 : Polynomial ℚ) = Polynomial.C (5 : ℚ) from rfl, ← map_mul]
      norm_num
    calc polyF45 ℚ = Polynomial.C (5 : ℚ)⁻¹ * (5 : Polynomial ℚ) * polyF45 ℚ := by
            rw [h5inv, one_mul]
      _ = Polynomial.C (5 : ℚ)⁻¹ * curvePoly45 ℚ := by rw [mul_assoc]; rfl
      _ = Polynomial.C (5 : ℚ)⁻¹ * (g * g * t) := by rw [ht]
      _ = g * g * (Polynomial.C (5 : ℚ)⁻¹ * t) := by ring
  have hIIbar_a : I * Ibar = Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ)} := by
    rcases hab.2.2.2 with ⟨q_cof, hq_cof⟩
    apply le_antisymm
    · dsimp only [I, Ibar, j45MumfordIdeal]
      rw [Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · refine ⟨⟨q_cof, 0⟩, ?_⟩
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, mul_one, mul_zero, add_zero, neg_neg, neg_mul]
          linear_combination hq_cof
        · simp
    · rw [Ideal.span_singleton_le_iff_mem]
      let J : Ideal (Polynomial ℚ) := Ideal.span {a, q_cof, 2 * b}
      let g : Polynomial ℚ := Submodule.IsPrincipal.generator J
      have hJ_eq : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
      have hga : g ∣ a := Ideal.mem_span_singleton.mp
        (hJ_eq.symm ▸ Ideal.subset_span (Set.mem_insert a {q_cof, 2 * b}))
      have hgq : g ∣ q_cof := Ideal.mem_span_singleton.mp
        (hJ_eq.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert q_cof {2 * b})))
      have hg2b : g ∣ 2 * b := Ideal.mem_span_singleton.mp
        (hJ_eq.symm ▸ Ideal.subset_span
          (Set.mem_insert_of_mem a (Set.mem_insert_of_mem q_cof (Set.mem_singleton (2 * b)))))
      have hgb : g ∣ b := by
        rcases hg2b with ⟨t, ht⟩
        refine ⟨Polynomial.C (2 : ℚ)⁻¹ * t, ?_⟩
        have h2inv : Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) = 1 := by
          rw [show (2 : Polynomial ℚ) = Polynomial.C (2 : ℚ) from rfl, ← map_mul]
          norm_num
        calc b = Polynomial.C (2 : ℚ)⁻¹ * (2 : Polynomial ℚ) * b := by rw [h2inv, one_mul]
          _ = Polynomial.C (2 : ℚ)⁻¹ * (2 * b) := by rw [mul_assoc]
          _ = Polynomial.C (2 : ℚ)⁻¹ * (g * t) := by rw [ht]
          _ = g * (Polynomial.C (2 : ℚ)⁻¹ * t) := by ring
      have hggF : g * g ∣ curvePoly45 ℚ := by
        have h1 : g * g ∣ a * q_cof := mul_dvd_mul hga hgq
        have h2' : g * g ∣ b * b := mul_dvd_mul hgb hgb
        have hsum : a * q_cof + b * b = curvePoly45 ℚ := by rw [← hq_cof]; ring
        rw [← hsum]
        exact dvd_add h1 h2'
      have hg_unit : IsUnit g := hFsf_Q g hggF
      have hJ_top : J = ⊤ := by
        rw [← hJ_eq]
        exact Ideal.span_singleton_eq_top.mpr hg_unit
      have h1_mem : (1 : Polynomial ℚ) ∈
          Submodule.span (Polynomial ℚ) (insert a ({q_cof, 2 * b} : Set (Polynomial ℚ))) := by
        change (1 : Polynomial ℚ) ∈ J
        rw [hJ_top]
        trivial
      rw [Submodule.mem_span_insert] at h1_mem
      rcases h1_mem with ⟨u₀, z₀, hz₀, h1eq⟩
      change z₀ ∈ Ideal.span {q_cof, 2 * b} at hz₀
      rw [Ideal.mem_span_pair] at hz₀
      rcases hz₀ with ⟨v₀, w₀, hvw⟩
      have huvw : u₀ * a + v₀ * q_cof + w₀ * (2 * b) = 1 := by
        rw [smul_eq_mul] at h1eq
        linear_combination -h1eq + hvw
      have he1 : (⟨a, 0⟩ : CoordRing45 ℚ) * ⟨a, 0⟩ ∈ I * Ibar :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he2 : (⟨-b, 1⟩ : CoordRing45 ℚ) * ⟨-(-b), 1⟩ ∈ I * Ibar :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3a : (⟨a, 0⟩ : CoordRing45 ℚ) * ⟨-(-b), 1⟩ ∈ I * Ibar :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have he3b : (⟨-b, 1⟩ : CoordRing45 ℚ) * ⟨a, 0⟩ ∈ I * Ibar :=
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Ideal.subset_span (Set.mem_insert _ _))
      have he3 := Ideal.sub_mem _ he3a he3b
      have hcomb := Ideal.add_mem _
        (Ideal.add_mem _
          (Ideal.mul_mem_left _ (⟨u₀, 0⟩ : CoordRing45 ℚ) he1)
          (Ideal.mul_mem_left _ (⟨v₀, 0⟩ : CoordRing45 ℚ) he2))
        (Ideal.mul_mem_left _ (⟨w₀, 0⟩ : CoordRing45 ℚ) he3)
      convert hcomb using 1
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
          mul_zero, zero_mul, mul_one, add_zero, neg_neg, neg_mul]
        linear_combination -a * huvw - v₀ * hq_cof
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
          mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_neg]
        ring
  have hspan_a₀ : Ideal.span {(⟨a, 0⟩ : CoordRing45 ℚ)} = Ideal.span {ι_Q ⟨a₀, 0⟩} := by
    rcases ha₀_eq with ⟨k, hk⟩
    have hqk_ne : (q : ℚ) ^ k ≠ 0 := pow_ne_zero k hq_ne0_Q
    have hιa₀ : ι_Q ⟨a₀, 0⟩ = ⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ := by
      apply QuadraticAlgebra.ext
      · exact hk
      · change (0 : Polynomial (ZLoc45 q)).map ι_Z = 0; simp
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · refine ⟨⟨Polynomial.C (((q : ℚ) ^ k)⁻¹), 0⟩, ?_⟩
      rw [hιa₀]
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
        rw [mul_right_comm, ← map_mul Polynomial.C, mul_inv_cancel₀ hqk_ne, map_one, one_mul]
      · simp
    · refine ⟨⟨Polynomial.C ((q : ℚ) ^ k), 0⟩, ?_⟩
      rw [hιa₀]
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]
        ring
      · simp
  have hIIbar : I * Ibar = Ideal.span {ι_Q ⟨a₀, 0⟩} := hIIbar_a.trans hspan_a₀
  have hle : Isat * Ibarsat ≤ Ideal.span {(⟨a₀, 0⟩ : CoordRing45Loc q)} := by
    have hmap_le : Ideal.map ι_Q (Isat * Ibarsat) ≤ I * Ibar := by
      rw [Ideal.map_mul]
      exact Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le
    have hcomap_le : Isat * Ibarsat ≤ Ideal.comap ι_Q (Ideal.span {ι_Q ⟨a₀, 0⟩}) := by
      rw [← hIIbar]
      exact Ideal.le_comap_map.trans (Ideal.comap_mono hmap_le)
    intro z hz
    have hz_comap := hcomap_le hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hz_comap
    rcases hz_comap with ⟨t, ht⟩
    rcases hclear_ring t with ⟨m, t₀, htm⟩
    have hm_eq : q_poly ^ m * z = ⟨a₀, 0⟩ * t₀ := by
      apply hι_inj
      rw [map_mul, hqpoly_pow_toQ, ht, map_mul, mul_left_comm, htm]
    clear ht htm t hz
    induction m generalizing t₀ with
    | zero =>
      rw [pow_zero, one_mul] at hm_eq
      rw [hm_eq, Ideal.mem_span_singleton]
      exact ⟨t₀, rfl⟩
    | succ m ih =>
      have hmod0 : π_q (⟨a₀, 0⟩ * t₀) = 0 := by
        rw [← hm_eq, pow_succ', mul_assoc, map_mul, hqpoly_mod, zero_mul]
      rw [map_mul] at hmod0
      have hre_mod : a₀.map π_Z * t₀.re.map π_Z = 0 := by
        have hre := congrArg QuadraticAlgebra.re hmod0
        simpa [π_q, coordRing45LocToMod] using hre
      have him_mod : a₀.map π_Z * t₀.im.map π_Z = 0 := by
        have him := congrArg QuadraticAlgebra.im hmod0
        simpa [π_q, coordRing45LocToMod] using him
      have ht₀_re0 : t₀.re.map π_Z = 0 := (mul_eq_zero.mp hre_mod).resolve_left ha₀_nz
      have ht₀_im0 : t₀.im.map π_Z = 0 := (mul_eq_zero.mp him_mod).resolve_left ha₀_nz
      have ht₀_mod0 : π_q t₀ = 0 := QuadraticAlgebra.ext ht₀_re0 ht₀_im0
      rcases hker_ring t₀ ht₀_mod0 with ⟨t₁, ht₁⟩
      have hstep : q_poly * (q_poly ^ m * z) = q_poly * (⟨a₀, 0⟩ * t₁) := by
        calc q_poly * (q_poly ^ m * z) = q_poly ^ (m + 1) * z := by rw [pow_succ', mul_assoc]
          _ = ⟨a₀, 0⟩ * t₀ := hm_eq
          _ = ⟨a₀, 0⟩ * (q_poly * t₁) := by rw [ht₁]
          _ = q_poly * (⟨a₀, 0⟩ * t₁) := by rw [mul_left_comm]
      rw [hqpoly_mul, hqpoly_mul] at hstep
      have hre_cancel : (q_poly ^ m * z).re = (⟨a₀, 0⟩ * t₁).re :=
        mul_left_cancel₀ hCqA_ne0 (congrArg QuadraticAlgebra.re hstep)
      have him_cancel : (q_poly ^ m * z).im = (⟨a₀, 0⟩ * t₁).im :=
        mul_left_cancel₀ hCqA_ne0 (congrArg QuadraticAlgebra.im hstep)
      exact ih t₁ (QuadraticAlgebra.ext hre_cancel him_cancel)
  have hclear_prod : ∀ w ∈ I * Ibar, ∃ (N : ℕ) (w_A : CoordRing45Loc q),
      w_A ∈ Isat * Ibarsat ∧ q_Q ^ N * w = ι_Q w_A := by
    intro w hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro x hx y hy
      rcases hclear_ring x with ⟨m₁, x_A, hx_A⟩
      rcases hclear_ring y with ⟨m₂, y_A, hy_A⟩
      have hx_in : x_A ∈ Isat := by
        rw [Ideal.mem_comap, ← hx_A]
        exact Ideal.mul_mem_left I _ hx
      have hy_in : y_A ∈ Ibarsat := by
        rw [Ideal.mem_comap, ← hy_A]
        exact Ideal.mul_mem_left Ibar _ hy
      refine ⟨m₁ + m₂, x_A * y_A, Ideal.mul_mem_mul hx_in hy_in, ?_⟩
      rw [pow_add, map_mul, ← hx_A, ← hy_A]
      ring
    · rintro x y ⟨N₁, x_A, hx_in, hx_eq⟩ ⟨N₂, y_A, hy_in, hy_eq⟩
      set N := max N₁ N₂
      have hx_mem : q_poly ^ (N - N₁) * x_A ∈ Isat * Ibarsat :=
        Ideal.mul_mem_left (Isat * Ibarsat) _ hx_in
      have hy_mem : q_poly ^ (N - N₂) * y_A ∈ Isat * Ibarsat :=
        Ideal.mul_mem_left (Isat * Ibarsat) _ hy_in
      refine ⟨N, q_poly ^ (N - N₁) * x_A + q_poly ^ (N - N₂) * y_A,
        Ideal.add_mem _ hx_mem hy_mem, ?_⟩
      rw [map_add, map_mul, map_mul, hqpoly_pow_toQ, hqpoly_pow_toQ, ← hx_eq, ← hy_eq]
      have h1 : q_Q ^ (N - N₁) * (q_Q ^ N₁ * x) = q_Q ^ N * x := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left N₁ N₂)]
      have h2 : q_Q ^ (N - N₂) * (q_Q ^ N₂ * y) = q_Q ^ N * y := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right N₁ N₂)]
      rw [h1, h2, mul_add]
  have ha₀_in_IIbar : ι_Q ⟨a₀, 0⟩ ∈ I * Ibar := by
    rw [hIIbar]
    exact Ideal.subset_span (Set.mem_singleton _)
  rcases hclear_prod (ι_Q ⟨a₀, 0⟩) ha₀_in_IIbar with ⟨N, w_A, hw_mem, hw_eq⟩
  have hqN_a₀ : q_poly ^ N * ⟨a₀, 0⟩ ∈ Isat * Ibarsat := by
    have heq : q_poly ^ N * ⟨a₀, 0⟩ = w_A := by
      apply hι_inj
      rw [map_mul, hqpoly_pow_toQ, hw_eq]
    rw [heq]
    exact hw_mem
  have hge : Ideal.span {(⟨a₀, 0⟩ : CoordRing45Loc q)} ≤ Isat * Ibarsat := by
    rw [Ideal.span_singleton_le_iff_mem]
    rcases hu with ⟨u, hu_mod, hu_mem⟩
    have h1u_mod : π_q (1 - u) = 0 := by
      rw [map_sub, map_one, hu_mod, sub_self]
    rcases hker_ring (1 - u) h1u_mod with ⟨h, hh⟩
    let S : CoordRing45Loc q := ∑ j ∈ Finset.range N, (q_poly * h) ^ j
    have hgeom : S * (q_poly * h - 1) = (q_poly * h) ^ N - 1 := geom_sum_mul (q_poly * h) N
    have h1_eq : (1 : CoordRing45Loc q) = u * S + q_poly ^ N * h ^ N := by
      have hqh : q_poly * h - 1 = -u := by
        rw [hh]
        exact sub_sub_cancel_left 1 u
      have hpow : (q_poly * h) ^ N = q_poly ^ N * h ^ N := mul_pow q_poly h N
      rw [hqh, hpow] at hgeom
      have hS_neg : S * -u = -(S * u) := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
          ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
          ring
      have hS_comm : S * u = u * S := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]
          ring
        · simp only [QuadraticAlgebra.im_mul]
          ring
      rw [hS_neg, hS_comm] at hgeom
      have hre := congrArg QuadraticAlgebra.re hgeom
      have him := congrArg QuadraticAlgebra.im hgeom
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one] at hre him
      apply QuadraticAlgebra.ext
      · simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.re_add]
        calc (1 : Polynomial (ZLoc45 q)) = -(u * S).re + ((u * S).re + 1) := by abel
          _ = ((q_poly ^ N * h ^ N).re - 1) + ((u * S).re + 1) := by rw [hre]
          _ = (u * S).re + (q_poly ^ N * h ^ N).re := by abel
      · simp only [QuadraticAlgebra.im_one, QuadraticAlgebra.im_add]
        calc (0 : Polynomial (ZLoc45 q)) = -(u * S).im + (u * S).im := by abel
          _ = ((q_poly ^ N * h ^ N).im - 0) + (u * S).im := by rw [him]
          _ = (u * S).im + (q_poly ^ N * h ^ N).im := by abel
    have ha₀_eq' : (⟨a₀, 0⟩ : CoordRing45Loc q) =
        (⟨a₀, 0⟩ * u) * S + (q_poly ^ N * ⟨a₀, 0⟩) * h ^ N := by
      have hdist : ∀ x y z : CoordRing45Loc q, x * (y + z) = x * y + x * z := by
        intro x y z
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
          ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
          ring
      have hassoc : ∀ x y z : CoordRing45Loc q, x * (y * z) = (x * y) * z := by
        intro x y z
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
          ring
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
          ring
      have hcomm : ∀ x y : CoordRing45Loc q, x * y = y * x := by
        intro x y
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul]
          ring
        · simp only [QuadraticAlgebra.im_mul]
          ring
      calc (⟨a₀, 0⟩ : CoordRing45Loc q) = ⟨a₀, 0⟩ * 1 := (mul_one _).symm
        _ = ⟨a₀, 0⟩ * (u * S + q_poly ^ N * h ^ N) := by rw [h1_eq]
        _ = (⟨a₀, 0⟩ * u) * S + (q_poly ^ N * ⟨a₀, 0⟩) * h ^ N := by
            rw [hdist, hassoc, hassoc, hcomm (⟨a₀, 0⟩ : CoordRing45Loc q) (q_poly ^ N)]
    rw [ha₀_eq']
    exact Ideal.add_mem _ (Ideal.mul_mem_right S _ hu_mem) (Ideal.mul_mem_right (h ^ N) _ hqN_a₀)
  exact le_antisymm hle hge

end SingmastersConjecture
