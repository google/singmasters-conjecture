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
theorem j45_saturation_case4_witness (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (hsf : Squarefree (polyF45 (ZMod q)))
    (a b : Polynomial ℚ) (hab : IsReducedMumford45 a b) (hdeg : a.natDegree = 2)
    (k : ℕ) (hk : 1 ≤ k) (c₁ c₀ : ZLoc45 q)
    (hc₁_nz : redZLoc45 q c₁ ≠ 0)
    (hc₁_eq : (c₁ : ℚ) = (q : ℚ) ^ k * (-a.coeff 1))
    (hc₀_eq : (c₀ : ℚ) = (q : ℚ) ^ k * a.coeff 0)
    (r₂ y₂ e_rem : ZLoc45 q)
    (hr₂_mod : redZLoc45 q r₂ = redZLoc45 q c₀ * (redZLoc45 q c₁)⁻¹)
    (hy₂_eq : (y₂ : ℚ) = b.coeff 1 * (r₂ : ℚ) + b.coeff 0)
    (he_eq : (e_rem : ℚ) = b.coeff 1 * ((q : ℚ) ^ k * (r₂ : ℚ) ^ 2 - (c₁ : ℚ) * (r₂ : ℚ) +
      (c₀ : ℚ)))
    (he_mod : redZLoc45 q e_rem = 0)
    (a₀ : Polynomial (ZLoc45 q))
    (ha₀_def : a₀ = Polynomial.C ((q : ZLoc45 q) ^ k) * Polynomial.X ^ 2 -
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) :
    a₀.map (redZLoc45 q) ≠ 0 ∧
    ∃ u : CoordRing45Loc q, coordRing45LocToMod q u = 1 ∧
      ⟨a₀, 0⟩ * u ∈ Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) :=
by
  have hq_prime : Nat.Prime q := Fact.out
  have h5_nz : (5 : ZMod q) ≠ 0 := Fact.out
  have hq_ne0_nat : q ≠ 0 := hq_prime.ne_zero
  have hq_ne0_Q : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne0_nat
  let qA : ZLoc45 q := (q : ZLoc45 q)
  have hqA_ne0 : qA ≠ 0 := by
    intro h0
    have hq0 : (qA : ℚ) = 0 := congrArg Subtype.val h0
    simp only [qA, Subring.coe_natCast] at hq0
    exact hq_ne0_Q hq0
  have : IsDomain (ZLoc45 q) :=
    Function.Injective.isDomain (ZLoc45 q).subtype Subtype.val_injective
  have hred_surj : Function.Surjective (redZLoc45 q) := by
    intro y
    exact ⟨(y.val : ZLoc45 q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hred_ker : ∀ c : ZLoc45 q, redZLoc45 q c = 0 → ∃ y : ZLoc45 q, c = qA * y := by
    intro c hc
    have hcden_nz : (c.1.den : ZMod q) ≠ 0 := fun h0 =>
      c.2 ((ZMod.natCast_eq_zero_iff c.1.den q).mp h0)
    have hc_eq : (c.1.num : ZMod q) * ((c.1.den : ZMod q))⁻¹ = 0 := hc
    have hcnum_zero : (c.1.num : ZMod q) = 0 := by
      rcases mul_eq_zero.mp hc_eq with h0 | h0
      · exact h0
      · exact absurd h0 (inv_ne_zero hcden_nz)
    have hdvd : (q : ℤ) ∣ c.1.num := (ZMod.intCast_zmod_eq_zero_iff_dvd c.1.num q).mp hcnum_zero
    rcases hdvd with ⟨m, hm⟩
    let yQ : ℚ := Rat.divInt m (c.1.den : ℤ)
    have hy_dvd : yQ.den ∣ c.1.den := Int.natCast_dvd_natCast.mp (Rat.den_dvd m (c.1.den : ℤ))
    have hy_mem : yQ ∈ ZLoc45 q := fun hq => c.2 (dvd_trans hq hy_dvd)
    refine ⟨⟨yQ, hy_mem⟩, Subtype.ext ?_⟩
    have hcdenQ : (c.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.1.den_nz
    calc (c : ℚ)
        = (c.1.num : ℚ) / (c.1.den : ℚ) := (Rat.num_div_den c.1).symm
      _ = (((q : ℤ) * m : ℤ) : ℚ) / (c.1.den : ℚ) := by rw [hm]
      _ = (q : ℚ) * ((m : ℚ) / ((c.1.den : ℤ) : ℚ)) := by push_cast; ring
      _ = (q : ℚ) * yQ := by dsimp only [yQ]; rw [Rat.divInt_eq_div]
      _ = ((qA * ⟨yQ, hy_mem⟩ : ZLoc45 q) : ℚ) := by simp [qA, Subring.coe_mul]
  have hpoly_ker : ∀ p : Polynomial (ZLoc45 q), p.map (redZLoc45 q) = 0 →
      ∃ p' : Polynomial (ZLoc45 q), p = Polynomial.C qA * p' := by
    intro p hp
    have hcoeff : ∀ i : ℕ, ∃ y : ZLoc45 q, p.coeff i = qA * y := by
      intro i
      apply hred_ker
      rw [← Polynomial.coeff_map, hp, Polynomial.coeff_zero]
    choose y hy using hcoeff
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (y i) * Polynomial.X ^ i, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← Polynomial.C_mul, ← hy i]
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
  have hclear_poly : ∀ pQ : Polynomial ℚ, ∃ (m : ℕ) (pA : Polynomial (ZLoc45 q)),
      pA.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ m) * pQ := by
    intro pQ
    let m : ℕ := (Finset.range (pQ.natDegree + 1)).sup (fun i => (pQ.coeff i).den.factorization q)
    let c : ℕ → ZLoc45 q := fun i =>
      if hi : i ∈ Finset.range (pQ.natDegree + 1) then
        ⟨(q : ℚ) ^ m * pQ.coeff i,
          hpow_mem (pQ.coeff i) m
            (Finset.le_sup (f := fun j => (pQ.coeff j).den.factorization q) hi)⟩
      else 0
    refine ⟨m, ∑ i ∈ Finset.range (pQ.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow pQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Subring.coe_subtype, c, dif_pos hi, Polynomial.C_mul, mul_assoc]
  set c₁_bar : ZMod q := redZLoc45 q c₁
  set c₀_bar : ZMod q := redZLoc45 q c₀
  set r₀_bar : ZMod q := redZLoc45 q r₂
  set y₂_bar : ZMod q := redZLoc45 q y₂
  set a₀_bar : Polynomial (ZMod q) := a₀.map (redZLoc45 q)
  have hqA_mod : redZLoc45 q qA = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hqk_mod : redZLoc45 q (qA ^ k) = 0 := by
    rw [map_pow, hqA_mod, zero_pow (by omega)]
  have ha₀_bar_eq : a₀_bar = -Polynomial.C c₁_bar * Polynomial.X + Polynomial.C c₀_bar := by
    dsimp only [a₀_bar]
    rw [ha₀_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    change Polynomial.C (redZLoc45 q ((q : ZLoc45 q) ^ k)) * Polynomial.X ^ 2 -
        Polynomial.C c₁_bar * Polynomial.X + Polynomial.C c₀_bar = _
    rw [show redZLoc45 q ((q : ZLoc45 q) ^ k) = 0 from hqk_mod, Polynomial.C_0, zero_mul, zero_sub,
      neg_mul]
  have ha₀_bar_nz : a₀_bar ≠ 0 := by
    intro h0
    have hcoeff1 := congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) h0
    rw [ha₀_bar_eq, ← Polynomial.C_neg] at hcoeff1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      one_ne_zero, ite_false, ite_true, add_zero, Polynomial.coeff_zero, neg_eq_zero] at hcoeff1
    exact hc₁_nz hcoeff1
  have hc₀_bar_eq : c₀_bar = c₁_bar * r₀_bar := by
    rw [hr₂_mod, mul_left_comm, mul_inv_cancel₀ hc₁_nz, mul_one]
  have ha₀_bar_fac : a₀_bar = -Polynomial.C c₁_bar * (Polynomial.X - Polynomial.C r₀_bar) := by
    rw [ha₀_bar_eq, hc₀_bar_eq, Polynomial.C_mul]
    ring
  set b₁ : ℚ := b.coeff 1
  set b₀ : ℚ := b.coeff 0
  have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X +
      Polynomial.C (a.coeff 0) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · rcases eq_or_ne n 2 with rfl | hn2
        · have hlc : a.coeff 2 = 1 := by
            simpa [Polynomial.leadingCoeff, hdeg] using hab.1.leadingCoeff
          simp [hlc]
        · have hlt : a.natDegree < n := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            hn0, hn1.symm, hn2]
  have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
    have hdegb : b.degree < (2 : WithBot ℕ) := by
      have hdega : a.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hab.1.ne_zero, hdeg]; rfl
      rw [← hdega]; exact hab.2.2.1
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [b₀]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [b₁]
      · have hn2 : 2 ≤ n := by omega
        have hcoeff0 : b.coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdegb (by exact_mod_cast hn2))
        rw [hcoeff0]
        simp [Polynomial.coeff_X, Polynomial.coeff_C, hn0, hn1.symm]
  set a₀Q : Polynomial ℚ := a₀.map (ZLoc45 q).subtype
  have ha₀Q_coeff : a₀Q = Polynomial.C ((q : ℚ) ^ k) * Polynomial.X ^ 2 -
      Polynomial.C (c₁ : ℚ) * Polynomial.X + Polynomial.C (c₀ : ℚ) := by
    dsimp only [a₀Q]
    rw [ha₀_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Subring.coe_subtype, Subring.coe_pow, Subring.coe_natCast]
  have ha₀Q_eq : a₀Q = Polynomial.C ((q : ℚ) ^ k) * a := by
    rw [ha₀Q_coeff, hc₁_eq, hc₀_eq]
    conv_rhs => rw [ha_eq]
    simp only [Polynomial.C_mul]
    ring
  have ha_of_a₀Q : a = Polynomial.C (((q : ℚ) ^ k)⁻¹) * a₀Q := by
    rw [ha₀Q_eq, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero k hq_ne0_Q),
      Polynomial.C_1, one_mul]
  set Isat : Ideal (CoordRing45Loc q) := Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b)
  set Ibarsat : Ideal (CoordRing45Loc q) :=
      Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b))
  have ha₀_in_Isat : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈ Isat := by
    rw [Ideal.mem_comap,
      show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a₀Q, 0⟩ by simp [coordRing45LocToQ, a₀Q],
      ha₀Q_eq,
      show (⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ : CoordRing45 ℚ) =
        ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ by apply QuadraticAlgebra.ext <;> simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  have ha₀_in_Ibarsat : (⟨a₀, 0⟩ : CoordRing45Loc q) ∈ Ibarsat := by
    rw [Ideal.mem_comap,
      show coordRing45LocToQ q ⟨a₀, 0⟩ = ⟨a₀Q, 0⟩ by simp [coordRing45LocToQ, a₀Q],
      ha₀Q_eq,
      show (⟨Polynomial.C ((q : ℚ) ^ k) * a, 0⟩ : CoordRing45 ℚ) =
        ⟨Polynomial.C ((q : ℚ) ^ k), 0⟩ * ⟨a, 0⟩ by apply QuadraticAlgebra.ext <;> simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  let z_im : Polynomial (ZLoc45 q) :=
    Polynomial.C (qA ^ k) * Polynomial.X + Polynomial.C (qA ^ k * r₂ - c₁)
  let z_re : Polynomial (ZLoc45 q) :=
    Polynomial.C (-qA ^ k * y₂) * Polynomial.X +
      Polynomial.C ((c₁ - qA ^ k * r₂) * y₂ + e_rem)
  let z_A : CoordRing45Loc q := ⟨z_re, z_im⟩
  let z_A' : CoordRing45Loc q := ⟨z_re, -z_im⟩
  let z_imQ : Polynomial ℚ := z_im.map (ZLoc45 q).subtype
  let z_reQ : Polynomial ℚ := z_re.map (ZLoc45 q).subtype
  have hz_reQ_eq : z_reQ = -z_imQ * b + Polynomial.C b₁ * a₀Q := by
    dsimp only [z_reQ, z_imQ, z_re, z_im]
    rw [ha₀Q_coeff]
    conv_rhs => rw [hb_eq]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    simp only [map_add (ZLoc45 q).subtype, map_sub (ZLoc45 q).subtype,
      map_neg (ZLoc45 q).subtype, map_mul (ZLoc45 q).subtype,
      map_pow (ZLoc45 q).subtype, map_natCast (ZLoc45 q).subtype,
      Subring.coe_subtype, qA, hy₂_eq, he_eq]
    simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg,
      Polynomial.C_pow]
    ring
  have hzA_mem : z_A ∈ Isat := by
    rw [Ideal.mem_comap]
    have hq_eq : coordRing45LocToQ q z_A =
        ⟨z_imQ, 0⟩ * ⟨-b, 1⟩ + ⟨Polynomial.C b₁, 0⟩ * ⟨a₀Q, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp [coordRing45LocToQ, z_A, z_reQ, z_imQ, hz_reQ_eq]
      · simp [coordRing45LocToQ, z_A, z_imQ]
    rw [hq_eq]
    have hmem1 : (⟨-b, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a b :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmem2 : (⟨a₀Q, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a b := by
      have := Ideal.mem_comap.mp ha₀_in_Isat
      simpa [coordRing45LocToQ, a₀Q] using this
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem1) (Ideal.mul_mem_left _ _ hmem2)
  have hzA'_mem : z_A' ∈ Ibarsat := by
    rw [Ideal.mem_comap]
    have hq_eq : coordRing45LocToQ q z_A' =
        ⟨-z_imQ, 0⟩ * ⟨-(-b), 1⟩ + ⟨Polynomial.C b₁, 0⟩ * ⟨a₀Q, 0⟩ := by
      apply QuadraticAlgebra.ext
      · simp [coordRing45LocToQ, z_A', z_reQ, z_imQ, hz_reQ_eq]
      · simp [coordRing45LocToQ, z_A', z_imQ]
    rw [hq_eq]
    have hmem1 : (⟨-(-b), 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a (-b) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmem2 : (⟨a₀Q, 0⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a (-b) := by
      have := Ideal.mem_comap.mp ha₀_in_Ibarsat
      simpa [coordRing45LocToQ, a₀Q] using this
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem1) (Ideal.mul_mem_left _ _ hmem2)
  have hz_im_mod : z_im.map (redZLoc45 q) = -Polynomial.C c₁_bar := by
    simp [z_im, hqA_mod, zero_pow (show k ≠ 0 by omega), c₁_bar]
  have hz_re_mod : z_re.map (redZLoc45 q) = Polynomial.C (c₁_bar * y₂_bar) := by
    simp [z_re, hqA_mod, zero_pow (show k ≠ 0 by omega), he_mod, c₁_bar, y₂_bar]
  refine ⟨ha₀_bar_nz, ?_⟩
  by_cases hy₂_0 : y₂_bar = 0
  · let pA : Polynomial (ZLoc45 q) := z_re ^ 2 - curvePoly45 (ZLoc45 q) * z_im ^ 2
    have hz_prod : z_A * z_A' = ⟨pA, 0⟩ := by
      apply QuadraticAlgebra.ext <;> simp [z_A, z_A', pA] <;> ring
    have hpA_mem : (⟨pA, 0⟩ : CoordRing45Loc q) ∈ Isat * Ibarsat :=
      hz_prod ▸ Ideal.mul_mem_mul hzA_mem hzA'_mem
    rcases hab.2.2.2 with ⟨qQ, hqQ⟩
    have hcurve_eq : curvePoly45 ℚ = b ^ 2 + a * qQ := by linear_combination hqQ
    let hQ : Polynomial ℚ :=
      Polynomial.C (b₁ ^ 2) * a₀Q - 2 * z_imQ * b * Polynomial.C b₁ -
        Polynomial.C (((q : ℚ) ^ k)⁻¹) * qQ * z_imQ ^ 2
    have hFQ : (curvePoly45 (ZLoc45 q)).map (ZLoc45 q).subtype = curvePoly45 ℚ := by
      simp [curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_pow]
    have hpQ_eq : pA.map (ZLoc45 q).subtype = a₀Q * hQ := by
      dsimp only [pA]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hFQ]
      change z_reQ ^ 2 - curvePoly45 ℚ * z_imQ ^ 2 = a₀Q * hQ
      rw [hz_reQ_eq, hcurve_eq, ha_of_a₀Q]
      dsimp only [hQ]
      rw [Polynomial.C_pow]
      ring
    obtain ⟨m, hA, hhA_eq⟩ := hclear_poly hQ
    have hpow_eq : Polynomial.C (qA ^ m) * pA = a₀ * hA := by
      apply Polynomial.map_injective (ZLoc45 q).subtype Subtype.val_injective
      simp only [Polynomial.map_mul, Polynomial.map_C, Subring.coe_subtype, Subring.coe_pow,
        Subring.coe_natCast, qA]
      change Polynomial.C ((q : ℚ) ^ m) * pA.map (ZLoc45 q).subtype =
          a₀Q * hA.map (ZLoc45 q).subtype
      rw [hpQ_eq, hhA_eq]
      ring
    have hex_h : ∃ h : Polynomial (ZLoc45 q), pA = a₀ * h := by
      have hind : ∀ (m : ℕ) (hA : Polynomial (ZLoc45 q)),
          Polynomial.C (qA ^ m) * pA = a₀ * hA → ∃ h : Polynomial (ZLoc45 q), pA = a₀ * h := by
        intro m
        induction m with
        | zero =>
          intro hA heq
          exact ⟨hA, by simpa using heq⟩
        | succ m ih =>
          intro hA heq
          have hmod0 : (a₀ * hA).map (redZLoc45 q) = 0 := by
            rw [← heq, Polynomial.map_mul, Polynomial.map_C, map_pow, map_natCast,
              ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m), Polynomial.C_0, zero_mul]
          rw [Polynomial.map_mul] at hmod0
          have hhA_mod0 : hA.map (redZLoc45 q) = 0 := by
            rcases mul_eq_zero.mp hmod0 with h0 | h0
            · exact absurd h0 ha₀_bar_nz
            · exact h0
          obtain ⟨hA', hhA'⟩ := hpoly_ker hA hhA_mod0
          have hcancel : Polynomial.C qA * (Polynomial.C (qA ^ m) * pA) =
              Polynomial.C qA * (a₀ * hA') := by
            calc Polynomial.C qA * (Polynomial.C (qA ^ m) * pA)
                = Polynomial.C (qA ^ (m + 1)) * pA := by rw [pow_succ', Polynomial.C_mul, mul_assoc]
              _ = a₀ * hA := heq
              _ = a₀ * (Polynomial.C qA * hA') := by rw [hhA']
              _ = Polynomial.C qA * (a₀ * hA') := by ring
          have hCq_ne0 : Polynomial.C qA ≠ 0 := Polynomial.C_ne_zero.mpr hqA_ne0
          exact ih hA' (mul_left_cancel₀ hCq_ne0 hcancel)
      exact hind m hA hpow_eq
    obtain ⟨h, hh_eq⟩ := hex_h
    have ha₀h_mem : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨h, 0⟩ ∈ Isat * Ibarsat := by
      have hprod : (⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨h, 0⟩ = ⟨pA, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp [hh_eq]
        · simp
      rw [hprod]
      exact hpA_mem
    set h_bar : Polynomial (ZMod q) := h.map (redZLoc45 q)
    have hF_mod : (curvePoly45 (ZLoc45 q)).map (redZLoc45 q) = 5 * polyF45 (ZMod q) := by
      simp [curvePoly45, polyF45, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_pow]
    have hpA_mod : pA.map (redZLoc45 q) = -Polynomial.C (5 * c₁_bar ^ 2) * polyF45 (ZMod q) := by
      dsimp only [pA]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, hF_mod,
        hz_re_mod, hz_im_mod, hy₂_0, mul_zero, Polynomial.C_0, zero_pow (by norm_num), zero_sub,
        neg_sq, ← Polynomial.C_pow, show (5 : Polynomial (ZMod q)) = Polynomial.C 5 from rfl,
        show Polynomial.C (5 * c₁_bar ^ 2) = Polynomial.C 5 * Polynomial.C (c₁_bar ^ 2) from
          Polynomial.C_mul]
      ring
    have hfac_prod : -Polynomial.C c₁_bar * (Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q)) =
        -Polynomial.C c₁_bar * ((Polynomial.X - Polynomial.C r₀_bar) * h_bar) := by
      calc -Polynomial.C c₁_bar * (Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q))
          = -Polynomial.C (5 * c₁_bar ^ 2) * polyF45 (ZMod q) := by
              rw [neg_mul, ← mul_assoc, ← Polynomial.C_mul, show c₁_bar * (5 * c₁_bar) =
                  5 * c₁_bar ^ 2 by ring,
                ← neg_mul]
        _ = pA.map (redZLoc45 q) := hpA_mod.symm
        _ = (a₀ * h).map (redZLoc45 q) := by rw [hh_eq]
        _ = a₀_bar * h_bar := by rw [Polynomial.map_mul]
        _ = -Polynomial.C c₁_bar * ((Polynomial.X - Polynomial.C r₀_bar) * h_bar) := by
              rw [ha₀_bar_fac, mul_assoc]
    have hneg_c1_ne0 : -Polynomial.C c₁_bar ≠ 0 :=
      neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hc₁_nz)
    have hfac_mod : Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q) =
        (Polynomial.X - Polynomial.C r₀_bar) * h_bar :=
      mul_left_cancel₀ hneg_c1_ne0 hfac_prod
    set μ : ZMod q := h_bar.eval r₀_bar
    have hμ_nz : μ ≠ 0 := by
      intro hμ
      have hdvd_h : Polynomial.X - Polynomial.C r₀_bar ∣ h_bar :=
        Polynomial.dvd_iff_isRoot.mpr hμ
      rcases hdvd_h with ⟨w, hw⟩
      have h5c1_nz : (5 : ZMod q) * c₁_bar ≠ 0 := mul_ne_zero h5_nz hc₁_nz
      have hdvd_sq : (Polynomial.X - Polynomial.C r₀_bar) * (Polynomial.X - Polynomial.C r₀_bar) ∣
          polyF45 (ZMod q) := by
        refine ⟨Polynomial.C ((5 * c₁_bar)⁻¹) * w, ?_⟩
        calc polyF45 (ZMod q)
            = Polynomial.C ((5 * c₁_bar)⁻¹) * (Polynomial.C (5 * c₁_bar) * polyF45 (ZMod q)) := by
                rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h5c1_nz, Polynomial.C_1,
                    one_mul]
          _ = Polynomial.C ((5 * c₁_bar)⁻¹) * ((Polynomial.X - Polynomial.C r₀_bar) * h_bar) := by
                rw [hfac_mod]
          _ = (Polynomial.X - Polynomial.C r₀_bar) * (Polynomial.X - Polynomial.C r₀_bar) *
                (Polynomial.C ((5 * c₁_bar)⁻¹) * w) := by
                rw [hw]; ring
      have hunit : IsUnit (Polynomial.X - Polynomial.C r₀_bar) :=
        hsf (Polynomial.X - Polynomial.C r₀_bar) hdvd_sq
      have hdeg0 : (Polynomial.X - Polynomial.C r₀_bar).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      exact one_ne_zero hdeg0
    have hsub_rt : (h_bar - Polynomial.C μ).IsRoot r₀_bar := by
      simp [Polynomial.IsRoot.def, μ]
    obtain ⟨s_bar, hs_bar⟩ := Polynomial.dvd_iff_isRoot.mpr hsub_rt
    obtain ⟨η, hη⟩ := hred_surj μ⁻¹
    obtain ⟨γ, hγ⟩ := hred_surj (-c₁_bar)⁻¹
    obtain ⟨s_A, hs_A⟩ := Polynomial.map_surjective (redZLoc45 q) hred_surj s_bar
    let u : CoordRing45Loc q :=
      ⟨Polynomial.C η, 0⟩ * (⟨h, 0⟩ - ⟨s_A, 0⟩ * ⟨Polynomial.C γ, 0⟩ * ⟨a₀, 0⟩)
    have hu_eq : u = ⟨Polynomial.C η * (h - s_A * Polynomial.C γ * a₀), 0⟩ := by
      apply QuadraticAlgebra.ext <;> simp [u]
    refine ⟨u, ?_, ?_⟩
    · apply QuadraticAlgebra.ext
      · change (u.re).map (redZLoc45 q) = 1
        rw [hu_eq]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, hη, hγ, hs_A]
        change Polynomial.C μ⁻¹ * (h_bar - s_bar * Polynomial.C (-c₁_bar)⁻¹ * a₀_bar) = 1
        rw [ha₀_bar_fac]
        have hinv1 : Polynomial.C (-c₁_bar)⁻¹ * (-Polynomial.C c₁_bar) = 1 := by
          rw [← Polynomial.C_neg, ← Polynomial.C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc₁_nz),
            Polynomial.C_1]
        calc Polynomial.C μ⁻¹ *
                (h_bar - s_bar * Polynomial.C (-c₁_bar)⁻¹ *
                  (-Polynomial.C c₁_bar * (Polynomial.X - Polynomial.C r₀_bar)))
            = Polynomial.C μ⁻¹ *
                (h_bar - (Polynomial.C (-c₁_bar)⁻¹ * (-Polynomial.C c₁_bar)) *
                  ((Polynomial.X - Polynomial.C r₀_bar) * s_bar)) := by ring
          _ = Polynomial.C μ⁻¹ * (h_bar - (h_bar - Polynomial.C μ)) := by
            rw [hinv1, one_mul, ← hs_bar]
          _ = Polynomial.C μ⁻¹ * Polynomial.C μ := by ring
          _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hμ_nz, Polynomial.C_1]
      · change (u.im).map (redZLoc45 q) = 0
        rw [hu_eq]
        simp
    · have hu_prod : (⟨a₀, 0⟩ : CoordRing45Loc q) * u =
          ⟨Polynomial.C η, 0⟩ *
            ((⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨h, 0⟩ -
              ⟨s_A * Polynomial.C γ, 0⟩ * ((⟨a₀, 0⟩ : CoordRing45Loc q) * ⟨a₀, 0⟩)) := by
        apply QuadraticAlgebra.ext
        · simp [u]; ring
        · simp [u]
      rw [hu_prod]
      exact Ideal.mul_mem_left _ _
        (Ideal.sub_mem _ ha₀h_mem
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha₀_in_Isat ha₀_in_Ibarsat)))
  · set lam : ZMod q := 2 * c₁_bar * y₂_bar
    have hlam_nz : lam ≠ 0 := mul_ne_zero (mul_ne_zero h2 hc₁_nz) hy₂_0
    obtain ⟨η, hη⟩ := hred_surj lam⁻¹
    let u : CoordRing45Loc q := ⟨Polynomial.C η, 0⟩ * (z_A + z_A')
    refine ⟨u, ?_, ?_⟩
    · apply QuadraticAlgebra.ext
      · have hsum_re : (z_A + z_A').re = 2 * z_re := by
          simp [z_A, z_A', two_mul]
        have hu_re : u.re = Polynomial.C η * (2 * z_re) := by
          simp [u, hsum_re]
        change (u.re).map (redZLoc45 q) = 1
        rw [hu_re, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
          Polynomial.map_C, hη, hz_re_mod]
        rw [show (2 : Polynomial (ZMod q)) = Polynomial.C 2 from rfl, ← Polynomial.C_mul,
          ← Polynomial.C_mul,
          show lam⁻¹ * (2 * (c₁_bar * y₂_bar)) = lam⁻¹ * lam by dsimp only [lam]; ring,
          inv_mul_cancel₀ hlam_nz, Polynomial.C_1]
      · have hsum_im : (z_A + z_A').im = 0 := by
          simp [z_A, z_A']
        have hu_im : u.im = 0 := by
          simp [u, hsum_im]
        change (u.im).map (redZLoc45 q) = 0
        rw [hu_im, Polynomial.map_zero]
    · have hu_prod : (⟨a₀, 0⟩ : CoordRing45Loc q) * u =
          ⟨Polynomial.C η, 0⟩ * (z_A * ⟨a₀, 0⟩ + ⟨a₀, 0⟩ * z_A') := by
        dsimp only [u]; ring
      rw [hu_prod]
      exact Ideal.mul_mem_left _ _
        (Ideal.add_mem _ (Ideal.mul_mem_mul hzA_mem ha₀_in_Ibarsat)
          (Ideal.mul_mem_mul ha₀_in_Isat hzA'_mem))

end SingmastersConjecture
