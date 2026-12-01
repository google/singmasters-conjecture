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
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Helpers

@[expose] public section

namespace SingmastersConjecture

open scoped Polynomial
open Polynomial (C X aeval)

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem eps_mod5_sq :
    let e1 : ZMod 5 → ZMod 5 := fun r => -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3)
    let e2 : ZMod 5 → ZMod 5 := fun r => r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3
    ((Finset.univ.filter (fun r => IsSquare (e1 r))).card ∈ ({1, 3} : Finset ℕ) ∧ ∀ r, e1 r ≠ 0) ∧
    ((Finset.univ.filter (fun r => IsSquare (e2 r))).card ∈ ({1, 3} : Finset ℕ) ∧ ∀ r, e2 r ≠ 0) ∧
    ((Finset.univ.filter (fun r => IsSquare (e1 r * e2 r))).card ∈ ({1, 3} : Finset ℕ) ∧
      ∀ r, e1 r * e2 r ≠ 0) := by decide
private theorem zmod5_quad_no_root_card : ∀ u v : ZMod 5, (∀ r : ZMod 5, r ^ 2 - u * r + v ≠ 0) →
    (Finset.univ.filter (fun r : ZMod 5 => IsSquare (r ^ 2 - u * r + v))).card ∉
      ({1, 3} : Finset ℕ) := by decide
private theorem zmod5_cubic_ne_zero : ∀ x₁ x₂ : ZMod 5, x₁ ≠ x₂ →
    -(x₁ ^ 3 + (x₁ + x₂) * x₁ ^ 2 + ((x₁ + x₂) ^ 2 - x₁ * x₂) * x₁ +
      ((x₁ + x₂) ^ 3 - 2 * (x₁ + x₂) * (x₁ * x₂))) ≠ 0 := by decide
private theorem zmod5_sq_mul : ∀ a d : ZMod 5, d ≠ 0 → (IsSquare (a * d ^ 2) ↔ IsSquare a) := by
  decide
private noncomputable def vp5Spec : SpecZ :=
  ⟨Ideal.span {(5 : ℤ)}, (Ideal.span_singleton_prime (by norm_num)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_five),
    Ideal.span_singleton_eq_bot.not.mpr (by norm_num)⟩
private noncomputable abbrev v5Q : Valuation ℚ ValG := vp5Spec.valuation ℚ
private theorem v5Q_int (n : ℤ) : v5Q (n : ℚ) ≤ 1 := val_int_le_one vp5Spec n
private theorem v5Q_5 : v5Q (5 : ℚ) = WithZero.exp (-1) := val_prime_self Nat.prime_five rfl
private theorem v5Q_2 : v5Q (2 : ℚ) = 1 := val_unit_of_not_dvd (p := 5) rfl (by norm_num)
private theorem v5Q_pow5 (k : ℕ) : v5Q ((5 : ℚ) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, v5Q_5, ← WithZero.exp_nsmul]; congr 1; simp
private theorem v5Q_int_lt (n : ℤ) : v5Q (n : ℚ) < 1 ↔ (n : ZMod 5) = 0 := by
  rw [show (n : ℚ) = algebraMap ℤ ℚ n from rfl, vp5Spec.valuation_of_algebraMap,
    vp5Spec.intValuation_lt_one_iff_mem]
  change n ∈ Ideal.span {(5 : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_cast
private theorem v5Q_int_eq1 (n : ℤ) : v5Q (n : ℚ) = 1 ↔ (n : ZMod 5) ≠ 0 :=
  ⟨fun h h0 => lt_irrefl _ (h ▸ (v5Q_int_lt n).mpr h0),
   fun h => (lt_or_eq_of_le (v5Q_int n)).resolve_left fun hlt => h ((v5Q_int_lt n).mp hlt)⟩
private theorem v5Q_of_mem {x : ℚ} (hx : x ∈ ZLoc45 5) : v5Q x = v5Q (x.num : ℚ) := by
  have hdn : ((x.den : ℤ) : ZMod 5) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff x.den 5).not.mpr hx
  conv_lhs => rw [← Rat.num_div_den x]
  rw [map_div₀, ← Int.cast_natCast, (v5Q_int_eq1 _).mpr hdn, div_one]
private theorem v5Q_le1_mem (x : ℚ) : v5Q x ≤ 1 ↔ x ∈ ZLoc45 5 := by
  change _ ↔ ¬ 5 ∣ x.den; by_cases hd : 5 ∣ x.den
  · have hden0 : ((x.den : ℤ) : ZMod 5) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff x.den 5).mpr hd
    have hnum_nz : (x.num : ZMod 5) ≠ 0 := fun h0 => by
      have h5n := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x.num 5).mp h0)
      have := Nat.dvd_gcd h5n hd; rw [x.reduced.gcd_eq_one] at this; omega
    have hgt1 : 1 < v5Q x := by
      conv_rhs => rw [← Rat.num_div_den x]
      rw [map_div₀, ← Int.cast_natCast, (v5Q_int_eq1 x.num).mpr hnum_nz, lt_div_iff₀
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff v5Q).mpr (by exact_mod_cast x.den_nz))), one_mul]
      exact (v5Q_int_lt _).mpr hden0
    exact ⟨fun hle => absurd (lt_of_lt_of_le hgt1 hle) (lt_irrefl _), fun h => absurd hd h⟩
  · rw [v5Q_of_mem hd]; exact ⟨fun _ => hd, fun _ => v5Q_int x.num⟩
private theorem v5Q_lt1_red0 {x : ℚ} (hlt : v5Q x < 1) :
    ∃ hx : x ∈ ZLoc45 5, redZLoc45 5 ⟨x, hx⟩ = 0 := by
  have hx := (v5Q_le1_mem x).mp hlt.le
  have hnum0 : (x.num : ZMod 5) = 0 := (v5Q_int_lt x.num).mp (v5Q_of_mem hx ▸ hlt)
  exact ⟨hx, by change (x.num : ZMod 5) * (x.den : ZMod 5)⁻¹ = 0; rw [hnum0, zero_mul]⟩
private theorem v5Q_eq1_red_ne {x : ℚ} (h1 : v5Q x = 1) :
    ∃ hx : x ∈ ZLoc45 5, redZLoc45 5 ⟨x, hx⟩ ≠ 0 :=
  have hx := (v5Q_le1_mem x).mp h1.le
  ⟨hx, mul_ne_zero ((v5Q_int_eq1 x.num).mp (v5Q_of_mem hx ▸ h1))
    (inv_ne_zero ((ZMod.natCast_eq_zero_iff x.den 5).not.mpr hx))⟩
private theorem v5Q_mul_pow5_eq1 {x : ℚ} {n : ℕ} (h : v5Q x = WithZero.exp (n : ℤ)) :
    v5Q ((5 : ℚ) ^ n * x) = 1 := by
  rw [map_mul, v5Q_pow5, h, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
private theorem v5Q_mul_pow5_le1 {x : ℚ} {n : ℕ} (h : v5Q x ≤ WithZero.exp (n : ℤ)) :
    v5Q ((5 : ℚ) ^ n * x) ≤ 1 := by
  rw [map_mul, v5Q_pow5]; exact le_trans (mul_le_mul_right h _)
    (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
private theorem v5Q_mul_pow5_lt1 {x : ℚ} {n : ℕ} (h : v5Q x < WithZero.exp (n : ℤ)) :
    v5Q ((5 : ℚ) ^ n * x) < 1 := by
  rw [map_mul, v5Q_pow5]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h (zero_lt_iff.mpr WithZero.exp_ne_zero))
    (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
private theorem mod5_clear_poly [Fact (Irreducible (polyF45 ℚ))] (φ : ZMod 5 → OK45 →+* ZMod 5)
    (hφ_θ : ∀ r : ZMod 5, φ r thetaO45 = r) (g : (ZLoc45 5)[X]) :
    ∃ C₀ D₀ : OK45, (C₀ : K45) / (D₀ : K45) = aeval theta45 (g.map (ZLoc45 5).subtype) ∧
      (∀ r : ZMod 5, φ r D₀ ≠ 0) ∧
      (∀ r : ZMod 5, φ r C₀ = φ r D₀ * (g.map (redZLoc45 5)).eval r) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨C₁, D₁, hCD₁, hD₁, hC₁⟩; rcases ihq with ⟨C₂, D₂, hCD₂, hD₂, hC₂⟩
    have hD₁K : (D₁ : K45) ≠ 0 := fun h0 => hD₁ 0 ((Subtype.ext h0 : D₁ = 0) ▸ map_zero _)
    have hD₂K : (D₂ : K45) ≠ 0 := fun h0 => hD₂ 0 ((Subtype.ext h0 : D₂ = 0) ▸ map_zero _)
    refine ⟨C₁ * D₂ + C₂ * D₁, D₁ * D₂, ?_,
      fun r => by rw [map_mul]; exact mul_ne_zero (hD₁ r) (hD₂ r),
      fun r => by
        simp only [Polynomial.map_add, Polynomial.eval_add, map_add, map_mul, hC₁, hC₂]; ring⟩
    rw [Polynomial.map_add, map_add, ← hCD₁, ← hCD₂]; push_cast; field_simp [hD₁K, hD₂K]
  | monomial n x =>
    let C₀ : OK45 := (x.1.num : OK45) * thetaO45 ^ n; let D₀ : OK45 := (x.1.den : OK45)
    have hd5 : (x.1.den : ZMod 5) ≠ 0 := fun h0 => x.2 ((ZMod.natCast_eq_zero_iff _ 5).mp h0)
    refine ⟨C₀, D₀, ?_, fun r => by simpa [D₀] using hd5, fun r => ?_⟩
    · rw [Polynomial.map_monomial, Polynomial.aeval_monomial, eq_ratCast]
      have hx : (x.1 : K45) = (x.1.num : K45) / (x.1.den : K45) :=
        eq_div_of_mul_eq (by simp [x.1.den_nz]) (by exact_mod_cast Rat.mul_den_eq_num x.1)
      dsimp only [C₀, D₀, Subring.coe_subtype]
      simp only [map_mul, map_intCast, map_natCast, map_pow]
      rw [show algebraMap OK45 K45 thetaO45 = theta45 from rfl, hx]; ring
    · rw [Polynomial.map_monomial, Polynomial.eval_monomial]
      simp only [C₀, D₀, map_mul, map_pow, map_natCast, map_intCast, hφ_θ]
      change (x.1.num : ZMod 5) * r ^ n = (x.1.den : ZMod 5) *
        (((x.1.num : ZMod 5) * (x.1.den : ZMod 5)⁻¹) * r ^ n)
      field_simp [hd5]
private theorem mod5_mk_scaled_deg2 {a : ℚ[X]} {s₁ s₂ : ℚ} (ha : a = X ^ 2 - C s₁ * X + C s₂)
    {n : ℕ} (hn1 : 1 ≤ n) (h1 : v5Q ((5 : ℚ) ^ n * s₁) ≤ 1) (h2 : v5Q ((5 : ℚ) ^ n * s₂) ≤ 1) :
    ∃ (g : (ZLoc45 5)[X]) (hc1 : (5 : ℚ) ^ n * s₁ ∈ ZLoc45 5) (hc0 : (5 : ℚ) ^ n * s₂ ∈ ZLoc45 5),
      g.map (ZLoc45 5).subtype = C ((5 : ℚ) ^ n) * a ∧
      ∀ r : ZMod 5, (g.map (redZLoc45 5)).eval r =
        -redZLoc45 5 ⟨(5 : ℚ) ^ n * s₁, hc1⟩ * r + redZLoc45 5 ⟨(5 : ℚ) ^ n * s₂, hc0⟩ := by
  rcases v5Q_lt1_red0 (show v5Q ((5 : ℚ) ^ n) < 1 by
    rw [v5Q_pow5, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega) with ⟨hc2, hc2_0⟩
  have hc1 := (v5Q_le1_mem _).mp h1; have hc0 := (v5Q_le1_mem _).mp h2
  let g : (ZLoc45 5)[X] := C ⟨(5 : ℚ) ^ n, hc2⟩ * X ^ 2 -
    C ⟨(5 : ℚ) ^ n * s₁, hc1⟩ * X + C ⟨(5 : ℚ) ^ n * s₂, hc0⟩
  refine ⟨g, hc1, hc0, ?_, fun r => by simp [g, hc2_0]⟩; rw [ha]; dsimp only [g]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Subring.coe_subtype, map_mul]; ring
theorem j45_mod5_nontrivial_unit_impossible [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45) (a b : ℚ[X]) (hred : IsReducedMumford45 a b)
    (η : K45) (hη : η ∈ ({-eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45)) (γ : K45) :
    (-5 : K45) ^ a.natDegree * aeval theta45 a ≠ η * γ ^ 2 := by
  intro heq; rcases five_splitting h_ok with
    ⟨v5K, π, φ, _, _, hφ_θ, hφ_ker, hv5K_span, _, hv5K_val_π, hv5K_five, _, _, hπ_factor⟩
  have hv5K_unit : ∀ (r : ZMod 5) (x : OK45), φ r x ≠ 0 → (v5K r).intValuation x = 1 :=
    fun r x hx => (v5K r).intValuation_eq_one_iff.mpr
      (by rwa [hv5K_span r, ← hφ_ker r, RingHom.mem_ker])
  let ε₁₀ : OK45 := thetaO45 ^ 4 + 2 * thetaO45 ^ 3 - 2 * thetaO45 ^ 2 - 4 * thetaO45 - 3
  let ε₂₀ : OK45 := thetaO45 ^ 4 + 2 * thetaO45 ^ 3 - 2 * thetaO45 ^ 2 - 5 * thetaO45 - 3
  have hε₁ : (ε₁₀ : K45) = eps1_45 := by simp only [ε₁₀, eps1_45]; push_cast [thetaO45]; rfl
  have hε₂ : (ε₂₀ : K45) = eps2_45 := by simp only [ε₂₀, eps2_45]; push_cast [thetaO45]; rfl
  have hφ1 : ∀ r, φ r (-ε₁₀) = -(r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 4 * r - 3) := fun r => by
    simp only [ε₁₀, map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ]
  have hφ2 : ∀ r, φ r ε₂₀ = r ^ 4 + 2 * r ^ 3 - 2 * r ^ 2 - 5 * r - 3 := fun r => by
    simp only [ε₂₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_θ]
  have hη_info : ∃ η₀ : OK45, (η₀ : K45) = η ∧ (∀ r : ZMod 5, φ r η₀ ≠ 0) ∧
      (Finset.univ.filter (fun r : ZMod 5 => IsSquare (φ r η₀))).card ∈ ({1, 3} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hη; rcases hη with rfl | rfl | rfl
    · exact ⟨-ε₁₀, by push_cast [hε₁]; rfl, fun r => by simpa only [hφ1] using eps_mod5_sq.1.2 r,
        by simpa only [hφ1] using eps_mod5_sq.1.1⟩
    · exact ⟨ε₂₀, hε₂, fun r => by simpa only [hφ2] using eps_mod5_sq.2.1.2 r,
        by simpa only [hφ2] using eps_mod5_sq.2.1.1⟩
    · exact ⟨-ε₁₀ * ε₂₀, by push_cast [hε₁, hε₂]; ring,
        fun r => by simpa only [map_mul, hφ1, hφ2] using eps_mod5_sq.2.2.2 r,
        by simpa only [map_mul, hφ1, hφ2] using eps_mod5_sq.2.2.1⟩
  rcases hη_info with ⟨η₀, hη₀_coe, hη₀_nz, hcard⟩
  let S : Finset (ZMod 5) := Finset.univ.filter (fun r : ZMod 5 => IsSquare (φ r η₀))
  change S.card ∈ ({1, 3} : Finset ℕ) at hcard; have hodd : ∀ (r : ZMod 5) (c d : OK45) (γ' : K45),
      φ r c ≠ 0 → φ r d ≠ 0 → (5 : K45) * ((c : K45) / (d : K45)) ≠ η * γ' ^ 2 :=
    fun r c d γ' hc hd h5eq => by
      have hval := congrArg ((v5K r).valuation K45) h5eq
      have hv_coe : ∀ x : OK45, (v5K r).valuation K45 (x : K45) = (v5K r).intValuation x :=
        (v5K r).valuation_of_algebraMap
      rw [map_mul, map_div₀, show (v5K r).valuation K45 (5 : K45) = WithZero.exp (-1) by
          simpa using hv_coe 5 ▸ hv5K_five r,
        hv_coe c, hv_coe d, hv5K_unit r c hc, hv5K_unit r d hd, div_one, mul_one, map_mul,
        ← hη₀_coe, hv_coe η₀, hv5K_unit r η₀ (hη₀_nz r), one_mul, map_pow] at hval
      have := (isSquare_exp_iff (-1)).mp ⟨(v5K r).valuation K45 γ', by simpa [sq] using hval⟩; omega
  have heven : ∀ (r : ZMod 5) (c d : OK45) (γ' : K45), φ r c ≠ 0 → φ r d ≠ 0 →
      (c : K45) / (d : K45) = η * γ' ^ 2 → (IsSquare (φ r c * φ r d) ↔ IsSquare (φ r η₀)) := by
    intro r c d γ' hc hd hcd
    have hdK : (d : K45) ≠ 0 := fun h0 => hd ((Subtype.ext h0 : d = 0) ▸ map_zero _)
    have hγ'_ne : γ' ≠ 0 := fun h0 => div_ne_zero (show (c : K45) ≠ 0 from
      fun h => hc ((Subtype.ext h : c = 0) ▸ map_zero _)) hdK (by rw [hcd, h0]; norm_num)
    rcases IsFractionRing.div_surjective (A := OK45) γ' with ⟨x, y, hy_mem, hxy⟩
    have hy_ne : y ≠ 0 := nonZeroDivisors.ne_zero hy_mem
    have hyK : (y : K45) ≠ 0 := fun h0 => hy_ne (Subtype.ext h0)
    have hO_eq : c * y ^ 2 = d * η₀ * x ^ 2 := IsFractionRing.injective OK45 K45 <| by
      simp only [map_mul, map_pow, ← NumberField.RingOfIntegers.coe_eq_algebraMap, hη₀_coe]
      rw [show γ' = (x : K45) / (y : K45) by
        simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hxy.symm] at hcd
      field_simp [hdK, hyK] at hcd; linear_combination hcd
    rcases hπ_factor r x (fun h0 => hγ'_ne (by rw [← hxy, h0, map_zero, zero_div]))
      with ⟨n₁, p, hp, rfl⟩
    rcases hπ_factor r y hy_ne with ⟨n₂, q, hq, rfl⟩
    have hpow : π r ^ (2 * n₂) * (c * q ^ 2) = π r ^ (2 * n₁) * (d * η₀ * p ^ 2) := by
      have hsq : ∀ (k : ℕ) (z : OK45), (π r ^ k * z) ^ 2 = π r ^ (2 * k) * z ^ 2 := fun k z => by
        rw [mul_pow, ← pow_mul, mul_comm 2]
      rw [hsq, hsq] at hO_eq; linear_combination hO_eq
    have hn_eq : n₁ = n₂ := by
      have hv := congrArg (v5K r).intValuation hpow
      rw [map_mul (v5K r).intValuation (π r ^ (2 * n₂)),
        map_mul (v5K r).intValuation (π r ^ (2 * n₁)), map_pow, map_pow, hv5K_val_π r r, if_pos rfl,
        hv5K_unit r _ (by rw [map_mul, map_pow]; exact mul_ne_zero hc (pow_ne_zero 2 hq)),
        hv5K_unit r _ (by rw [map_mul, map_mul, map_pow]
                          exact mul_ne_zero (mul_ne_zero hd (hη₀_nz r)) (pow_ne_zero 2 hp)),
        mul_one, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at hv
      have := WithZero.exp_injective hv
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj, Nat.cast_inj] at this; omega
    subst hn_eq
    have hπ_ne : π r ≠ 0 := Ideal.span_singleton_eq_bot.not.mp (hv5K_span r ▸ (v5K r).ne_bot)
    have hmod := congrArg (φ r) (mul_left_cancel₀ (pow_ne_zero _ hπ_ne) hpow)
    simp only [map_mul, map_pow] at hmod; rw [← zmod5_sq_mul _ (φ r q) hq,
      show φ r c * φ r d * φ r q ^ 2 = φ r η₀ * (φ r d * φ r p) ^ 2 by
        linear_combination φ r d * hmod, zmod5_sq_mul _ _ (mul_ne_zero hd hp)]
  let sub5 : ZLoc45 5 →+* ℚ := (ZLoc45 5).subtype; let red5 : ZLoc45 5 →+* ZMod 5 := redZLoc45 5
  have hlhs_ne : (-5 : K45) ^ a.natDegree * aeval theta45 a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (aeval_theta45_ne_zero_of_monic_deg_le_two hred.1 hred.2.1)
  have hη_ne : η ≠ 0 := fun h0 => hlhs_ne (by rw [heq, h0, zero_mul])
  have hγ_ne : γ ≠ 0 := fun h0 => hlhs_ne (by rw [heq, h0, zero_pow (by norm_num), mul_zero])
  have hkill_odd : ∀ (g : (ZLoc45 5)[X]) (h : ℚ[X]) (r₀ : ZMod 5), (g.map red5).eval r₀ ≠ 0 →
      polyF45 ℚ ∣ C ((-5 : ℚ) ^ a.natDegree) * a * (C 5 * g.map sub5) - h ^ 2 → False := by
    rintro g h r₀ hgr₀ ⟨w, hw⟩; have haev := congrArg (aeval theta45) hw
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, eq_ratCast, aeval_theta45_polyF45,
      zero_mul] at haev
    have hprod_sq : ((-5 : K45) ^ a.natDegree * aeval theta45 a) *
        ((5 : K45) * aeval theta45 (g.map sub5)) = (aeval theta45 h) ^ 2 := by
      push_cast at haev; linear_combination haev
    rw [heq] at hprod_sq
    have h5g : (5 : K45) * aeval theta45 (g.map sub5) = η * (aeval theta45 h / (η * γ)) ^ 2 := by
      field_simp [hη_ne, hγ_ne]; linear_combination hprod_sq
    rcases mod5_clear_poly φ hφ_θ g with ⟨C₀, D₀, hCD, hD, hC⟩
    exact hodd r₀ C₀ D₀ _ (by rw [hC]; exact mul_ne_zero (hD r₀) hgr₀) (hD r₀) (hCD ▸ h5g)
  have hkill_even : ∀ (c : ℚ) (g : (ZLoc45 5)[X]), c ≠ 0 →
      C ((-5 : ℚ) ^ a.natDegree) * a = C (c ^ 2) * g.map sub5 →
      ((∀ r : ZMod 5, (g.map red5).eval r ≠ 0 → (r ∈ S ↔ IsSquare ((g.map red5).eval r))) → False) →
      False := fun c g hc ha_eq hexcl => by
    have haev := congrArg (aeval theta45) ha_eq
    simp only [map_mul, map_pow, Polynomial.aeval_C, eq_ratCast] at haev
    have hcK : (c : K45) ≠ 0 := fun h0 => hc (Rat.cast_injective (α := K45) (by simpa using h0))
    have hg_eq : aeval theta45 (g.map sub5) = η * ((c : K45)⁻¹ * γ) ^ 2 := by
      field_simp [hcK]; rw [← heq]; push_cast at haev ⊢; linear_combination -haev
    rcases mod5_clear_poly φ hφ_θ g with ⟨C₀, D₀, hCD, hD, hC⟩; rw [← hCD] at hg_eq
    refine hexcl fun r hv => ?_
    have hev := heven r C₀ D₀ _ (by rw [hC]; exact mul_ne_zero (hD r) hv) (hD r) hg_eq
    have hsq : IsSquare (φ r C₀ * φ r D₀) ↔ IsSquare ((g.map red5).eval r) := by
      rw [show φ r C₀ * φ r D₀ = (g.map red5).eval r * (φ r D₀) ^ 2 by rw [hC]; ring]
      exact zmod5_sq_mul _ _ (hD r)
    simpa [S] using hev.symm.trans hsq
  have hconst_excl : ∀ v₀ : ZMod 5, (∀ r : ZMod 5, r ∈ S ↔ IsSquare v₀) → False := fun v₀ hS =>
    (em (IsSquare v₀)).elim
      (fun h => absurd ((show S = Finset.univ by ext r; simp [hS r, h]) ▸ hcard) (by decide))
      (fun h => absurd ((show S = ∅ by ext r; simp [hS r, h]) ▸ hcard) (by decide))
  have hdeg_le := hred.2.1; interval_cases hdeg : a.natDegree
  · exact hkill_even 1 1 one_ne_zero
      (by rw [Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg]; simp)
      (fun hS => hconst_excl 1 fun r => by simpa using hS r (by simp))
  · rcases reduced_mumford_deg1 hred hdeg with ⟨ha_eq, _, hy₀_sq⟩
    set u := -a.coeff 0; set y₀ := b.coeff 0; by_cases hu_le : v5Q u ≤ 1
    · have hu_mem := (v5Q_le1_mem u).mp hu_le; let g : (ZLoc45 5)[X] := C ⟨u, hu_mem⟩ - X
      let ubar := red5 ⟨u, hu_mem⟩; let r₀ : ZMod 5 := if ubar = 0 then 1 else 0
      refine hkill_odd g (C 5 * g.map sub5) r₀ ?_ ⟨0, ?_⟩
      · simp only [g, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, r₀]; split_ifs with h0 <;> simp [ubar, h0]
      · rw [ha_eq]; dsimp only [g, sub5]
        simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Subring.coe_subtype,
          pow_one, mul_zero, map_neg, map_ofNat]; ring
    · rcases val_gt1_exp (lt_of_not_ge hu_le) with ⟨n, hn1, hn_exp⟩
      have hy_val : v5Q (y₀ ^ 2) = WithZero.exp (5 * (n : ℤ) - 1) := by
        have h5u5 : v5Q (5 * u ^ 5) = WithZero.exp (5 * (n : ℤ) - 1) := by
          rw [map_mul, v5Q_5, map_pow, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1
        have hlt : v5Q (-25 * u ^ 3 + 20 * u + 25) < v5Q (5 * u ^ 5) := by
          rw [h5u5]; refine lt_of_le_of_lt (v5Q.map_add _ _) (max_lt
            (lt_of_le_of_lt (v5Q.map_add _ _) (max_lt ?_ ?_)) ?_)
          · rw [map_mul, Valuation.map_neg, show v5Q 25 = WithZero.exp (-2) from v5Q_pow5 2,
              map_pow, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
            simp; omega
          · rw [map_mul, show v5Q 20 = WithZero.exp (-1) by
              rw [show (20 : ℚ) = (4 : ℕ) * 5 by norm_num, map_mul,
                val_unit_of_not_dvd (p := 5) rfl (by norm_num), one_mul, v5Q_5],
              hn_exp, ← WithZero.exp_add, WithZero.exp_lt_exp]; omega
          · rw [show v5Q 25 = WithZero.exp (-2) from v5Q_pow5 2, WithZero.exp_lt_exp]; omega
        rw [hy₀_sq, show 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) =
          5 * u ^ 5 + (-25 * u ^ 3 + 20 * u + 25) by ring,
          Valuation.map_add_eq_of_lt_left v5Q hlt, h5u5]
      have ⟨d, hd⟩ := (isSquare_exp_iff (5 * (n : ℤ) - 1)).mp
        ⟨v5Q y₀, by rw [← sq, ← map_pow, hy_val]⟩
      obtain ⟨k, hn_eq⟩ : ∃ k : ℕ, n = 2 * k + 1 := ⟨(n - 1) / 2, by omega⟩
      rcases v5Q_eq1_red_ne (v5Q_mul_pow5_eq1 hn_exp) with ⟨hu₀_mem, hv₀_ne⟩
      rcases v5Q_lt1_red0 (show v5Q ((5 : ℚ) ^ n) < 1 by
        rw [v5Q_pow5, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega) with ⟨h5n_mem, h5n_red0⟩
      let g : (ZLoc45 5)[X] := C ⟨(5 : ℚ) ^ n * u, hu₀_mem⟩ - C ⟨(5 : ℚ) ^ n, h5n_mem⟩ * X
      have h5n : (5 : ℚ) ^ n = 5 * ((5 : ℚ) ^ k) ^ 2 := by
        rw [hn_eq, pow_add, pow_one, two_mul, pow_add]; ring
      have h5k_ne : (5 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      refine hkill_even ((5 : ℚ) ^ k)⁻¹ g (inv_ne_zero h5k_ne) ?_ fun hS =>
        hconst_excl (red5 ⟨(5 : ℚ) ^ n * u, hu₀_mem⟩) fun r => ?_
      · rw [ha_eq]; dsimp only [g, sub5]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Subring.coe_subtype, pow_one, map_mul]
        rw [show C (-5 : ℚ) = -C (((5 : ℚ) ^ k)⁻¹ ^ 2 * (5 : ℚ) ^ n) by
          rw [← map_neg, show (-5 : ℚ) = -(((5 : ℚ) ^ k)⁻¹ ^ 2 * (5 : ℚ) ^ n) by
            rw [h5n]; field_simp [h5k_ne]], map_mul]; ring
      · have hev : (g.map red5).eval r = red5 ⟨(5 : ℚ) ^ n * u, hu₀_mem⟩ := by
          simp [g, red5, h5n_red0]
        simpa [hev] using hS r (hev ▸ hv₀_ne)
  · rcases reduced_mumford_deg2 hred hdeg with ⟨ha_eq, hb_eq, hdiv_exact, hrem1, hrem0⟩
    set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
    by_cases hnonint : 1 < v5Q s₁ ∨ 1 < v5Q s₂
    · have hscale_odd : ∀ (m : ℕ) (g : (ZLoc45 5)[X]) (r₀ : ZMod 5),
          g.map sub5 = C ((5 : ℚ) ^ (2 * m + 1)) * a → (g.map red5).eval r₀ ≠ 0 → False := by
        intro m g r₀ hg_eq hgr₀
        let n := 2 * m + 1; have h5m_ne : (5 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have h5n : (5 : ℚ) ^ n = 5 * ((5 : ℚ) ^ m) ^ 2 := by
          dsimp only [n]; rw [pow_add, pow_one, two_mul, pow_add]; ring
        refine hkill_odd g (C (5 * ((5 : ℚ) ^ m)⁻¹) * g.map sub5) r₀ hgr₀ ⟨0, ?_⟩
        rw [hg_eq, mul_zero]
        have hc : ((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n = (5 * ((5 : ℚ) ^ m)⁻¹ * (5 : ℚ) ^ n) ^ 2 := by
          rw [h5n]; field_simp [h5m_ne]
        have hC : C (((-5 : ℚ) ^ 2) * 5 * (5 : ℚ) ^ n -
            (5 * ((5 : ℚ) ^ m)⁻¹ * (5 : ℚ) ^ n) ^ 2) = 0 := by rw [hc, sub_self, map_zero]
        dsimp only [n] at hC; simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hC ⊢
        linear_combination a ^ 2 * hC
      by_cases hs2_dom : v5Q s₁ < v5Q s₂
      · rcases val_gt1_exp (hnonint.elim (fun h => lt_trans h hs2_dom) id) with ⟨n, hn1, hn_exp⟩
        have hc1_lt := v5Q_mul_pow5_lt1 (hn_exp ▸ hs2_dom); have hc0_eq1 := v5Q_mul_pow5_eq1 hn_exp
        rcases mod5_mk_scaled_deg2 ha_eq hn1 hc1_lt.le hc0_eq1.le with ⟨g, hc1, hc0, hg_map, hg_ev⟩
        rcases v5Q_lt1_red0 hc1_lt with ⟨_, hc1_0⟩; rcases v5Q_eq1_red_ne hc0_eq1 with ⟨_, hv₀_ne⟩
        have hg_c : ∀ r : ZMod 5, (g.map red5).eval r = red5 ⟨(5 : ℚ) ^ n * s₂, hc0⟩ := fun r => by
          simpa [red5, hc1_0] using hg_ev r
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨m, hm⟩
        · have h5k_ne : (5 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
          refine hkill_even (5 * ((5 : ℚ) ^ k)⁻¹) g
            (mul_ne_zero (by norm_num) (inv_ne_zero h5k_ne)) ?_ fun hS =>
            hconst_excl _ fun r => by simpa [hg_c r] using hS r (hg_c r ▸ hv₀_ne)
          rw [hg_map, ← mul_assoc, ← Polynomial.C_mul]; congr 1; congr 1
          rw [show (5 : ℚ) ^ n = ((5 : ℚ) ^ k) ^ 2 by rw [hk, pow_add]; ring]; field_simp [h5k_ne]
        · exact hscale_odd m g 0 (hm ▸ hg_map) (hg_c 0 ▸ hv₀_ne)
      · have hs2_le : v5Q s₂ ≤ v5Q s₁ := le_of_not_gt hs2_dom
        have hs1_gt1 : 1 < v5Q s₁ := hnonint.elim id fun h => lt_of_lt_of_le h hs2_le
        rcases val_gt1_exp hs1_gt1 with ⟨n, hn1, hn_exp⟩
        have hvb1_sq := (s1_dominant_b1_sq v5Q v5Q_int v5Q_2
          (by rw [v5Q_5]; exact WithZero.exp_ne_zero) hs1_gt1 hs2_le (by
            rw [v5Q_5, hn_exp, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
          hrem1 hrem0).2.2
        have ⟨d, hd⟩ := (isSquare_exp_iff (3 * (n : ℤ) - 1)).mp ⟨v5Q b₁, by
          rw [← sq, hvb1_sq, v5Q_5, hn_exp, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1⟩
        obtain ⟨m, hm⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
        have hc1_eq1 := v5Q_mul_pow5_eq1 hn_exp
        rcases mod5_mk_scaled_deg2 ha_eq hn1 hc1_eq1.le (v5Q_mul_pow5_le1 (hn_exp ▸ hs2_le))
          with ⟨g, hc1, hc0, hg_map, hg_ev⟩
        rcases v5Q_eq1_red_ne hc1_eq1 with ⟨_, hc1_ne⟩
        let c0bar := red5 ⟨(5 : ℚ) ^ n * s₂, hc0⟩; let r₀ : ZMod 5 := if c0bar = 0 then 1 else 0
        refine hscale_odd m g r₀ (hm ▸ hg_map) ?_
        rw [hg_ev r₀]; dsimp only [r₀]; split_ifs with h0 <;> simp [red5, c0bar, h0, hc1_ne]
    · push Not at hnonint; let Ss₁ : ZLoc45 5 := ⟨s₁, (v5Q_le1_mem s₁).mp hnonint.1⟩
      let Ss₂ : ZLoc45 5 := ⟨s₂, (v5Q_le1_mem s₂).mp hnonint.2⟩
      let s₁bar := red5 Ss₁; let s₂bar := red5 Ss₂
      let ga : (ZLoc45 5)[X] := X ^ 2 - C Ss₁ * X + C Ss₂
      have hga_map : ga.map sub5 = a := by rw [ha_eq]; simp [ga, sub5, Ss₁, Ss₂]
      have hga_eval : ∀ r : ZMod 5, (ga.map red5).eval r = r ^ 2 - s₁bar * r + s₂bar := fun r => by
        simp [ga, s₁bar, s₂bar]
      by_cases hroot : ∃ x₁ : ZMod 5, x₁ ^ 2 - s₁bar * x₁ + s₂bar = 0
      · rcases hroot with ⟨x₁, hx₁⟩; let x₂ := s₁bar - x₁; by_cases hx_eq : x₂ = x₁
        · have hs1_eq : s₁bar = 2 * x₁ := by linear_combination hx_eq
          have hs2_eq : s₂bar = x₁ ^ 2 := by rw [hs1_eq] at hx₁; linear_combination hx₁
          refine hkill_even 5 ga (by norm_num) (by rw [hga_map]; norm_num) fun hS => ?_
          have hsub : Finset.univ.erase x₁ ⊆ S := fun r hr => by
            have hsq : (ga.map red5).eval r = (r - x₁) ^ 2 := by rw [hga_eval, hs1_eq, hs2_eq]; ring
            exact (hS r (hsq ▸ pow_ne_zero 2 (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1))).mpr
              ⟨r - x₁, by rw [hsq, sq]⟩
          have hcard4 : 4 ≤ S.card := (show (Finset.univ.erase x₁).card = 4 by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x₁)]; decide) ▸ Finset.card_le_card hsub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcard; omega
        · have hb_lt1 : v5Q b₁ < 1 ∧ v5Q b₀ < 1 := by
            by_contra hnot
            rcases val_ge1_exp (show 1 ≤ max (v5Q b₁) (v5Q b₀) by
              by_contra hlt; push Not at hlt
              exact hnot ⟨lt_of_le_of_lt (le_max_left _ _) hlt,
                lt_of_le_of_lt (le_max_right _ _) hlt⟩) with ⟨k, hmax_exp⟩
            let b₁t := (5 : ℚ) ^ k * b₁; let b₀t := (5 : ℚ) ^ k * b₀; let Sb₁ : ZLoc45 5 :=
              ⟨b₁t, (v5Q_le1_mem _).mp (v5Q_mul_pow5_le1 (hmax_exp ▸ le_max_left _ _))⟩
            let Sb₀ : ZLoc45 5 :=
              ⟨b₀t, (v5Q_le1_mem _).mp (v5Q_mul_pow5_le1 (hmax_exp ▸ le_max_right _ _))⟩
            let b₁bar := red5 Sb₁; let b₀bar := red5 Sb₀
            have hnz : b₁bar ≠ 0 ∨ b₀bar ≠ 0 := (le_total (v5Q b₀) (v5Q b₁)).elim
              (fun h => Or.inl (v5Q_eq1_red_ne (v5Q_mul_pow5_eq1 (max_eq_left h ▸ hmax_exp))).2)
              (fun h => Or.inr (v5Q_eq1_red_ne (v5Q_mul_pow5_eq1 (max_eq_right h ▸ hmax_exp))).2)
            have h5p : (5 : ℚ) ^ (2 * k + 1) = 5 * ((5 : ℚ) ^ k) ^ 2 := by
              rw [pow_add, pow_one, mul_comm 2 k, pow_mul]; ring
            have heq1_loc : Sb₁ ^ 2 * Ss₁ + 2 * Sb₁ * Sb₀ = (5 : ZLoc45 5) ^ (2 * k + 1) *
                (Ss₁ ^ 4 - 3 * Ss₁ ^ 2 * Ss₂ - 5 * Ss₁ ^ 2 + Ss₂ ^ 2 + 5 * Ss₂ + 4) := by
              apply Subring.subtype_injective
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Subring.coe_subtype]
              dsimp only [Sb₁, Sb₀, Ss₁, Ss₂, b₁t, b₀t]; rw [h5p]
              linear_combination ((5 : ℚ) ^ k) ^ 2 * hrem1
            have heq0_loc : Sb₀ ^ 2 - Sb₁ ^ 2 * Ss₂ = (5 : ZLoc45 5) ^ (2 * k + 1) *
                (-Ss₁ ^ 3 * Ss₂ + 2 * Ss₁ * Ss₂ ^ 2 + 5 * Ss₁ * Ss₂ + 5) := by
              apply Subring.subtype_injective
              simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
                Subring.coe_subtype]
              dsimp only [Sb₁, Sb₀, Ss₁, Ss₂, b₁t, b₀t]; rw [h5p]
              linear_combination ((5 : ℚ) ^ k) ^ 2 * hrem0
            have hmod1 : b₁bar ^ 2 * s₁bar + 2 * b₁bar * b₀bar = 0 := by
              have := congrArg red5 heq1_loc
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at this
              rwa [show (5 : ZMod 5) = 0 from rfl, zero_pow (by omega), zero_mul] at this
            have hmod0 : b₀bar ^ 2 - b₁bar ^ 2 * s₂bar = 0 := by
              have := congrArg red5 heq0_loc
              simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at this
              rwa [show (5 : ZMod 5) = 0 from rfl, zero_pow (by omega), zero_mul] at this
            have hx1_lin := eq_zero_of_pow_eq_zero (show (b₁bar * x₁ + b₀bar) ^ 2 = 0 by
              linear_combination b₁bar ^ 2 * hx₁ + x₁ * hmod1 + hmod0)
            have hx2_lin := eq_zero_of_pow_eq_zero (show (b₁bar * x₂ + b₀bar) ^ 2 = 0 by
              have hx2_root : x₂ ^ 2 - s₁bar * x₂ + s₂bar = 0 := by
                dsimp only [x₂]; linear_combination hx₁
              linear_combination b₁bar ^ 2 * hx2_root + x₂ * hmod1 + hmod0)
            have hb1_0 : b₁bar = 0 := (mul_eq_zero.mp
              (show b₁bar * (x₁ - x₂) = 0 by linear_combination hx1_lin - hx2_lin)).resolve_right
              (sub_ne_zero.mpr (Ne.symm hx_eq))
            exact hnz.elim (· hb1_0) (· (by linear_combination hx1_lin - x₁ * hb1_0))
          have hb1_sq5_lt1 : v5Q (-b₁ ^ 2 / 5) < 1 := by
            by_cases hb10 : b₁ = 0
            · simp [hb10]
            · have hvb1_ne : v5Q b₁ ≠ 0 := (Valuation.ne_zero_iff v5Q).mpr hb10
              have he_neg : (v5Q b₁).log < 0 := by
                have := hb_lt1.1
                rwa [← WithZero.exp_log hvb1_ne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
              rw [neg_div, Valuation.map_neg, map_div₀, map_pow, v5Q_5, ← WithZero.exp_log hvb1_ne,
                ← WithZero.exp_nsmul, div_eq_mul_inv, exp_inv, neg_neg, ← WithZero.exp_add,
                ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp; omega
          rcases v5Q_lt1_red0 hb1_sq5_lt1 with ⟨hb5_mem, hb5_red0⟩
          let St₀ : ZLoc45 5 := ⟨-b₁ ^ 2 / 5, hb5_mem⟩ + Ss₁ ^ 3 - 2 * Ss₁ * Ss₂ - 5 * Ss₁
          let g : (ZLoc45 5)[X] := -(X ^ 3 + C Ss₁ * X ^ 2 + C (Ss₁ ^ 2 - Ss₂ - 5) * X + C St₀)
          refine hkill_odd g (C 5 * b) x₁ ?_ ⟨C (-125), ?_⟩
          · have hst0 : red5 St₀ = s₁bar ^ 3 - 2 * s₁bar * s₂bar := by
              simp only [St₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
                show (5 : ZMod 5) = 0 from rfl, show red5 ⟨-b₁ ^ 2 / 5, hb5_mem⟩ = 0 from hb5_red0]
              ring
            have hsc1 : red5 (Ss₁ ^ 2 - Ss₂ - 5) = s₁bar ^ 2 - s₂bar := by
              simp only [map_sub, map_pow, map_ofNat, show (5 : ZMod 5) = 0 from rfl]; ring
            have hs1_sum : s₁bar = x₁ + x₂ := by dsimp only [x₂]; ring
            have hs2_prod : s₂bar = x₁ * x₂ := by rw [hs1_sum] at hx₁; linear_combination hx₁
            have hgev : (g.map red5).eval x₁ = -(x₁ ^ 3 + s₁bar * x₁ ^ 2 + (s₁bar ^ 2 - s₂bar) * x₁
                + (s₁bar ^ 3 - 2 * s₁bar * s₂bar)) := by
              simp only [g, Polynomial.eval_map, Polynomial.eval₂_neg, Polynomial.eval₂_add,
                Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
                hsc1, hst0]; rfl
            rw [hgev, hs1_sum, hs2_prod]; exact zmod5_cubic_ne_zero x₁ x₂ (Ne.symm hx_eq)
          · have h5g : C (5 : ℚ) * (-(g.map sub5)) = 5 * X ^ 3 + C (5 * s₁) * X ^ 2 +
                C (5 * s₁ ^ 2 - 5 * s₂ - 25) * X +
                C (-b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁) := by
              have hsc1 : sub5 (Ss₁ ^ 2 - Ss₂ - 5) = s₁ ^ 2 - s₂ - 5 := by
                simp only [map_sub, map_pow, map_ofNat]; rfl
              have hst0' : sub5 St₀ = -b₁ ^ 2 / 5 + s₁ ^ 3 - 2 * s₁ * s₂ - 5 * s₁ := by
                simp only [St₀, map_add, map_sub, map_mul, map_pow, map_ofNat]; rfl
              simp only [g, Polynomial.map_neg, neg_neg, Polynomial.map_add, Polynomial.map_mul,
                Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hsc1, hst0',
                show sub5 Ss₁ = s₁ from rfl, mul_add, ← mul_assoc, ← Polynomial.C_mul]
              rw [show 5 * (-b₁ ^ 2 / 5 + s₁ ^ 3 - 2 * s₁ * s₂ - 5 * s₁) =
                  -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ by ring,
                show 5 * (s₁ ^ 2 - s₂ - 5) = 5 * s₁ ^ 2 - 5 * s₂ - 25 by ring,
                show (5 : ℚ[X]) = C 5 from rfl]
            have haq_b2 : a * (C (5 : ℚ) * (-(g.map sub5))) + b ^ 2 = 5 * polyF45 ℚ := by
              rw [h5g, ← hdiv_exact]; change curvePoly45 ℚ - b ^ 2 + b ^ 2 = curvePoly45 ℚ; ring
            calc C ((-5 : ℚ) ^ 2) * a * (C 5 * g.map sub5) - (C 5 * b) ^ 2
                = -C (25 : ℚ) * (a * (C 5 * (-(g.map sub5))) + b ^ 2) := by
                  simp only [map_neg, map_pow, map_ofNat]; ring
              _ = polyF45 ℚ * C (-125) := by rw [haq_b2]; simp only [map_neg, map_ofNat]; ring
      · have hno_root : ∀ r : ZMod 5, r ^ 2 - s₁bar * r + s₂bar ≠ 0 := fun r hr => hroot ⟨r, hr⟩
        refine hkill_even 5 ga (by norm_num) (by rw [hga_map]; norm_num) fun hS => ?_
        have hSeq : S = Finset.univ.filter (fun r : ZMod 5 =>
            IsSquare (r ^ 2 - s₁bar * r + s₂bar)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hga_eval r] using hS r (hga_eval r ▸ hno_root r)
        exact zmod5_quad_no_root_card s₁bar s₂bar hno_root (hSeq ▸ hcard)
end SingmastersConjecture
