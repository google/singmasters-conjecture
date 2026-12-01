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

open scoped Polynomial
open Polynomial (C X aeval)

abbrev OK45 [Fact (Irreducible (polyF45 ℚ))] := NumberField.RingOfIntegers K45
abbrev SpecOK [Fact (Irreducible (polyF45 ℚ))] := IsDedekindDomain.HeightOneSpectrum OK45
abbrev SpecZ := IsDedekindDomain.HeightOneSpectrum ℤ
abbrev ValG := WithZero (Multiplicative ℤ)
abbrev FracC45 :=
  FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ)) (FractionRing (CoordRing45 ℚ))
theorem polyF45_monic (R : Type*) [CommRing R] : (polyF45 R).Monic := by
  rw [show polyF45 R = X ^ 5 + (-(5 : R[X]) * X ^ 3 + 4 * X + 5) by simp only [polyF45]; ring]
  exact Polynomial.monic_X_pow_add (by compute_degree!)
theorem polyF45_natDegree (R : Type*) [CommRing R] [Nontrivial R] : (polyF45 R).natDegree = 5 := by
  rw [show polyF45 R = X ^ 5 + (-(5 : R[X]) * X ^ 3 + 4 * X + 5) by simp only [polyF45]; ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
theorem polyF45_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : polyF45 R ≠ 0 :=
  (polyF45_monic R).ne_zero
theorem curvePoly45_natDegree : (curvePoly45 ℚ).natDegree = 5 := by
  change (C (5 : ℚ) * polyF45 ℚ).natDegree = 5
  rw [Polynomial.natDegree_C_mul (by norm_num), polyF45_natDegree]
theorem curvePoly45_leadingCoeff : (curvePoly45 ℚ).leadingCoeff = 5 := by
  change (C (5 : ℚ) * polyF45 ℚ).leadingCoeff = 5
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, (polyF45_monic ℚ).leadingCoeff,
    mul_one]
theorem curvePoly45_ne_zero : curvePoly45 ℚ ≠ 0 := fun h0 => by
  have := curvePoly45_leadingCoeff; rw [h0, Polynomial.leadingCoeff_zero] at this; norm_num at this
section
variable [Fact (Irreducible (polyF45 ℚ))]
theorem aeval_theta45_polyF45 : aeval theta45 (polyF45 ℚ) = 0 := by
  rw [theta45, Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root (polyF45 ℚ)
theorem theta45_poly_eq : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
  simpa [polyF45, map_ofNat] using aeval_theta45_polyF45
theorem aeval_theta45_curvePoly45 : aeval theta45 (curvePoly45 ℚ) = 0 := by
  change aeval theta45 (5 * polyF45 ℚ) = 0; rw [map_mul, aeval_theta45_polyF45, mul_zero]
theorem aeval_theta45_eq_zero_iff (H : ℚ[X]) : aeval theta45 H = 0 ↔ polyF45 ℚ ∣ H := by
  rw [show aeval theta45 H = AdjoinRoot.mk (polyF45 ℚ) H by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def]
    exact congrArg (fun f => Polynomial.eval₂ f (AdjoinRoot.root (polyF45 ℚ)) H)
      (RingHom.ext_rat _ _), AdjoinRoot.mk_eq_zero]
theorem aeval_theta45_ne_zero_of_monic_deg_le_two {a : ℚ[X]} (hm : a.Monic) (hd : a.natDegree ≤ 2) :
    aeval theta45 a ≠ 0 := fun h0 => by
  have hle := Polynomial.natDegree_le_of_dvd ((aeval_theta45_eq_zero_iff a).mp h0) hm.ne_zero
  rw [polyF45_natDegree] at hle; omega
theorem finrank_K45 : Module.finrank ℚ K45 = 5 := by
  rw [(AdjoinRoot.powerBasis (polyF45_ne_zero ℚ)).finrank, AdjoinRoot.powerBasis_dim,
    polyF45_natDegree]
theorem isIntegral_theta45 : IsIntegral ℤ theta45 :=
  ⟨polyF45 ℤ, polyF45_monic ℤ, by simpa [polyF45, map_ofNat] using theta45_poly_eq⟩
noncomputable def thetaO45 : OK45 := ⟨theta45, isIntegral_theta45⟩
theorem thetaO45_poly_eq : thetaO45 ^ 5 - 5 * thetaO45 ^ 3 + 4 * thetaO45 + 5 = 0 :=
  Subtype.ext (by push_cast [thetaO45]; exact theta45_poly_eq)
theorem thetaO45_aeval_polyF45 : aeval thetaO45 (polyF45 ℤ) = 0 := by
  simpa [polyF45, map_ofNat] using thetaO45_poly_eq
theorem minpoly_rat_theta45 : minpoly ℚ theta45 = polyF45 ℚ :=
  (minpoly.eq_of_irreducible_of_monic Fact.out aeval_theta45_polyF45 (polyF45_monic ℚ)).symm
theorem minpoly_int_theta45 : minpoly ℤ theta45 = polyF45 ℤ := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_theta45, minpoly_rat_theta45]
  simp [polyF45]
noncomputable def ringOfIntegersEquivAdjoinRoot (h_ok : integralClosure ℤ K45 = ZTheta45) :
    OK45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
  (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
    (minpoly.equivAdjoin isIntegral_theta45).symm
theorem ringOfIntegersEquivAdjoinRoot_thetaO45 (h_ok : integralClosure ℤ K45 = ZTheta45) :
    ringOfIntegersEquivAdjoinRoot h_ok thetaO45 = AdjoinRoot.root (minpoly ℤ theta45) := by
  apply (ringOfIntegersEquivAdjoinRoot h_ok).symm.injective
  rw [AlgEquiv.symm_apply_apply]; apply Subtype.ext; symm
  change ((AdjoinRoot.Minpoly.toAdjoin ℤ theta45 (AdjoinRoot.root (minpoly ℤ theta45)) :
    ZTheta45) : K45) = theta45; simp [AdjoinRoot.Minpoly.toAdjoin]
theorem ringOfIntegersEquivAdjoinRoot_aeval (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h : ℤ[X]) : ringOfIntegersEquivAdjoinRoot h_ok (aeval thetaO45 h) =
      AdjoinRoot.mk (minpoly ℤ theta45) h := by
  rw [← Polynomial.aeval_algHom_apply, ringOfIntegersEquivAdjoinRoot_thetaO45, AdjoinRoot.aeval_eq]
end
theorem j45MumfordIdeal_unit (h_mum : J45MumfordRep ℚ) (u h : ℚ[X]) (hu : u.Monic)
    (hdiv : u ∣ curvePoly45 ℚ - h ^ 2) :
    ∃ U : FracC45ˣ, (U : FracC45) = (j45MumfordIdeal u h : FracC45) := by
  let φ := algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ))
  have hxmap : φ ⟨u, 0⟩ ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr
    fun h0 => hu.ne_zero (congrArg QuadraticAlgebra.re h0)
  refine ⟨Units.mkOfMulEqOne (j45MumfordIdeal u h : FracC45)
    (FractionalIdeal.spanSingleton (nonZeroDivisors (CoordRing45 ℚ)) (φ ⟨u, 0⟩)⁻¹ *
      (j45MumfordIdeal u (-h) : FracC45)) (by
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, h_mum.2.2.1 u h hu hdiv,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one]), rfl⟩
theorem reduced_mumford_deg1 {a b : ℚ[X]} (hred : IsReducedMumford45 a b) (h1 : a.natDegree = 1) :
    let u : ℚ := -a.coeff 0; let y₀ : ℚ := b.coeff 0
    a = X - C u ∧ b = C y₀ ∧ y₀ ^ 2 = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
  rcases hred with ⟨ha_mon, _, hb_deg, ⟨Q, hQ⟩⟩; set u := -a.coeff 0; set y₀ := b.coeff 0
  have ha_eq : a = X - C u := by
    ext k; match k with
    | 0 => simp [u]
    | 1 => have hlc : a.coeff 1 = 1 := h1 ▸ ha_mon; simp [hlc]
    | k + 2 => simp [Polynomial.coeff_X,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
  have hb_eq : b = C y₀ := by
    rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, h1] at hb_deg; ext k; match k with
    | 0 => simp [y₀]
    | k + 1 => simp [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hb_deg (by exact_mod_cast (by omega : 1 ≤ k + 1)))]
  refine ⟨ha_eq, hb_eq, ?_⟩; have hev := congrArg (Polynomial.eval u) hQ; rw [ha_eq, hb_eq] at hev
  simp only [curvePoly45, polyF45, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    sub_self, zero_mul] at hev; linarith only [hev]
theorem reduced_mumford_deg2 {a b : ℚ[X]} (hred : IsReducedMumford45 a b) (h2 : a.natDegree = 2) :
    let s₁ := -a.coeff 1; let s₂ := a.coeff 0; let b₁ := b.coeff 1; let b₀ := b.coeff 0
    let q₂ := 5 * s₁; let q₁ := 5 * s₁ ^ 2 - 5 * s₂ - 25
    let q₀ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
    let q : ℚ[X] := 5 * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀
    a = X ^ 2 - C s₁ * X + C s₂ ∧ b = C b₁ * X + C b₀ ∧ curvePoly45 ℚ - b ^ 2 = a * q ∧
    2 * b₁ * b₀ = 20 + s₁ * q₀ - s₂ * q₁ ∧ b₀ ^ 2 = 25 - s₂ * q₀ := by
  rcases hred with ⟨ha_mon, _, hb_deg, ha_dvd⟩
  set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
  have ha_eq : a = X ^ 2 - C s₁ * X + C s₂ := by
    ext k; match k with
    | 0 => simp [s₂]
    | 1 => simp [s₁]
    | 2 => have hlc : a.coeff 2 = 1 := h2 ▸ ha_mon; simp [hlc]
    | k + 3 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 3)]
  have hb_eq : b = C b₁ * X + C b₀ := by
    rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, h2] at hb_deg; ext k; match k with
    | 0 => simp [b₀]
    | 1 => simp [b₁]
    | k + 2 => simp [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hb_deg (by exact_mod_cast (by omega : 2 ≤ k + 2)))]
  set q₂ := 5 * s₁; set q₁ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  set q₀ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
  set q : ℚ[X] := 5 * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀
  set r₁ := 20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀; set r₀ := 25 - s₂ * q₀ - b₀ ^ 2
  have hdiv_id : curvePoly45 ℚ - b ^ 2 = a * q + (C r₁ * X + C r₀) := by
    rw [ha_eq, hb_eq]
    simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, r₁, r₀, map_add, map_sub, map_mul,
      map_neg, map_pow, map_ofNat]; ring
  have hrem_zero : C r₁ * X + C r₀ = 0 := by
    have hdvd : a ∣ C r₁ * X + C r₀ := by
      rw [show C r₁ * X + C r₀ = (curvePoly45 ℚ - b ^ 2) - a * q by rw [hdiv_id]; ring]
      exact dvd_sub ha_dvd (dvd_mul_right a q)
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hdeg : (C r₁ * X + C r₀).natDegree ≤ 1 := by compute_degree!
    omega
  have hr1 : r₁ = 0 := by simpa using congrArg (fun P => P.coeff 1) hrem_zero
  have hr0 : r₀ = 0 := by simpa using congrArg (fun P => P.coeff 0) hrem_zero
  refine ⟨ha_eq, hb_eq, by rw [hdiv_id, hrem_zero, add_zero], ?_, ?_⟩ <;> linarith only [hr1, hr0]
theorem exp_inv (k : ℤ) : (WithZero.exp k)⁻¹ = WithZero.exp (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
theorem exp_prod {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∏ i ∈ s, WithZero.exp (g i)) = WithZero.exp (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, WithZero.exp_add]
theorem val_ge1_exp {x : ValG} (hx : 1 ≤ x) : ∃ n : ℕ, x = WithZero.exp (n : ℤ) := by
  have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx); have hnn : 0 ≤ x.log := by
    rwa [← WithZero.exp_log hx_ne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  exact ⟨x.log.toNat, by rw [Int.toNat_of_nonneg hnn, WithZero.exp_log hx_ne]⟩
theorem val_gt1_exp {x : ValG} (hx : 1 < x) : ∃ n : ℕ, 1 ≤ n ∧ x = WithZero.exp (n : ℤ) := by
  rcases val_ge1_exp hx.le with ⟨n, rfl⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx; exact ⟨n, by omega, rfl⟩
theorem val_add_le_one {R : Type*} [Ring R] (v : Valuation R ValG) {x y : R}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x + y) ≤ 1 := le_trans (v.map_add x y) (max_le hx hy)
theorem val_sub_le_one {R : Type*} [Ring R] (v : Valuation R ValG) {x y : R}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x - y) ≤ 1 := le_trans (v.map_sub x y) (max_le hx hy)
theorem val_mul_le_one {R : Type*} [Ring R] (v : Valuation R ValG) {x y : R}
    (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact le_trans (mul_le_mul' hx hy) (by simp)
theorem val_pow_le_one {R : Type*} [Ring R] (v : Valuation R ValG) {x : R} (k : ℕ)
    (hx : v x ≤ 1) : v (x ^ k) ≤ 1 := by
  rw [map_pow]; exact le_trans (pow_le_pow_left₀ zero_le hx k) (by simp)
theorem isSquare_exp_iff (k : ℤ) : IsSquare (WithZero.exp k) ↔ (2 : ℤ) ∣ k := by
  constructor
  · rintro ⟨y, hy⟩
    have hy_ne : y ≠ 0 := fun h0 => WithZero.exp_ne_zero (by rwa [h0, mul_zero] at hy)
    rw [← WithZero.exp_log hy_ne, ← WithZero.exp_add] at hy
    exact ⟨y.log, by have := WithZero.exp_inj.mp hy; omega⟩
  · rintro ⟨m, rfl⟩; exact ⟨WithZero.exp m, by rw [← WithZero.exp_add]; congr 1; omega⟩
theorem isSquare_cancel_sq {a b : ValG} (ha : a ≠ 0) (h : IsSquare (a ^ 2 * b)) : IsSquare b := by
  rcases h with ⟨c, hc⟩; refine ⟨c * a⁻¹, mul_left_cancel₀ (pow_ne_zero 2 ha) ?_⟩
  rw [hc, ← sq c, ← sq (c * a⁻¹), ← mul_pow, mul_comm c, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
theorem isSquare_of_pow_five_eq_sq {x y : ValG} (hx : x ≠ 0) (h : x ^ 5 = y ^ 2) : IsSquare x := by
  refine ⟨y * (x ^ 2)⁻¹, mul_left_cancel₀ (pow_ne_zero 4 hx) ?_⟩
  rw [← pow_succ x 4, h, ← sq (y * (x ^ 2)⁻¹), show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← mul_pow,
    mul_comm y, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx), one_mul]
theorem vp_of_prime {p : ℕ} (hp : p.Prime) : ∃ vp : SpecZ, vp.asIdeal = Ideal.span {(p : ℤ)} :=
  ⟨⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)),
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)⟩, rfl⟩
theorem val_int_le_one (vp : SpecZ) (n : ℤ) : vp.valuation ℚ (n : ℚ) ≤ 1 := by
  rw [show (n : ℚ) = algebraMap ℤ ℚ n from rfl, vp.valuation_of_algebraMap]
  exact vp.intValuation_le_one n
theorem val_unit_of_not_dvd {p : ℕ} {vp : SpecZ} (hvp : vp.asIdeal = Ideal.span {(p : ℤ)})
    {k : ℕ} (hk : ¬ p ∣ k) : vp.valuation ℚ (k : ℚ) = 1 := by
  rw [show (k : ℚ) = algebraMap ℤ ℚ (k : ℤ) by simp, vp.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff, hvp, Ideal.mem_span_singleton]
  exact fun hd => hk (Int.natCast_dvd_natCast.mp hd)
theorem val_prime_self {p : ℕ} (hp : p.Prime) {vp : SpecZ}
    (hvp : vp.asIdeal = Ideal.span {(p : ℤ)}) : vp.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
  rw [show (p : ℚ) = algebraMap ℤ ℚ (p : ℤ) by simp, vp.valuation_of_algebraMap]
  exact vp.intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) hvp
theorem s1_dominant_b1_sq (vP : Valuation ℚ ValG) {s₁ s₂ b₁ b₀ : ℚ}
    (h_int : ∀ n : ℤ, vP (n : ℚ) ≤ 1) (hv2 : vP 2 = 1) (hv5_ne : vP 5 ≠ 0)
    (hV : 1 < vP s₁) (hs2 : vP s₂ ≤ vP s₁) (hv5V : 1 ≤ vP 5 * vP s₁)
    (hrem1 : 2 * b₁ * b₀ = 20 + s₁ * (-b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁) -
      s₂ * (5 * s₁ ^ 2 - 5 * s₂ - 25))
    (hrem0 : b₀ ^ 2 = 25 - s₂ * (-b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)) :
    vP (5 * s₁ ^ 2 - 5 * s₂ - 25) = vP 5 * vP s₁ ^ 2 ∧
    vP (b₁ ^ 2 + (-b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)) = vP 5 * vP s₁ ^ 3 ∧
    vP b₁ ^ 2 = vP 5 * vP s₁ ^ 3 := by
  set V := vP s₁; set q₁ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  set q₀ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
  have hV_pos : 0 < V := lt_trans zero_lt_one hV; have hv5_pos : 0 < vP 5 := zero_lt_iff.mpr hv5_ne
  have hv5_le1 : vP 5 ≤ 1 := by simpa using h_int 5
  have hv25 : vP 25 = vP 5 ^ 2 := by rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
  have hv20 : vP 20 ≤ vP 5 := by
    rw [show (20 : ℚ) = (4 : ℤ) * 5 by norm_num, map_mul]; simpa using mul_le_mul_left (h_int 4) _
  have hv10 : vP (-10 : ℚ) = vP 5 := by
    rw [show (-10 : ℚ) = -(2 * 5) by norm_num, Valuation.map_neg, map_mul, hv2, one_mul]
  have hV_lt : ∀ {i j : ℕ}, i < j → V ^ i < V ^ j := fun hij => pow_lt_pow_right₀ hV hij
  have h5_lt : ∀ {i j : ℕ}, i < j → vP 5 * V ^ i < vP 5 * V ^ j := fun hij =>
    mul_lt_mul_of_pos_left (hV_lt hij) hv5_pos
  have hvq1 : vP q₁ = vP 5 * V ^ 2 := by
    have hlt : vP (-5 * s₂ - 25) < vP (5 * s₁ ^ 2) := by
      rw [map_mul, map_pow]; refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul, Valuation.map_neg]
        exact lt_of_le_of_lt (by simpa using mul_le_mul_right hs2 (vP 5))
          (h5_lt (by norm_num : 1 < 2))
      · rw [hv25, sq]; exact lt_of_le_of_lt (by simpa using mul_le_mul_right hv5_le1 (vP 5))
          (by simpa using h5_lt (by norm_num : 0 < 2))
    rw [show q₁ = 5 * s₁ ^ 2 + (-5 * s₂ - 25) by dsimp only [q₁]; ring,
      Valuation.map_add_eq_of_lt_left vP hlt, map_mul, map_pow]
  have hvb1q0 : vP (b₁ ^ 2 + q₀) = vP 5 * V ^ 3 := by
    have hlt : vP (-10 * s₁ * s₂ - 25 * s₁) < vP (5 * s₁ ^ 3) := by
      rw [map_mul, map_pow]; refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_mul, hv10]
        exact lt_of_le_of_lt
          (by rw [mul_assoc, sq]; exact mul_le_mul_right (mul_le_mul_right hs2 _) _)
          (h5_lt (by norm_num))
      · rw [map_mul, hv25, sq]
        exact lt_of_le_of_lt (by simpa using mul_le_mul_left (mul_le_mul_right hv5_le1 (vP 5)) V)
          (by simpa using h5_lt (by norm_num : 1 < 3))
    rw [show b₁ ^ 2 + q₀ = 5 * s₁ ^ 3 + (-10 * s₁ * s₂ - 25 * s₁) by dsimp only [q₀]; ring,
      Valuation.map_add_eq_of_lt_left vP hlt, map_mul, map_pow]
  have hs2_mul : ∀ k : ℕ, vP s₂ * (vP 5 * V ^ k) ≤ vP 5 * V ^ (k + 1) := fun k => by
    rw [pow_succ' V k, mul_left_comm (vP 5) V]; exact mul_le_mul_left hs2 _
  refine ⟨hvq1, hvb1q0, ?_⟩; rcases lt_trichotomy (vP b₁ ^ 2) (vP 5 * V ^ 3) with hlt | heq | hgt
  · exfalso
    have hvq0 : vP q₀ = vP 5 * V ^ 3 := by
      rw [show q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 by ring,
        Valuation.map_sub_eq_of_lt_left vP (by rw [map_pow, hvb1q0]; exact hlt), hvb1q0]
    have hdom : vP (20 - s₂ * q₁) < vP (s₁ * q₀) := by
      rw [map_mul, hvq0, mul_left_comm, ← pow_succ' V 3]
      refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt
        (lt_of_le_of_lt hv20 (by simpa using h5_lt (by norm_num : 0 < 4)))
        (by rw [map_mul, hvq1]; exact lt_of_le_of_lt (hs2_mul 2) (h5_lt (by norm_num : 3 < 4))))
    have hb1b0 : vP b₁ * vP b₀ = vP 5 * V ^ 4 := by
      have h := congrArg vP (show 2 * b₁ * b₀ = s₁ * q₀ + (20 - s₂ * q₁) by linarith only [hrem1])
      rwa [map_mul, map_mul, hv2, one_mul, Valuation.map_add_eq_of_lt_left vP hdom,
        map_mul, hvq0, mul_left_comm, ← pow_succ' V 3] at h
    have hb0_le : vP b₀ ^ 2 ≤ vP 5 * V ^ 4 := by
      rw [← map_pow, hrem0]; refine le_trans (vP.map_sub _ _) (max_le ?_
        (by rw [map_mul, hvq0]; exact hs2_mul 3))
      rw [hv25, sq]; exact le_trans (by simpa using mul_le_mul_right hv5_le1 (vP 5))
        (by simpa using mul_le_mul_right (pow_le_pow_right₀ hV.le (by norm_num : 0 ≤ 4)) (vP 5))
    exact lt_irrefl ((vP 5 * V ^ 4) ^ 2) <|
      calc (vP 5 * V ^ 4) ^ 2 = vP b₁ ^ 2 * vP b₀ ^ 2 := by rw [← hb1b0, mul_pow]
        _ ≤ vP b₁ ^ 2 * (vP 5 * V ^ 4) := mul_le_mul_right hb0_le _
        _ < (vP 5 * V ^ 3) * (vP 5 * V ^ 4) :=
            mul_lt_mul_of_pos_right hlt (mul_pos hv5_pos (pow_pos hV_pos 4))
        _ = vP 5 ^ 2 * V ^ 7 := by rw [mul_mul_mul_comm, ← sq, ← pow_add]
        _ < vP 5 ^ 2 * V ^ 8 := mul_lt_mul_of_pos_left (hV_lt (by norm_num)) (pow_pos hv5_pos 2)
        _ = (vP 5 * V ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
  · exact heq
  · exfalso
    have hvq0 : vP q₀ = vP b₁ ^ 2 := by
      rw [show q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 by ring,
        Valuation.map_sub_eq_of_lt_right vP (by rw [map_pow, hvb1q0]; exact hgt), map_pow]
    have hvb1_gt1 : 1 < vP b₁ ^ 2 :=
      calc (1 : ValG) < V ^ 2 := by simpa using hV_lt (by norm_num : 0 < 2)
        _ ≤ (vP 5 * V) * V ^ 2 := by simpa using mul_le_mul_left hv5V (V ^ 2)
        _ = vP 5 * V ^ 3 := by rw [mul_assoc, ← pow_succ' V 2]
        _ < vP b₁ ^ 2 := hgt
    have hb0_le : vP b₀ ^ 2 ≤ V * vP b₁ ^ 2 := by
      rw [← map_pow, hrem0]; exact le_trans (vP.map_sub _ _) (max_le
        (le_trans (h_int 25) (le_trans hvb1_gt1.le (by simpa using mul_le_mul_left hV.le _)))
        (by rw [map_mul, hvq0]; exact mul_le_mul_left hs2 _))
    have ht1 : vP (2 * b₁ * b₀) < vP (s₁ * q₀) := by
      by_contra hge; push Not at hge
      have hsq := pow_le_pow_left₀ zero_le hge 2
      rw [map_mul, map_mul, map_mul, hv2, one_mul, hvq0] at hsq
      exact not_lt_of_ge hsq <| calc (vP b₁ * vP b₀) ^ 2 = vP b₁ ^ 2 * vP b₀ ^ 2 := mul_pow _ _ 2
        _ ≤ vP b₁ ^ 2 * (V * vP b₁ ^ 2) := mul_le_mul_right hb0_le _
        _ = V * vP b₁ ^ 4 := by rw [mul_left_comm, ← pow_add]
        _ < V ^ 2 * vP b₁ ^ 4 :=
            mul_lt_mul_of_pos_right (by simpa using hV_lt (by norm_num : 1 < 2))
              (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
                  exact pow_pos (lt_trans zero_lt_one hvb1_gt1) 2)
        _ = (V * vP b₁ ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    have ht2 : vP (s₂ * q₁) < vP (s₁ * q₀) := by
      rw [map_mul, hvq1, map_mul, hvq0]; exact lt_of_le_of_lt (hs2_mul 2)
        (lt_trans hgt (by simpa using mul_lt_mul_of_pos_right hV (lt_trans zero_lt_one hvb1_gt1)))
    have ht3 : vP (20 : ℚ) < vP (s₁ * q₀) := by
      rw [map_mul, hvq0]; exact lt_of_le_of_lt (h_int 20)
        (lt_of_lt_of_le hvb1_gt1 (by simpa using mul_le_mul_left hV.le _))
    exact lt_irrefl (vP (s₁ * q₀)) <| by
      conv_lhs => rw [show s₁ * q₀ = 2 * b₁ * b₀ + s₂ * q₁ - 20 by linarith only [hrem1]]
      exact lt_of_le_of_lt (vP.map_sub _ _)
        (max_lt (lt_of_le_of_lt (vP.map_add _ _) (max_lt ht1 ht2)) ht3)
private theorem intVal_eq_pow_of_prime {R : Type*} [CommRing R] [IsDomain R] (v : Valuation R ValG)
    {p : ℕ} (hp : p.Prime) {e : ℕ} (hv_p : v (p : R) = WithZero.exp (-(e : ℤ)))
    (hv_cop : ∀ m : ℕ, ¬ p ∣ m → v (m : R) = 1) {n : ℤ} (hn : n ≠ 0) :
    v (n : R) = WithZero.exp (-((padicValNat p n.natAbs * e : ℕ) : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩; set k := n.natAbs.factorization p; set m := n.natAbs / p ^ k
  have hfac : (n.natAbs : R) = (p : R) ^ k * (m : R) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hn_val : v (n : R) = v (n.natAbs : R) := by
    rcases Int.natAbs_eq n with h | h
    · simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => v (z : R)) h
    · rw [congrArg (fun z : ℤ => v (z : R)) h, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
  rw [hn_val, hfac, map_mul, map_pow, hv_p,
    hv_cop m (Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr hn)), mul_one,
    ← WithZero.exp_nsmul, show k = padicValNat p n.natAbs from Nat.factorization_def n.natAbs hp]
  congr 1; simp [mul_comm]
section
variable [Fact (Irreducible (polyF45 ℚ))]
theorem heightOne_under_prime (v : SpecOK) :
    ∃ (p : ℕ) (vp : SpecZ) (e : ℕ), p.Prime ∧ vp.asIdeal = Ideal.span {(p : ℤ)} ∧
      Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} ∧ 1 ≤ e ∧
      (∀ c : ℚ, v.valuation K45 (c : K45) = (vp.valuation ℚ c) ^ e) ∧
      vp.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
  classical
  set J : Ideal ℤ := Ideal.under ℤ v.asIdeal; have hJ_prime : J.IsPrime := v.isPrime.under ℤ
  have hJ_ne : J ≠ ⊥ := fun hbot => by
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ J := by simpa [J] using Ideal.absNorm_mem v.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem; omega
  set p : ℕ := Ideal.absNorm J; have hJ_eq : J = Ideal.span {(p : ℤ)} :=
    (Int.ideal_span_absNorm_eq_self J).symm
  have hp_ne0 : (p : ℤ) ≠ 0 := fun h0 => hJ_ne (by rw [hJ_eq, h0, Ideal.span_singleton_zero])
  have hp : p.Prime := by
    simpa using Int.prime_iff_natAbs_prime.mp
      ((Ideal.span_singleton_prime hp_ne0).mp (hJ_eq ▸ hJ_prime))
  let vp : SpecZ := ⟨Ideal.span {(p : ℤ)}, hJ_eq ▸ hJ_prime, hJ_eq ▸ hJ_ne⟩
  have hp_mem : (p : OK45) ∈ v.asIdeal := by
    have : (p : ℤ) ∈ J := by rw [hJ_eq]; exact Ideal.subset_span rfl
    simpa [J] using this
  set e := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : OK45)})).factors
  have hv_p : v.intValuation (p : OK45) = WithZero.exp (-(e : ℤ)) :=
    v.intValuation_if_neg (Nat.cast_ne_zero.mpr hp.ne_zero)
  have he_pos : 1 ≤ e := by
    have hlt := (v.intValuation_lt_one_iff_mem _).mpr hp_mem
    rw [hv_p, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt; omega
  have hZ_pow : ∀ n : ℤ, v.intValuation (n : OK45) = (vp.intValuation n) ^ e := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [zero_pow (by omega : e ≠ 0)]
    · have h1 := intVal_eq_pow_of_prime v.intValuation hp hv_p (fun m hm =>
        v.intValuation_eq_one_iff.mpr fun hmem => by
          have hZ : (m : ℤ) ∈ J := by simpa [J] using hmem
          rw [hJ_eq, Ideal.mem_span_singleton] at hZ; exact hm (Int.natCast_dvd_natCast.mp hZ)) hn
      have h2 := intVal_eq_pow_of_prime vp.intValuation hp (vp.intValuation_singleton hp_ne0 rfl)
        (fun m hm => vp.intValuation_eq_one_iff.mpr fun hZ =>
          hm (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hZ))) hn
      simp only [Int.cast_id] at h2; rw [h1, h2, ← WithZero.exp_nsmul]; congr 1; simp; ring
  refine ⟨p, vp, e, hp, rfl, hJ_eq, he_pos, fun c => ?_, val_prime_self hp rfl⟩
  have hc_eq : (c : K45) =
      algebraMap OK45 K45 (c.num : OK45) / algebraMap OK45 K45 (c.den : OK45) := by
    have h2 := congrArg (algebraMap ℚ K45) (Rat.num_div_den c).symm
    rw [map_div₀] at h2; simpa using h2
  have hcq_eq : c = algebraMap ℤ ℚ c.num / algebraMap ℤ ℚ (c.den : ℤ) := by
    simpa using (Rat.num_div_den c).symm
  rw [hc_eq, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, hZ_pow c.num,
    show (c.den : OK45) = ((c.den : ℤ) : OK45) by norm_cast, hZ_pow (c.den : ℤ), ← div_pow]
  conv_rhs => rw [hcq_eq, map_div₀, vp.valuation_of_algebraMap, vp.valuation_of_algebraMap]
theorem val_norm_eq_prod_above (p : ℕ) (hp : p.Prime) (vp : SpecZ)
    (hvp : vp.asIdeal = Ideal.span {(p : ℤ)}) (S : Finset SpecOK)
    (hS : ∀ w, w ∈ S ↔ (p : OK45) ∈ w.asIdeal) (α : K45) (hα : α ≠ 0) :
    vp.valuation ℚ (Algebra.norm ℚ α) =
      ∏ w ∈ S, (w.valuation K45 α) ^ (padicValNat p (Ideal.absNorm w.asIdeal)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let deg : SpecOK → ℕ := fun w => padicValNat p (Ideal.absNorm w.asIdeal)
  have hunit1 : ∀ u : (Ideal OK45)ˣ, (u : Ideal OK45) = 1 := fun u => by
    rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
  have hIntVal_Z : ∀ n : ℤ, n ≠ 0 →
      vp.intValuation n = WithZero.exp (-(padicValNat p n.natAbs : ℤ)) := fun n hn => by
    simpa using intVal_eq_pow_of_prime vp.intValuation hp
      (vp.intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) hvp)
      (fun m hm => vp.intValuation_eq_one_iff.mpr (by
        rw [hvp, Ideal.mem_span_singleton]; exact fun hd => hm (Int.natCast_dvd_natCast.mp hd))) hn
  have hIntNorm : ∀ x : OK45, x ≠ 0 →
      vp.intValuation (Algebra.norm ℤ x) = ∏ w ∈ S, (w.intValuation x) ^ deg w := fun x hx => by
    have hnx_ne : Algebra.norm ℤ x ≠ 0 := fun h0 => by
      have hq : Algebra.norm ℚ (x : K45) = 0 := by rw [← Algebra.coe_norm_int x, h0]; simp
      exact hx (Subtype.ext (Algebra.norm_eq_zero_iff.mp hq))
    set M := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})
    have hM_prod : M.prod = Ideal.span {x} := by
      rcases UniqueFactorizationMonoid.prod_normalizedFactors
        (Ideal.span_singleton_eq_bot.not.mpr hx) with ⟨u, hu⟩
      rwa [hunit1 u, mul_one] at hu
    have hInd : ∀ N : Multiset (Ideal OK45), (∀ Q ∈ N, Prime Q) → N.prod ≠ ⊥ ∧
        (∀ w : SpecOK, (Associates.mk w.asIdeal).count (Associates.mk N.prod).factors =
          N.count w.asIdeal) ∧
        padicValNat p (Ideal.absNorm N.prod) = ∑ w ∈ S, deg w * N.count w.asIdeal := by
      intro N; induction N using Multiset.induction_on with
      | empty =>
        intro _; refine ⟨by simp, fun w => by
          rw [Multiset.prod_zero, Associates.mk_one, Associates.factors_one, Multiset.count_zero]
          simp only [Associates.count]; split_ifs <;> simp [Associates.bcount], by simp⟩
      | @cons Q N ih =>
        intro hQN; have hQ := hQN Q (Multiset.mem_cons_self Q N)
        rcases ih (fun R hR => hQN R (Multiset.mem_cons_of_mem hR)) with ⟨hN_ne, hN_cnt, hN_val⟩
        refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hQ.ne_zero hN_ne, fun w => ?_, ?_⟩
        · rw [Multiset.prod_cons, ← Associates.mk_mul_mk,
            Associates.count_mul (Associates.mk_ne_zero.mpr hQ.ne_zero)
              (Associates.mk_ne_zero.mpr hN_ne) (Associates.irreducible_mk.mpr w.prime.irreducible),
            hN_cnt w]
          by_cases hEq : w.asIdeal = Q
          · rw [hEq, Associates.count_self (Associates.irreducible_mk.mpr hQ.irreducible),
              Multiset.count_cons_self]; omega
          · have hMkNe : Associates.mk w.asIdeal ≠ Associates.mk Q := fun hmk => by
              rcases Associates.mk_eq_mk_iff_associated.mp hmk with ⟨u, hu⟩
              exact hEq (by rwa [hunit1 u, mul_one] at hu)
            rw [Associates.count_eq_zero_of_ne (Associates.irreducible_mk.mpr w.prime.irreducible)
              (Associates.irreducible_mk.mpr hQ.irreducible) hMkNe,
              Multiset.count_cons_of_ne hEq, zero_add]
        · rw [Multiset.prod_cons, map_mul,
            padicValNat.mul (Ideal.absNorm_eq_zero_iff.not.mpr hQ.ne_zero)
              (Ideal.absNorm_eq_zero_iff.not.mpr hN_ne), hN_val]
          let w₀ : SpecOK := ⟨Q, Ideal.isPrime_of_prime hQ, hQ.ne_zero⟩
          by_cases hpQ : (p : OK45) ∈ Q
          · have hw₀S : w₀ ∈ S := (hS w₀).mpr hpQ; symm
            rw [Finset.sum_congr rfl fun w _ => (by
              by_cases hww : w = w₀
              · subst hww; simp [w₀, Multiset.count_cons_self, mul_add]; omega
              · rw [if_neg hww, zero_add, Multiset.count_cons_of_ne fun h =>
                  hww (IsDedekindDomain.HeightOneSpectrum.ext h)] :
              deg w * (Q ::ₘ N).count w.asIdeal =
                (if w = w₀ then deg w else 0) + deg w * N.count w.asIdeal),
              Finset.sum_add_distrib, Finset.sum_ite_eq' S w₀]; simp [hw₀S, deg, w₀]
          · have hq0 : padicValNat p (Ideal.absNorm Q) = 0 := by
              rcases heightOne_under_prime w₀ with ⟨q, _, _, hq_prime, _, hunder_q, _, _, _⟩
              have : Fact q.Prime := ⟨hq_prime⟩; have hqp : p ≠ q := by
                rintro rfl; exact hpQ (by simpa using (show (p : ℤ) ∈ Ideal.under ℤ Q by
                  rw [show Ideal.under ℤ Q = Ideal.span {(p : ℤ)} from hunder_q]
                  exact Ideal.subset_span rfl))
              have hq_int : Prime (q : ℤ) :=
                Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)
              have : Q.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hunder_q.symm⟩
              rw [Ideal.absNorm_eq_pow_inertiaDeg Q hq_int, Int.natAbs_natCast, padicValNat.pow q,
                padicValNat_primes hqp, mul_zero]
            rw [hq0, zero_add]; exact Finset.sum_congr rfl fun w hw => by
              rw [Multiset.count_cons_of_ne
                (show w.asIdeal ≠ Q from fun h => hpQ (h ▸ (hS w).mp hw))]
    rcases hInd M UniqueFactorizationMonoid.prime_of_normalized_factor with ⟨_, hM_cnt, hM_val⟩
    rw [hIntVal_Z _ hnx_ne, ← Ideal.absNorm_span_singleton x, ← hM_prod, hM_val]
    have hRHS : ∏ w ∈ S, (w.intValuation x) ^ deg w =
        ∏ w ∈ S, WithZero.exp (-((deg w * M.count w.asIdeal : ℕ) : ℤ)) :=
      Finset.prod_congr rfl fun w _ => by
        rw [w.intValuation_if_neg hx, ← hM_prod, hM_cnt w, ← WithZero.exp_nsmul]
        congr 1; simp [mul_comm]
    rw [hRHS, exp_prod]; congr 1; push_cast; rw [Finset.sum_neg_distrib]
  rcases IsFractionRing.div_surjective (A := OK45) α with ⟨x, y, hy, hxy⟩
  have hy_ne : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx_ne : x ≠ 0 := fun h0 => hα (by rw [← hxy, h0, map_zero, zero_div])
  have hyK_ne : algebraMap OK45 K45 y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy_ne
  have hnorm_eq : Algebra.norm ℚ α = (Algebra.norm ℤ x : ℚ) / (Algebra.norm ℤ y : ℚ) := by
    rw [Algebra.coe_norm_int x, Algebra.coe_norm_int y]
    exact (eq_div_iff fun h0 => hyK_ne (Algebra.norm_eq_zero_iff.mp h0)).mpr
      (by rw [← map_mul, ← hxy, div_mul_cancel₀ _ hyK_ne])
  rw [hnorm_eq, map_div₀,
    show vp.valuation ℚ (Algebra.norm ℤ x : ℚ) = vp.intValuation (Algebra.norm ℤ x) from
      vp.valuation_of_algebraMap _,
    show vp.valuation ℚ (Algebra.norm ℤ y : ℚ) = vp.intValuation (Algebra.norm ℤ y) from
      vp.valuation_of_algebraMap _,
    hIntNorm x hx_ne, hIntNorm y hy_ne, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun w _ => by
    rw [← div_pow, ← hxy, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap]
theorem kummer_dedekind_prime (h_ok : integralClosure ℤ K45 = ZTheta45) (p : ℕ) [hp : Fact p.Prime]
    (g : ℤ[X]) (hg_monic : g.Monic) (hg_irr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hg_dvd : g.map (Int.castRingHom (ZMod p)) ∣ polyF45 (ZMod p)) :
    ∃ v : SpecOK, v.asIdeal = Ideal.span {(p : OK45), aeval thetaO45 g} ∧
      v.asIdeal.IsMaximal ∧ Ideal.absNorm v.asIdeal = p ^ g.natDegree := by
  let mp := Int.castRingHom (ZMod p); set gbar := g.map mp
  have : Fact (Irreducible gbar) := ⟨hg_irr⟩
  have heval0 : Polynomial.eval₂ ((AdjoinRoot.of gbar).comp mp) (AdjoinRoot.root gbar)
      (minpoly ℤ theta45) = 0 := by
    rw [minpoly_int_theta45, ← Polynomial.eval₂_map,
      show (polyF45 ℤ).map mp = polyF45 (ZMod p) by simp [polyF45, mp]]
    change aeval (AdjoinRoot.root gbar) (polyF45 (ZMod p)) = 0
    rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.mpr hg_dvd
  let e := ringOfIntegersEquivAdjoinRoot h_ok; let ψ : OK45 →+* AdjoinRoot gbar :=
    (AdjoinRoot.lift ((AdjoinRoot.of gbar).comp mp) (AdjoinRoot.root gbar) heval0).comp e.toRingHom
  have hψ_aeval : ∀ h : ℤ[X], ψ (aeval thetaO45 h) = AdjoinRoot.mk gbar (h.map mp) := fun h => by
    change AdjoinRoot.lift _ _ heval0 (e (aeval thetaO45 h)) = _
    rw [ringOfIntegersEquivAdjoinRoot_aeval, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
    exact AdjoinRoot.aeval_eq _
  have hψ_surj : Function.Surjective ψ := fun y => by
    rcases AdjoinRoot.mk_surjective y with ⟨hbar, rfl⟩
    rcases Polynomial.map_surjective mp ZMod.intCast_surjective hbar with ⟨h, rfl⟩
    exact ⟨aeval thetaO45 h, hψ_aeval h⟩
  have hker : RingHom.ker ψ = Ideal.span {(p : OK45), aeval thetaO45 g} := by
    apply le_antisymm
    · intro x hx; rcases AdjoinRoot.mk_surjective (e x) with ⟨h, hh⟩
      have hx_eq : x = aeval thetaO45 h :=
        e.injective (by rw [ringOfIntegersEquivAdjoinRoot_aeval, hh])
      rw [RingHom.mem_ker, hx_eq, hψ_aeval h, AdjoinRoot.mk_eq_zero] at hx
      rcases hx with ⟨qbar, hqbar⟩
      rcases Polynomial.map_surjective mp ZMod.intCast_surjective qbar with ⟨q, rfl⟩
      have hzero : (h - g * q).map mp = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hqbar, sub_self]
      rcases (Polynomial.C_dvd_iff_dvd_coeff (r := (p : ℤ)) (φ := h - g * q)).mpr (fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
          change mp ((h - g * q).coeff i) = 0
          rw [← Polynomial.coeff_map, hzero, Polynomial.coeff_zero])) with ⟨r, hr⟩
      rw [hx_eq, eq_add_of_sub_eq hr, map_add, map_mul, map_mul, Polynomial.aeval_C]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]; rintro x (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker,
          show (p : OK45) = aeval thetaO45 (C (p : ℤ)) by simp, hψ_aeval, Polynomial.map_C]
        simp [mp]
      · rw [SetLike.mem_coe, RingHom.mem_ker, hψ_aeval]; exact AdjoinRoot.mk_self
  let eqv := RingHom.quotientKerEquivOfSurjective hψ_surj; have hmax : (RingHom.ker ψ).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (eqv.toMulEquiv.isField (Field.toIsField (AdjoinRoot gbar)))
  have hne : RingHom.ker ψ ≠ ⊥ := fun hbot => by
    have hpm : (p : OK45) ∈ RingHom.ker ψ := hker ▸ Ideal.subset_span (Set.mem_insert _ _)
    rw [hbot, Ideal.mem_bot] at hpm; exact Nat.cast_ne_zero.mpr hp.out.ne_zero hpm
  let pb := AdjoinRoot.powerBasis (hg_monic.map mp).ne_zero
  refine ⟨⟨RingHom.ker ψ, hmax.isPrime, hne⟩, hker, hmax, ?_⟩
  rw [Ideal.absNorm_apply]; refine (Nat.card_congr eqv.toEquiv).trans ?_
  rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin, AdjoinRoot.powerBasis_dim, hg_monic.natDegree_map]
end
def lift5 : ZMod 5 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => -2 | 4 => -1
private theorem zmod5_univ : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
private theorem polyF45_mod5_root : ∀ r : ZMod 5, r ^ 5 - 5 * r ^ 3 + 4 * r + 5 = 0 := by decide
theorem lift5_mod : ∀ r : ZMod 5, (lift5 r : ZMod 5) = r := by decide
theorem five_splitting [Fact (Irreducible (polyF45 ℚ))] (h_ok : integralClosure ℤ K45 = ZTheta45) :
    ∃ (v5 : ZMod 5 → SpecOK) (π : ZMod 5 → OK45) (φ : ZMod 5 → OK45 →+* ZMod 5),
      (∀ r : ZMod 5, ((π r : OK45) : K45) = ((lift5 r : ℤ) : K45) - theta45) ∧
      (∏ r : ZMod 5, π r = (5 : OK45)) ∧ (∀ r : ZMod 5, φ r thetaO45 = r) ∧
      (∀ r : ZMod 5, RingHom.ker (φ r) = Ideal.span {π r}) ∧
      (∀ r : ZMod 5, (v5 r).asIdeal = Ideal.span {π r}) ∧
      (∀ r : ZMod 5, Ideal.absNorm (v5 r).asIdeal = 5) ∧
      (∀ r s : ZMod 5, (v5 r).intValuation (π s) = if r = s then WithZero.exp (-1) else 1) ∧
      (∀ r : ZMod 5, (v5 r).intValuation 5 = WithZero.exp (-1)) ∧
      (∀ v : SpecOK, (5 : OK45) ∈ v.asIdeal → ∃ r : ZMod 5, v = v5 r) ∧ Function.Injective v5 ∧
      (∀ (r : ZMod 5) (x : OK45), x ≠ 0 → ∃ (n : ℕ) (c : OK45), φ r c ≠ 0 ∧ x = π r ^ n * c) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let π : ZMod 5 → OK45 := fun r => (lift5 r : OK45) - thetaO45
  have hprod : ∏ r : ZMod 5, π r = (5 : OK45) := by
    rw [zmod5_univ, Finset.prod_insert (by decide +revert), Finset.prod_insert (by decide +revert),
      Finset.prod_insert (by decide +revert), Finset.prod_insert (by decide +revert),
      Finset.prod_singleton]
    have h0 : lift5 0 = 0 := rfl; have h1 : lift5 1 = 1 := rfl; have h2 : lift5 2 = 2 := rfl
    have h3 : lift5 3 = -2 := rfl; have h4 : lift5 4 = -1 := rfl
    simp only [π, h0, h1, h2, h3, h4, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg]
    linear_combination -thetaO45_poly_eq
  have hπ_ne : ∀ r : ZMod 5, π r ≠ 0 := fun r h0 => by
    have h5z : (5 : OK45) = 0 := hprod ▸ Finset.prod_eq_zero (Finset.mem_univ r) h0
    have h5K : (5 : K45) = 0 := by simpa using congrArg (fun z : OK45 => (z : K45)) h5z
    norm_num at h5K
  have heval_zero : ∀ r : ZMod 5,
      Polynomial.eval₂ (Int.castRingHom (ZMod 5)) r (minpoly ℤ theta45) = 0 := fun r => by
    rw [minpoly_int_theta45]
    simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]; exact polyF45_mod5_root r
  let e := ringOfIntegersEquivAdjoinRoot h_ok; let φ : ZMod 5 → OK45 →+* ZMod 5 := fun r =>
    (AdjoinRoot.lift (Int.castRingHom (ZMod 5)) r (heval_zero r)).comp e.toRingHom
  have hφ_θ : ∀ r : ZMod 5, φ r thetaO45 = r := fun r => by
    change AdjoinRoot.lift _ r (heval_zero r) (e thetaO45) = r
    rw [ringOfIntegersEquivAdjoinRoot_thetaO45, AdjoinRoot.lift_root]
  have hkd_r : ∀ r : ZMod 5, ∃ v : SpecOK,
      v.asIdeal = Ideal.span {π r} ∧ v.asIdeal.IsMaximal ∧ Ideal.absNorm v.asIdeal = 5 := by
    intro r; let g : ℤ[X] := X - C (lift5 r)
    have hg_bar : g.map (Int.castRingHom (ZMod 5)) = X - C r := by
      rw [show g = X - C (lift5 r) from rfl, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, eq_intCast, lift5_mod]
    rcases kummer_dedekind_prime h_ok 5 g (Polynomial.monic_X_sub_C _)
      (hg_bar ▸ Polynomial.irreducible_X_sub_C r)
      (by rw [hg_bar, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          simpa [polyF45] using polyF45_mod5_root r) with ⟨v, hv_span, hv_max, hv_norm⟩
    have hspan_eq : Ideal.span {(5 : OK45), aeval thetaO45 g} = Ideal.span {π r} := by
      rw [show aeval thetaO45 g = -π r by simp [g, π]]; apply le_antisymm <;> rw [Ideal.span_le]
      · rintro z (rfl | rfl)
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← hprod]
          exact Finset.dvd_prod_of_mem π (Finset.mem_univ r)
        · exact Submodule.neg_mem _ (Ideal.subset_span rfl)
      · rintro z rfl
        simpa using Submodule.neg_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (5 : OK45) (Set.mem_singleton (-π r))))
    exact ⟨v, hv_span.trans hspan_eq, hv_max, by
      rwa [Polynomial.natDegree_X_sub_C, pow_one] at hv_norm⟩
  choose v5 hv5_span hv5_max hv5_norm using hkd_r
  have hφ_ker : ∀ r : ZMod 5, RingHom.ker (φ r) = Ideal.span {π r} := fun r => by
    have hle : (v5 r).asIdeal ≤ RingHom.ker (φ r) := by
      rw [hv5_span r, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [π, hφ_θ, lift5_mod]
    have hne_top : RingHom.ker (φ r) ≠ ⊤ := fun htop => by
      have h1 : (1 : OK45) ∈ RingHom.ker (φ r) := by rw [htop]; trivial
      simp [RingHom.mem_ker] at h1
    exact ((hv5_max r).eq_of_le hne_top hle).symm.trans (hv5_span r)
  have hv5_val_π : ∀ r s : ZMod 5,
      (v5 r).intValuation (π s) = if r = s then WithZero.exp (-1) else 1 := by
    classical
    intro r s; by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl, (v5 r).intValuation_if_neg (hπ_ne r), ← hv5_span r,
        Associates.count_self (Associates.irreducible_mk.mpr (v5 r).irreducible)]; simp
    · rw [if_neg hrs]; apply (v5 r).intValuation_eq_one_iff.mpr
      rw [hv5_span r, ← hφ_ker r, RingHom.mem_ker]
      simp only [π, map_sub, map_intCast, hφ_θ, lift5_mod]; exact sub_ne_zero.mpr (Ne.symm hrs)
  have hv5_five : ∀ r : ZMod 5, (v5 r).intValuation 5 = WithZero.exp (-1) := fun r => by
    rw [← hprod, map_prod, Finset.prod_eq_single r (fun s _ hsr => by
      rw [hv5_val_π r s, if_neg (Ne.symm hsr)]) (fun h => absurd (Finset.mem_univ r) h),
      hv5_val_π r r, if_pos rfl]
  have hv5_exh : ∀ v : SpecOK, (5 : OK45) ∈ v.asIdeal → ∃ r : ZMod 5, v = v5 r := fun v hv5 => by
    rw [← hprod] at hv5; rcases v.isPrime.prod_mem_iff.mp hv5 with ⟨r, _, hr⟩
    exact ⟨r, IsDedekindDomain.HeightOneSpectrum.ext ((hv5_max r).eq_of_le v.isPrime.ne_top
      (by rw [hv5_span r, Ideal.span_singleton_le_iff_mem]; exact hr)).symm⟩
  have hv5_inj : Function.Injective v5 := fun r s hrs => by
    by_contra hne; have h1 := hv5_val_π r s
    rw [hrs, hv5_val_π s s, if_pos rfl, if_neg hne] at h1
    exact ne_of_lt (show WithZero.exp (-1) < (1 : ValG) by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega) h1
  have hπ_factor : ∀ (r : ZMod 5) (x : OK45), x ≠ 0 →
      ∃ (n : ℕ) (c : OK45), φ r c ≠ 0 ∧ x = π r ^ n * c := by
    classical
    intro r x hx
    set n := (Associates.mk (v5 r).asIdeal).count (Associates.mk (Ideal.span {x})).factors
    have hvx : (v5 r).intValuation x = WithZero.exp (-(n : ℤ)) := (v5 r).intValuation_if_neg hx
    rcases Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {π r ^ n} by
      rw [← Ideal.span_singleton_pow, ← hv5_span r, ← (v5 r).intValuation_le_pow_iff_mem, hvx])
      with ⟨c, hc_eq⟩
    refine ⟨n, c, fun h0 => ?_, hc_eq⟩; have hc_lt : (v5 r).intValuation c < 1 :=
      ((v5 r).intValuation_lt_one_iff_mem c).mpr (by rwa [hv5_span r, ← hφ_ker r, RingHom.mem_ker])
    rw [hc_eq, map_mul, map_pow, hv5_val_π r r, if_pos rfl, ← WithZero.exp_nsmul] at hvx
    have hp0 : (0 : ValG) < WithZero.exp (-(n : ℤ)) := zero_lt_iff.mpr WithZero.exp_ne_zero
    exact ne_of_lt (by simpa using mul_lt_mul_of_pos_left hc_lt hp0)
      (by simpa [nsmul_eq_mul] using hvx)
  exact ⟨v5, π, φ, fun r => by push_cast [π, thetaO45]; rfl, hprod, hφ_θ, hφ_ker, hv5_span,
    hv5_norm, hv5_val_π, hv5_five, hv5_exh, hv5_inj, hπ_factor⟩
abbrev normDeg2Poly (s₁ s₂ : ℚ) : ℚ :=
  s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
  5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ - 25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 -
  16 * s₁ ^ 2 * s₂ ^ 2 - 20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁
private def cyc5 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
private theorem cyc5_sign : Equiv.Perm.sign cyc5 = 1 := by
  simp only [cyc5, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]; decide
private theorem cyc5_sq_apply : ∀ i : Fin 5, (cyc5 * cyc5) i =
    match i.1 with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | _ => 1 := fun i => by
  fin_cases i <;> decide
private theorem det_col0 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (h0 : A 0 0 = 1)
    (hrest : ∀ i : Fin n, A i.succ 0 = 0) : A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]; simp [h0, hrest]
set_option maxHeartbeats 600000 in
-- 25-entry symbolic 5x5 matrix product identity for degree-2 norm.
theorem j45_norm_deg2 [Fact (Irreducible (polyF45 ℚ))] (s₁ s₂ : ℚ) :
    Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) = normDeg2Poly s₁ s₂ := by
  have hθ5 : theta45 ^ 5 = 5 * theta45 ^ 3 - 4 * theta45 - 5 := by
    linear_combination theta45_poly_eq
  have hθ6 : theta45 ^ 6 = 5 * theta45 ^ 4 - 4 * theta45 ^ 2 - 5 * theta45 := by
    linear_combination theta45 * hθ5
  let pb := AdjoinRoot.powerBasis (polyF45_ne_zero ℚ); let B : Module.Basis (Fin 5) ℚ K45 :=
    pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis_dim, polyF45_natDegree]))
  have hB : ∀ j : Fin 5, B j = theta45 ^ j.1 := fun j => by simp [B, pb, theta45]
  have : Module.Free ℚ K45 := Module.Free.of_basis B
  have : Module.Finite ℚ K45 := Module.Finite.of_basis B
  let M₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => s₂ | 0, 3 => -5 | 0, 4 => 5 * s₁
    | 1, 0 => -s₁ | 1, 1 => s₂ | 1, 3 => -4 | 1, 4 => 4 * s₁ - 5
    | 2, 0 => 1 | 2, 1 => -s₁ | 2, 2 => s₂ | 2, 4 => -4
    | 3, 1 => 1 | 3, 2 => -s₁ | 3, 3 => s₂ + 5 | 3, 4 => -5 * s₁
    | 4, 2 => 1 | 4, 3 => -s₁ | 4, 4 => s₂ + 5 | _, _ => 0
  have hM₂ : Algebra.leftMulMatrix B (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) = M₂ := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, hB j]
    rw [show (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * theta45 ^ j.1 =
        ∑ k : Fin 5, M₂ k j • B k by
      simp_rw [hB, Algebra.smul_def, eq_ratCast]
      fin_cases j <;> simp [Fin.sum_univ_five, M₂] <;> try ring
      · linear_combination hθ5
      · linear_combination hθ6 - (s₁ : K45) * hθ5, map_sum, Finsupp.finsetSum_apply]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  let E₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
    | 3, 0 => -s₂ | 3, 1 => -s₁ * s₂ | 3, 2 => s₂ ^ 2 - s₁ ^ 2 * s₂
    | 4, 0 => s₁ | 4, 1 => s₁ ^ 2 - s₂ | 4, 2 => s₁ ^ 3 - 2 * s₁ * s₂ | _, _ => 0
  let S00 := s₁ ^ 3 * s₂ - 2 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ - 5
  let S01 := -s₁ ^ 2 * s₂ ^ 2 + s₂ ^ 3 + 5 * s₂ ^ 2 + 4 * s₂ + 5 * s₁
  let S10 := -s₁ ^ 4 + 3 * s₁ ^ 2 * s₂ + 5 * s₁ ^ 2 - s₂ ^ 2 - 5 * s₂ - 4
  let U₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => -s₁ | 0, 2 => s₂ | 0, 4 => -4
    | 1, 1 => 1 | 1, 2 => -s₁ | 1, 3 => s₂ + 5 | 1, 4 => -5 * s₁
    | 2, 2 => 1 | 2, 3 => -s₁ | 2, 4 => s₂ + 5
    | 3, 3 => S00 | 3, 4 => S01 | 4, 3 => S10 | 4, 4 => S00 | _, _ => 0
  have hE₂ : E₂.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E₂ (fun i j hij => by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> rfl),
      Fin.prod_univ_five]; norm_num [E₂]
  have hmul₂ : E₂ * M₂.submatrix (cyc5 * cyc5) id = U₂ := by
    have h3 : (3 : Fin 5).1 = 3 := rfl; have h4 : (4 : Fin 5).1 = 4 := rfl
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [Matrix.submatrix_apply, id_eq, cyc5_sq_apply]; fin_cases i <;> fin_cases j <;>
      (simp only [E₂, M₂, U₂, S00, S01, S10, Matrix.of_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3, h4, Fin.isValue]; ring)
  rw [Algebra.norm_eq_matrix_det B, hM₂, ← show U₂.det = M₂.det by
      rw [← hmul₂, Matrix.det_mul, hE₂, one_mul, Matrix.det_permute]; simp [cyc5_sign],
    det_col0 U₂ rfl (fun i => by fin_cases i <;> rfl),
    det_col0 _ rfl (fun i => by fin_cases i <;> rfl),
    det_col0 _ rfl (fun i => by fin_cases i <;> rfl), Matrix.det_fin_two]
  change S00 * S00 - S01 * S10 = _; dsimp only [normDeg2Poly, S00, S01, S10]; ring
theorem j45_mumford_norm_is_square [Fact (Irreducible (polyF45 ℚ))] (a b : ℚ[X])
    (hred : IsReducedMumford45 a b) :
    ∃ r : ℚ, r ≠ 0 ∧ Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * aeval theta45 a) = r ^ 2 := by
  have hnorm_ne : Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * aeval theta45 a) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (aeval_theta45_ne_zero_of_monic_deg_le_two hred.1 hred.2.1))
  suffices ∃ r : ℚ, Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * aeval theta45 a) = r ^ 2 by
    rcases this with ⟨r, hr⟩; exact ⟨r, fun h0 => hnorm_ne (by rw [hr, h0]; norm_num), hr⟩
  have hdeg_le := hred.2.1; interval_cases hdeg : a.natDegree
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg]; exact ⟨1, by simp⟩
  · rcases reduced_mumford_deg1 hred hdeg with ⟨ha_eq, _, hy₀_sq⟩
    set u := -a.coeff 0; set y₀ := b.coeff 0; have hnorm_neg_θ : Algebra.norm ℚ (-theta45) = 5 := by
      have hfac : (-theta45) * (theta45 ^ 2 - (0 : ℚ) * theta45 + ((-1 : ℚ) : K45)) *
          (theta45 ^ 2 - (0 : ℚ) * theta45 + ((-4 : ℚ) : K45)) = algebraMap ℚ K45 5 := by
        simp only [Rat.cast_zero, zero_mul, sub_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
        change (-theta45) * (theta45 ^ 2 + -1) * (theta45 ^ 2 + -4) = 5
        linear_combination -theta45_poly_eq
      have h := congrArg (Algebra.norm ℚ) hfac
      rw [map_mul, map_mul, j45_norm_deg2 0 (-1), j45_norm_deg2 0 (-4),
        Algebra.norm_algebraMap, finrank_K45] at h
      dsimp only [normDeg2Poly] at h; linarith only [h]
    have hnorm_u : Algebra.norm ℚ ((u : K45) - theta45) = (polyF45 ℚ).eval u := by
      have hmul : Algebra.norm ℚ (-theta45) * Algebra.norm ℚ ((u : K45) - theta45) =
          5 * (polyF45 ℚ).eval u := by
        rw [← map_mul, show -theta45 * ((u : K45) - theta45) =
          theta45 ^ 2 - (u : K45) * theta45 + ((0 : ℚ) : K45) by simp; ring,
          j45_norm_deg2 u 0]; simp [normDeg2Poly, polyF45]; ring
      rw [hnorm_neg_θ] at hmul; linarith only [hmul]
    refine ⟨25 * y₀, ?_⟩; rw [ha_eq, show (-5 : K45) ^ 1 * aeval theta45 (X - C u) =
        algebraMap ℚ K45 5 * ((u : K45) - theta45) by
        simp only [pow_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
        norm_num; ring,
      map_mul, Algebra.norm_algebraMap, finrank_K45, hnorm_u]
    have hf : 5 * (polyF45 ℚ).eval u = y₀ ^ 2 := by
      simp only [polyF45]; simp; linarith only [hy₀_sq]
    linear_combination (5 : ℚ) ^ 4 * hf
  · rcases reduced_mumford_deg2 hred hdeg with ⟨ha_eq, _, _, hrem1, hrem0⟩
    set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
    refine ⟨625 * (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2), ?_⟩
    rw [ha_eq, show (-5 : K45) ^ 2 * aeval theta45 (X ^ 2 - C s₁ * X + C s₂) =
        algebraMap ℚ K45 25 * (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) by
        simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          eq_ratCast]; norm_num,
      map_mul, Algebra.norm_algebraMap, finrank_K45, j45_norm_deg2 s₁ s₂]
    set A₁ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
    set A₀ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
    set B₁ := b₁ ^ 2 * s₁ + 2 * b₁ * b₀; set B₀ := b₀ ^ 2 - b₁ ^ 2 * s₂
    have h25P : 25 * normDeg2Poly s₁ s₂ = (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2) ^ 2 := by
      trans A₁ ^ 2 * s₂ + A₁ * A₀ * s₁ + A₀ ^ 2
      · dsimp only [normDeg2Poly, A₁, A₀]; ring
      · rw [show A₁ = B₁ by dsimp only [A₁, B₁]; linear_combination -hrem1,
          show A₀ = B₀ by dsimp only [A₀, B₀]; linear_combination -hrem0]
        dsimp only [B₁, B₀]; ring
    linear_combination (25 : ℚ) ^ 4 * h25P
end SingmastersConjecture
