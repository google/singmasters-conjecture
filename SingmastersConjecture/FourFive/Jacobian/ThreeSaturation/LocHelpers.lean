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

theorem polyF45_squarefree_of_29261 {k : Type*} [Field k] (h29 : (29261 : k) ≠ 0) :
    Squarefree (polyF45 k) := by
  let U : Polynomial k :=
    3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625
  let V : Polynomial k :=
    (-730) * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
      125 * Polynomial.X + 284
  have hderiv : (polyF45 k).derivative = 5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
    simp [polyF45, map_ofNat]; ring
  have hbez : U * polyF45 k + V * (polyF45 k).derivative = Polynomial.C (29261 : k) := by
    rw [hderiv]; simp only [U, V, polyF45, map_ofNat]; ring
  intro g ⟨r, hr⟩
  have hgd1 : g ∣ polyF45 k := ⟨g * r, by rw [hr]; ring⟩
  have hgd2 : g ∣ (polyF45 k).derivative := by
    have hd := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    exact ⟨2 * g.derivative * r + g * r.derivative, by rw [hd]; ring⟩
  have hgd3 : g ∣ Polynomial.C (29261 : k) :=
    hbez ▸ dvd_add (dvd_mul_of_dvd_right hgd1 U) (dvd_mul_of_dvd_right hgd2 V)
  rcases hgd3 with ⟨w, hw⟩
  exact isUnit_of_dvd_one ⟨w * Polynomial.C (29261 : k)⁻¹, by
    have hc : Polynomial.C (29261 : k) * Polynomial.C (29261 : k)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h29, map_one]
    linear_combination -hc + Polynomial.C (29261 : k)⁻¹ * hw⟩

theorem poly_deg1_eq {k : Type*} [Field k] {a : Polynomial k} (hm : a.Monic)
    (hd : a.natDegree = 1) : a = Polynomial.X - Polynomial.C (-a.coeff 0) := by
  have h1 : a.coeff 1 = 1 := by simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
  ext n
  rcases n with _ | _ | n
  · simp
  · simp [h1]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2),
      Polynomial.coeff_X]

theorem poly_deg2_eq {k : Type*} [Field k] {a : Polynomial k} (hm : a.Monic)
    (hd : a.natDegree = 2) :
    a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
  have h2 : a.coeff 2 = 1 := by simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
  ext n
  rcases n with _ | _ | _ | n
  · simp [Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_X_pow]
  · simp [h2, Polynomial.coeff_X_pow]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 3),
      Polynomial.coeff_X_pow]

theorem poly_deg_lt0_eq {k : Type*} [Field k] {b : Polynomial k}
    (hb : b.degree < (0 : WithBot ℕ)) : b = 0 := by
  ext n; exact Polynomial.coeff_eq_zero_of_degree_lt (hb.trans_le (by exact_mod_cast Nat.zero_le n))

theorem ts_poly_deg_lt1_eq {k : Type*} [Field k] {b : Polynomial k}
    (hb : b.degree < (1 : WithBot ℕ)) : b = Polynomial.C (b.coeff 0) := by
  ext n
  rcases n with _ | n
  · simp
  · simp [Polynomial.coeff_eq_zero_of_degree_lt
      (hb.trans_le (by exact_mod_cast (by omega : 1 ≤ n + 1)))]

theorem ts_poly_deg_lt2_eq {k : Type*} [Field k] {b : Polynomial k}
    (hb : b.degree < (2 : WithBot ℕ)) :
    b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [Polynomial.coeff_eq_zero_of_degree_lt
      (hb.trans_le (by exact_mod_cast (by omega : 2 ≤ n + 2)))]

def quadAlgConj {R : Type*} [CommRing R] {a : R} :
    QuadraticAlgebra R a 0 →+* QuadraticAlgebra R a 0 where
  toFun w := ⟨w.re, -w.im⟩
  map_one' := QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_one])
  map_mul' x y := QuadraticAlgebra.ext (by simp only [QuadraticAlgebra.re_mul]; ring)
    (by simp only [QuadraticAlgebra.im_mul]; ring)
  map_zero' := QuadraticAlgebra.ext rfl (by simp [QuadraticAlgebra.im_zero])
  map_add' x y := QuadraticAlgebra.ext rfl (by simp only [QuadraticAlgebra.im_add]; ring)

theorem quadAlgConj_idem {R : Type*} [CommRing R] {a : R} (w : QuadraticAlgebra R a 0) :
    quadAlgConj (quadAlgConj w) = w :=
  QuadraticAlgebra.ext rfl (neg_neg w.im)

theorem quadAlgConj_comp_self {R : Type*} [CommRing R] {a : R} :
    (quadAlgConj (R := R) (a := a)).comp quadAlgConj = RingHom.id _ :=
  RingHom.ext quadAlgConj_idem

theorem quadAlgConj_mem_map {R : Type*} [CommRing R] {a : R}
    (W : Ideal (QuadraticAlgebra R a 0)) (z : QuadraticAlgebra R a 0) :
    z ∈ Ideal.map quadAlgConj W ↔ quadAlgConj z ∈ W := by
  let σ : QuadraticAlgebra R a 0 →+* QuadraticAlgebra R a 0 := quadAlgConj
  rw [Ideal.mem_map_iff_of_surjective σ (fun y => ⟨σ y, quadAlgConj_idem y⟩)]
  exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [quadAlgConj_idem],
    fun hz => ⟨σ z, hz, quadAlgConj_idem z⟩⟩

theorem quadAlgConj_map_mumford {k : Type*} [Field k] (a b : Polynomial k) :
    Ideal.map quadAlgConj (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
  rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span, Set.image_pair]
  have h1 : quadAlgConj (⟨a, 0⟩ : CoordRing45 k) = ⟨a, 0⟩ :=
    QuadraticAlgebra.ext rfl (by dsimp [quadAlgConj]; exact neg_zero)
  have h2 : quadAlgConj (⟨-b, 1⟩ : CoordRing45 k) = -⟨-(-b), 1⟩ := by
    apply QuadraticAlgebra.ext <;> simp [quadAlgConj]
  rw [h1, h2]
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl)
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · exact neg_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · exact Ideal.subset_span (Set.mem_insert _ _)
  · have hmem : -(⟨-(-b), 1⟩ : CoordRing45 k) ∈
        Ideal.span {(⟨a, 0⟩ : CoordRing45 k), -⟨-(-b), 1⟩} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa using neg_mem hmem

theorem j45_ideal_eq_of_le_conj {R : Type*} [CommRing R] [IsDomain R] (σ : R →+* R)
    {I J : Ideal R} {c : R} (hc : c ≠ 0) (hIJ : I ≤ J)
    (hI : I * Ideal.map σ I = Ideal.span {c}) (hJ : J * Ideal.map σ J = Ideal.span {c}) :
    I = J := by
  have hmul_le : Ideal.span {c} * J ≤ Ideal.span {c} * I := calc
    Ideal.span {c} * J = I * (Ideal.map σ I * J) := by rw [← hI, mul_assoc]
    _ ≤ I * (Ideal.map σ J * J) :=
        Ideal.mul_mono le_rfl (Ideal.mul_mono (Ideal.map_mono hIJ) le_rfl)
    _ = Ideal.span {c} * I := by rw [mul_comm (Ideal.map σ J) J, hJ, mul_comm]
  apply le_antisymm hIJ
  intro x hx
  have hcx : c * x ∈ Ideal.span {c} * I :=
    hmul_le (Ideal.mul_mem_mul (Ideal.subset_span rfl) hx)
  have hcI : ∀ z ∈ Ideal.span {c} * I, ∃ y ∈ I, z = c * y := fun z hz =>
    Submodule.mul_induction_on hz
      (fun r hr y hy =>
        let ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hr
        ⟨u * y, I.mul_mem_left u hy, by rw [hu]; ring⟩)
      (fun _ _ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩ =>
        ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [h1, h2]; ring⟩)
  rcases hcI (c * x) hcx with ⟨y, hy, hxy⟩
  exact mul_left_cancel₀ hc hxy ▸ hy

theorem j45_mkUnit_of_mul {R : Type*} [CommRing R] [IsDomain R]
    (I J : Ideal R) {x : R} (hx : x ≠ 0) (hIJ : I * J = Ideal.span {x}) :
    ∃ U : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ,
      (U : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I := by
  have hxmap : algebraMap R (FractionRing R) x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx
  refine ⟨Units.mkOfMulEqOne (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
    (FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R (FractionRing R) x)⁻¹ *
      (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) ?_, rfl⟩
  rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hIJ,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
    inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one]

theorem j45_class_mul_iff_ideal_mul {R : Type*} [CommRing R] [IsDomain R]
    (I₁ I₂ I₃ J₃ : Ideal R) {x₃ : R} (hx₃ : x₃ ≠ 0) (hIJ₃ : I₃ * J₃ = Ideal.span {x₃})
    (U₁ U₂ U₃ : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ)
    (hU₁ : (U₁ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₁)
    (hU₂ : (U₂ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₂)
    (hU₃ : (U₃ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = I₃) :
    (Additive.ofMul (ClassGroup.mk (FractionRing R) U₃) =
      Additive.ofMul (ClassGroup.mk (FractionRing R) U₁) +
        Additive.ofMul (ClassGroup.mk (FractionRing R) U₂) ↔
      ∃ α : R, α ≠ 0 ∧ I₁ * I₂ * J₃ = Ideal.span {α}) := by
  rcases j45_mkUnit_of_mul J₃ I₃ hx₃ (by rw [mul_comm, hIJ₃]) with ⟨Ub, hUb⟩
  have hcoe₃ : ((U₃ * Ub : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
      FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = ((I₃ * J₃ : Ideal R) : _) := by
    rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, hU₃, hUb]
  have hmk_inv : ClassGroup.mk (FractionRing R) Ub = (ClassGroup.mk (FractionRing R) U₃)⁻¹ :=
    eq_inv_of_mul_eq_one_right <| by
      rw [← map_mul]; exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe₃).mpr ⟨x₃, hx₃, hIJ₃⟩
  have hcoe123 : ((U₁ * U₂ * Ub : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
      FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = ((I₁ * I₂ * J₃ : Ideal R) : _) := by
    rw [Units.val_mul, Units.val_mul, hU₁, hU₂, hUb,
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
  rw [← ClassGroup.mk_eq_one_of_coe_ideal hcoe123]
  constructor
  · intro hmk
    have hadd : ClassGroup.mk (FractionRing R) U₁ * ClassGroup.mk (FractionRing R) U₂ =
        ClassGroup.mk (FractionRing R) U₃ := Additive.ofMul.injective (by rw [ofMul_mul, ← hmk])
    rw [map_mul, map_mul, hadd, hmk_inv, mul_inv_cancel]
  · intro hmk123
    have heq : ClassGroup.mk (FractionRing R) U₃ =
        ClassGroup.mk (FractionRing R) U₁ * ClassGroup.mk (FractionRing R) U₂ := by
      symm; rw [← mul_inv_eq_one, ← hmk_inv, ← map_mul, ← map_mul]; exact hmk123
    rw [heq, ofMul_mul]

theorem j45_zero_class (k : Type*) [Field k] [Fact ((5 : k) ≠ 0)] :
    IsReducedMumford45 (1 : Polynomial k) 0 ∧
    j45ClassOfIdeal (0 : J45 k) (j45MumfordIdeal (1 : Polynomial k) 0) := by
  refine ⟨⟨Polynomial.monic_one, by simp, by simp, one_dvd _⟩, 1, ?_, by simp⟩
  have htop : j45MumfordIdeal (1 : Polynomial k) 0 = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _))
  rw [htop, FractionalIdeal.coeIdeal_top]; rfl

theorem locToQ_inj (q : ℕ) [Fact q.Prime] : Function.Injective (coordRing45LocToQ q) := by
  intro z₁ z₂ h
  exact QuadraticAlgebra.ext
    (Polynomial.map_injective _ (Subring.subtype_injective _) (congrArg QuadraticAlgebra.re h))
    (Polynomial.map_injective _ (Subring.subtype_injective _) (congrArg QuadraticAlgebra.im h))

theorem redZLoc45_surj (q : ℕ) [Fact q.Prime] : Function.Surjective (redZLoc45 q) :=
  fun y => ⟨(y.val : ZLoc45 q), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem zloc_inv_of_red_ne_zero {q : ℕ} [Fact q.Prime] {z : ZLoc45 q} (hz : redZLoc45 q z ≠ 0) :
    ∃ z_inv : ZLoc45 q, (z_inv : ℚ) = (z : ℚ)⁻¹ ∧ z * z_inv = 1 ∧
      redZLoc45 q z_inv = (redZLoc45 q z)⁻¹ := by
  have hnum_ne : z.1.num ≠ 0 := fun h0 => hz (by change (z.1.num : ZMod q) * _ = 0; simp [h0])
  have hz_ne0 : (z : ℚ) ≠ 0 := fun h0 => hnum_ne (by simp [h0])
  have hmem : (z : ℚ)⁻¹ ∈ ZLoc45 q := by
    change ¬ q ∣ (z : ℚ)⁻¹.den
    rw [Rat.den_inv, if_neg hnum_ne]
    intro hd
    have hnum0 : (z.1.num : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd z.1.num q).mpr (Int.natCast_dvd.mpr hd)
    exact hz (by change (z.1.num : ZMod q) * _ = 0; simp [hnum0])
  refine ⟨⟨(z : ℚ)⁻¹, hmem⟩, rfl, Subtype.ext (mul_inv_cancel₀ hz_ne0), ?_⟩
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, show z * ⟨(z : ℚ)⁻¹, hmem⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hz_ne0), map_one]

theorem zloc_red_eq_zero_iff {q : ℕ} [Fact q.Prime] {c : ZLoc45 q} (hc : redZLoc45 q c = 0) :
    ∃ y : ZLoc45 q, c = (q : ZLoc45 q) * y := by
  have hden_ne : (c.1.den : ZMod q) ≠ 0 :=
    fun h0 => c.2 ((ZMod.natCast_eq_zero_iff c.1.den q).mp h0)
  have hnum0 : (c.1.num : ZMod q) = 0 :=
    (mul_eq_zero.mp hc).resolve_right (inv_ne_zero hden_ne)
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd c.1.num q).mp hnum0 with ⟨m, hm⟩
  let yQ : ℚ := Rat.divInt m (c.1.den : ℤ)
  have hy_dvd : yQ.den ∣ c.1.den := Int.natCast_dvd_natCast.mp (Rat.den_dvd m (c.1.den : ℤ))
  refine ⟨⟨yQ, fun hd => c.2 (dvd_trans hd hy_dvd)⟩, Subtype.ext ?_⟩
  change c.1 = (q : ℚ) * yQ
  calc c.1 = (c.1.num : ℚ) / (c.1.den : ℚ) := (Rat.num_div_den c.1).symm
    _ = ((q : ℤ) * m : ℤ) / (c.1.den : ℚ) := by rw [hm]
    _ = (q : ℚ) * ((m : ℚ) / (c.1.den : ℚ)) := by push_cast; ring
    _ = (q : ℚ) * yQ := by dsimp only [yQ]; rw [Rat.divInt_eq_div]; push_cast; rfl

theorem poly_red_eq_zero {q : ℕ} [Fact q.Prime] {p : Polynomial (ZLoc45 q)}
    (hp : p.map (redZLoc45 q) = 0) :
    ∃ p' : Polynomial (ZLoc45 q), p = Polynomial.C (q : ZLoc45 q) * p' := by
  have hc : ∀ i, ∃ y : ZLoc45 q, p.coeff i = (q : ZLoc45 q) * y := fun i =>
    zloc_red_eq_zero_iff (by rw [← Polynomial.coeff_map, hp, Polynomial.coeff_zero])
  choose y hy using hc
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (y i) * Polynomial.X ^ i, ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Polynomial.C_mul, ← hy i]

theorem loc_q_eq_C (q : ℕ) [Fact q.Prime] :
    (q : CoordRing45Loc q) = ⟨Polynomial.C (q : ZLoc45 q), 0⟩ :=
  QuadraticAlgebra.ext (by rw [QuadraticAlgebra.re_natCast, Polynomial.C_eq_natCast])
    (QuadraticAlgebra.im_natCast q)

theorem crQ_q_pow_eq_C (q : ℕ) (m : ℕ) :
    (q : CoordRing45 ℚ) ^ m = ⟨Polynomial.C ((q : ℚ) ^ m), 0⟩ := by
  induction m with
  | zero => exact QuadraticAlgebra.ext QuadraticAlgebra.re_one QuadraticAlgebra.im_one
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    apply QuadraticAlgebra.ext <;> simp

theorem loc_red_eq_zero {q : ℕ} [Fact q.Prime] {z : CoordRing45Loc q}
    (hz : coordRing45LocToMod q z = 0) :
    ∃ z' : CoordRing45Loc q, z = (q : CoordRing45Loc q) * z' := by
  rcases poly_red_eq_zero (congrArg QuadraticAlgebra.re hz) with ⟨r', hr'⟩
  rcases poly_red_eq_zero (congrArg QuadraticAlgebra.im hz) with ⟨s', hs'⟩
  refine ⟨⟨r', s'⟩, ?_⟩
  rw [loc_q_eq_C]
  exact QuadraticAlgebra.ext (by simpa using hr') (by simpa using hs')

private theorem zloc_clear_rat {q : ℕ} [Fact q.Prime] (x : ℚ) (m : ℕ)
    (hm : x.den.factorization q ≤ m) :
    ∃ d₀ : ℕ, ¬ q ∣ d₀ ∧
      ((q : ℚ) ^ m * x).num * (d₀ : ℤ) =
        (q : ℤ) ^ (m - x.den.factorization q) * x.num * ((q : ℚ) ^ m * x).den ∧
      ((q : ℚ) ^ m * x).den ∣ d₀ := by
  have hqp : q.Prime := Fact.out
  set e := x.den.factorization q; set d₀ := x.den / q ^ e; set r := m - e
  have hfac : q ^ e * d₀ = x.den := Nat.ordProj_mul_ordCompl_eq_self x.den q
  have hd₀_nd : ¬ q ∣ d₀ := Nat.not_dvd_ordCompl hqp x.den_nz
  have hd₀_ne : d₀ ≠ 0 := fun h0 => x.den_nz (by rw [← hfac, h0, mul_zero])
  have hdenQ : (x.den : ℚ) = (q : ℚ) ^ e * (d₀ : ℚ) := by exact_mod_cast hfac.symm
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
  have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_ne
  have hqeQ : (q : ℚ) ^ e ≠ 0 := pow_ne_zero e hq_ne
  have hm_eq : m = e + r := by omega
  set z : ℚ := (q : ℚ) ^ m * x
  have hz_rat : z = Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) := calc
    z = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / (x.den : ℚ)) := by
      dsimp only [z]; rw [hm_eq, Rat.num_div_den]
    _ = (q : ℚ) ^ (e + r) * ((x.num : ℚ) / ((q : ℚ) ^ e * (d₀ : ℚ))) := by rw [hdenQ]
    _ = (((q : ℤ) ^ r * x.num : ℤ) : ℚ) / (d₀ : ℚ) := by rw [pow_add]; push_cast; field_simp
    _ = (Rat.divInt ((q : ℤ) ^ r * x.num) (d₀ : ℤ) : ℚ) := (Rat.divInt_eq_div _ _).symm
  have hzQ : (z.num : ℚ) * (d₀ : ℚ) = ((q : ℤ) ^ r * x.num : ℚ) * (z.den : ℚ) := by
    have hdiv : (z.num : ℚ) / (z.den : ℚ) = ((q : ℤ) ^ r * x.num : ℚ) / (d₀ : ℚ) := by
      rw [Rat.num_div_den z, hz_rat, Rat.divInt_eq_div]; push_cast; rfl
    have hdzQ : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    field_simp at hdiv; linarith
  exact ⟨d₀, hd₀_nd, by exact_mod_cast hzQ,
    by rw [hz_rat]; exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)⟩

theorem zloc_pow_mul_mem {q : ℕ} [Fact q.Prime] (x : ℚ) (m : ℕ)
    (hm : x.den.factorization q ≤ m) : (q : ℚ) ^ m * x ∈ ZLoc45 q := by
  rcases zloc_clear_rat x m hm with ⟨d₀, hd₀_nd, _, hdvd⟩
  exact fun hd => hd₀_nd (dvd_trans hd hdvd)

theorem zloc_pow_mul_red_eq_zero {q : ℕ} [Fact q.Prime] (x : ℚ) (m : ℕ)
    (hm : x.den.factorization q < m) (hmem : (q : ℚ) ^ m * x ∈ ZLoc45 q) :
    redZLoc45 q ⟨(q : ℚ) ^ m * x, hmem⟩ = 0 := by
  rcases zloc_clear_rat x m hm.le with ⟨d₀, hd₀_nd, hzZ, _⟩
  have hz_mod : (((q : ℚ) ^ m * x).num : ZMod q) * (d₀ : ZMod q) = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod q) hzZ
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self,
      zero_pow (by omega : m - x.den.factorization q ≠ 0), zero_mul] at h
    exact h
  have hd₀_zm : (d₀ : ZMod q) ≠ 0 := fun h0 => hd₀_nd ((ZMod.natCast_eq_zero_iff d₀ q).mp h0)
  have hnum0 : (((q : ℚ) ^ m * x).num : ZMod q) = 0 := (mul_eq_zero.mp hz_mod).resolve_right hd₀_zm
  simp [redZLoc45, hnum0]

theorem zloc_pow_mul_red_ne_zero {q : ℕ} [Fact q.Prime] (x : ℚ) (hx : x ∉ ZLoc45 q) :
    1 ≤ x.den.factorization q ∧
    ∀ hmem : (q : ℚ) ^ (x.den.factorization q) * x ∈ ZLoc45 q,
      redZLoc45 q ⟨(q : ℚ) ^ (x.den.factorization q) * x, hmem⟩ ≠ 0 := by
  have hqp : q.Prime := Fact.out
  have hq_dvd : q ∣ x.den := by by_contra h; exact hx h
  refine ⟨Nat.Prime.factorization_pos_of_dvd hqp x.den_nz hq_dvd, fun hmem hred0 => ?_⟩
  rcases zloc_clear_rat x (x.den.factorization q) le_rfl with ⟨d₀, _, hzZ, _⟩
  set z : ℚ := (q : ℚ) ^ (x.den.factorization q) * x
  rw [Nat.sub_self, pow_zero, one_mul] at hzZ
  have hz_mod : (z.num : ZMod q) * (d₀ : ZMod q) = (x.num : ZMod q) * (z.den : ZMod q) := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hzZ
  have hxnum_nz : (x.num : ZMod q) ≠ 0 := fun h0 =>
    hqp.not_dvd_one <| x.reduced ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd x.num q).mp h0)) hq_dvd
  have hzden_nz : (z.den : ZMod q) ≠ 0 := fun h0 => hmem ((ZMod.natCast_eq_zero_iff z.den q).mp h0)
  have hznum_nz : (z.num : ZMod q) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hz_mod
    exact (mul_eq_zero.mp hz_mod.symm).elim hxnum_nz hzden_nz
  exact mul_ne_zero hznum_nz (inv_ne_zero hzden_nz) (by simpa [redZLoc45, z] using hred0)

theorem poly_clear_q (q : ℕ) [Fact q.Prime] (p : Polynomial ℚ) :
    ∃ (m : ℕ) (pA : Polynomial (ZLoc45 q)),
      pA.map (ZLoc45 q).subtype = Polynomial.C ((q : ℚ) ^ m) * p := by
  let m := (Finset.range (p.natDegree + 1)).sup fun i => (p.coeff i).den.factorization q
  let c : ℕ → ZLoc45 q := fun i =>
    if hi : i ∈ Finset.range (p.natDegree + 1) then
      ⟨(q : ℚ) ^ m * p.coeff i, zloc_pow_mul_mem _ m
        (Finset.le_sup (f := fun j => (p.coeff j).den.factorization q) hi)⟩
    else 0
  refine ⟨m, ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Subring.coe_subtype, c, dif_pos hi, Polynomial.C_mul, mul_assoc]

theorem loc_clear_q (q : ℕ) [Fact q.Prime] (w : CoordRing45 ℚ) :
    ∃ (m : ℕ) (wA : CoordRing45Loc q), (q : CoordRing45 ℚ) ^ m * w = coordRing45LocToQ q wA := by
  rcases poly_clear_q q w.re with ⟨m₁, r₁, hr₁⟩
  rcases poly_clear_q q w.im with ⟨m₂, s₁, hs₁⟩
  let m := max m₁ m₂
  refine ⟨m, ⟨Polynomial.C ((q : ZLoc45 q) ^ (m - m₁)) * r₁,
    Polynomial.C ((q : ZLoc45 q) ^ (m - m₂)) * s₁⟩, ?_⟩
  rw [crQ_q_pow_eq_C]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero, coordRing45LocToQ,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.map_mul, Polynomial.map_C, hr₁]
    rw [show (ZLoc45 q).subtype ((q : ZLoc45 q) ^ (m - m₁)) = (q : ℚ) ^ (m - m₁) by simp,
      ← mul_assoc, ← Polynomial.C_mul, ← pow_add, Nat.sub_add_cancel (le_max_left m₁ m₂)]
  · simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, coordRing45LocToQ,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.map_mul, Polynomial.map_C, hs₁]
    rw [show (ZLoc45 q).subtype ((q : ZLoc45 q) ^ (m - m₂)) = (q : ℚ) ^ (m - m₂) by simp,
      ← mul_assoc, ← Polynomial.C_mul, ← pow_add, Nat.sub_add_cancel (le_max_right m₁ m₂)]

theorem zloc_quad_integral {q : ℕ} [Fact q.Prime] {B : ℚ} {β₁ β₀ : ZLoc45 q}
    (hB : B ^ 2 + (β₁ : ℚ) * B + (β₀ : ℚ) = 0) : B ∈ ZLoc45 q := by
  have hqp : q.Prime := Fact.out
  intro hq_dvd
  have hBq : ((B.num : ℚ) / (B.den : ℚ)) ^ 2 +
      ((β₁.1.num : ℚ) / (β₁.1.den : ℚ)) * ((B.num : ℚ) / (B.den : ℚ)) +
      ((β₀.1.num : ℚ) / (β₀.1.den : ℚ)) = 0 := by
    rw [Rat.num_div_den B, Rat.num_div_den β₁.1, Rat.num_div_den β₀.1]; exact hB
  have hdB : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
  have hd1 : (β₁.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β₁.1.den_nz
  have hd0 : (β₀.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β₀.1.den_nz
  have hq_eq : (B.num : ℚ) ^ 2 * ((β₁.1.den : ℚ) * (β₀.1.den : ℚ)) =
      -(B.den : ℚ) * ((β₁.1.num : ℚ) * (B.num : ℚ) * (β₀.1.den : ℚ) +
        (β₀.1.num : ℚ) * (β₁.1.den : ℚ) * (B.den : ℚ)) := by
    field_simp at hBq; linarith
  have hz_eq : B.num ^ 2 * ((β₁.1.den : ℤ) * (β₀.1.den : ℤ)) =
      -(B.den : ℤ) * (β₁.1.num * B.num * (β₀.1.den : ℤ) +
        β₀.1.num * (β₁.1.den : ℤ) * (B.den : ℤ)) := by exact_mod_cast hq_eq
  have hdvd : (q : ℤ) ∣ B.num ^ 2 * ((β₁.1.den : ℤ) * (β₀.1.den : ℤ)) :=
    hz_eq ▸ dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hq_dvd)) _
  rcases Int.Prime.dvd_mul' hqp hdvd with hdnum | hdden
  · have hqnum : (q : ℤ) ∣ B.num := (Nat.prime_iff_prime_int.mp hqp).dvd_of_dvd_pow hdnum
    exact hqp.not_dvd_one (B.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqnum) hq_dvd)
  · rcases Int.Prime.dvd_mul' hqp hdden with h1 | h0
    · exact β₁.2 (Int.natCast_dvd_natCast.mp h1)
    · exact β₀.2 (Int.natCast_dvd_natCast.mp h0)

theorem loc_q_ne_zero (q : ℕ) [Fact q.Prime] : (q : CoordRing45Loc q) ≠ 0 := fun h0 =>
  (show (q : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) <| by
    have h := congrArg (fun z : CoordRing45 ℚ => z.re.coeff 0) (congrArg (coordRing45LocToQ q) h0)
    simpa [QuadraticAlgebra.re_natCast, Polynomial.C_eq_natCast] using h

theorem loc_q_mod_zero (q : ℕ) [Fact q.Prime] :
    coordRing45LocToMod q (q : CoordRing45Loc q) = 0 := by
  rw [map_natCast]; apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, ← Polynomial.C_eq_natCast,
      ZMod.natCast_self, map_zero]
  · rw [QuadraticAlgebra.im_natCast, QuadraticAlgebra.im_zero]

theorem loc_prin_sat (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    {w₀ : CoordRing45Loc q} (hw₀ : coordRing45LocToMod q w₀ ≠ 0) :
    Ideal.comap (coordRing45LocToQ q) (Ideal.span {coordRing45LocToQ q w₀}) = Ideal.span {w₀} := by
  have : IsDomain (CoordRing45Loc q) := Function.Injective.isDomain _ (locToQ_inj q)
  apply le_antisymm
  · intro z hz
    rcases Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hz) with ⟨t, ht⟩
    rcases loc_clear_q q t with ⟨k, t₀, ht₀⟩
    have hrel : (q : CoordRing45Loc q) ^ k * z = t₀ * w₀ := locToQ_inj q <| by
      rw [map_mul, map_pow, map_natCast, ht, mul_left_comm, ht₀, map_mul, mul_comm]
    clear ht ht₀ t hz
    induction k generalizing t₀ with
    | zero =>
      rw [pow_zero, one_mul] at hrel
      exact Ideal.mem_span_singleton.mpr ⟨t₀, by rw [hrel, mul_comm]⟩
    | succ k ih =>
      have hπ_eq : coordRing45LocToMod q t₀ * coordRing45LocToMod q w₀ = 0 := by
        rw [← map_mul, ← hrel, map_mul, map_pow, loc_q_mod_zero,
          zero_pow (Nat.succ_ne_zero k), zero_mul]
      rcases loc_red_eq_zero ((mul_eq_zero.mp hπ_eq).resolve_right hw₀) with ⟨t₁, ht₁⟩
      exact ih t₁ (mul_left_cancel₀ (loc_q_ne_zero q) <| by
        rw [← mul_assoc, ← pow_succ', hrel, ht₁, mul_assoc])
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; exact Ideal.subset_span rfl

end SingmastersConjecture
