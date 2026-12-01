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

open Polynomial

private noncomputable def crRe {k : Type*} [Field k] : k[X] →+* CoordRing45 k where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp

@[simp high] private theorem crRe_re {k : Type*} [Field k] (p : k[X]) : (crRe p).re = p := rfl
@[simp high] private theorem crRe_im {k : Type*} [Field k] (p : k[X]) : (crRe p).im = 0 := rfl
private theorem C_inv_mul {k : Type*} [Field k] {c : k} (hc : c ≠ 0) (p : k[X]) :
    C c⁻¹ * (C c * p) = p := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
private theorem mumA {k : Type*} [Field k] (a b : k[X]) : crRe a ∈ j45MumfordIdeal a b :=
  Ideal.subset_span (by simp [crRe])
private theorem mumB {k : Type*} [Field k] (a b : k[X]) :
    (⟨-b, 1⟩ : CoordRing45 k) ∈ j45MumfordIdeal a b := Ideal.subset_span (by simp)
private theorem monic_norm_eq {k : Type*} [Field k] {q : k[X]} (hq : q ≠ 0) :
    q = C q.leadingCoeff * (q * C q.leadingCoeff⁻¹) := by
  rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hq), map_one, mul_one]

local notation "M45" => j45MumfordIdeal

set_option maxHeartbeats 1200000 in
-- Monolithic Mumford representation, HNF, Dedekind domain, reduction, and uniqueness proof.
theorem j45_mumford_representation (k : Type*) [Field k] [Fact ((5 : k) ≠ 0)]
    (h2 : (2 : k) ≠ 0) (hsf : Squarefree (polyF45 k)) :
    J45MumfordRep k := by
  have h5 : (5 : k) ≠ 0 := Fact.out
  let S := nonZeroDivisors (CoordRing45 k); let K := FractionRing (CoordRing45 k)
  let F := curvePoly45 k; let fK := algebraMap (CoordRing45 k) K
  let sS : K → FractionalIdeal S K := FractionalIdeal.spanSingleton S
  let mk : (FractionalIdeal S K)ˣ →* ClassGroup (CoordRing45 k) := ClassGroup.mk K
  have hcrRe (r p q : k[X]) : crRe r * (⟨p, q⟩ : CoordRing45 k) = ⟨r * p, r * q⟩ := by
    apply QuadraticAlgebra.ext <;> simp
  have hcrY (p q : k[X]) : (⟨0, 1⟩ : CoordRing45 k) * ⟨p, q⟩ = ⟨F * q, p⟩ := by
    apply QuadraticAlgebra.ext <;> simp [F, mul_comm]
  have hcrConj (c b : k[X]) :
      (⟨b, 1⟩ : CoordRing45 k) * ⟨-(c * b), c⟩ = crRe (c * (F - b ^ 2)) := by
    apply QuadraticAlgebra.ext <;>
      simp only [crRe_re, crRe_im, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, F] <;> ring
  have hreNe {a : k[X]} (ha : a ≠ 0) : crRe a ≠ 0 := fun h => ha (congrArg QuadraticAlgebra.re h)
  have hfK {x : CoordRing45 k} (hx : x ≠ 0) : fK x ≠ 0 :=
    (map_ne_zero_iff fK (IsFractionRing.injective _ _)).mpr hx
  have hM {I₁ I₂ : Ideal (CoordRing45 k)} {x y} (hx : x ∈ I₁) (hy : y ∈ I₂) (r : k[X]) :
      crRe r * (x * y) ∈ I₁ * I₂ := Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hy)
  have hdegF : F.natDegree = 5 := by
    rw [show F = C (5 : k) * X ^ 5 + (-(25 : k[X]) * X ^ 3 + 20 * X + 25) by
        simp only [F, curvePoly45, polyF45, map_ofNat]; ring,
      natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul h5, natDegree_X_pow]
    rw [natDegree_C_mul h5, natDegree_X_pow]; compute_degree!
  have hFne : F ≠ 0 := fun h => by simp [h] at hdegF
  have hFsf : Squarefree F := fun r ⟨t, ht⟩ => hsf r ⟨C (5 : k)⁻¹ * t, by
    rw [← show C (5 : k)⁻¹ * F = polyF45 k from C_inv_mul h5 _, ht]; ring⟩
  have hdeg_norm_form (p q : k[X]) (hq : q ≠ 0) :
      (p ^ 2 - F * q ^ 2).natDegree = max (2 * p.natDegree) (5 + 2 * q.natDegree) := by
    have hFq : (F * q ^ 2).natDegree = 5 + 2 * q.natDegree := by
      rw [natDegree_mul hFne (pow_ne_zero 2 hq), natDegree_pow, hdegF]
    by_cases hp : p = 0
    · simp [hp, hFq]
    · have hpd : (p ^ 2).natDegree = 2 * p.natDegree := natDegree_pow p 2
      rcases lt_or_gt_of_ne (show (p ^ 2).natDegree ≠ (F * q ^ 2).natDegree by omega) with h | h
      · rw [natDegree_sub_eq_right_of_natDegree_lt h, hFq]; omega
      · rw [natDegree_sub_eq_left_of_natDegree_lt h, hpd]; omega
  have hF_sub_sq (b : k[X]) : F - b ^ 2 ≠ 0 ∧ (F - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
    have hdeg : (F - b ^ 2).natDegree = max 5 (2 * b.natDegree) := by
      rw [show F - b ^ 2 = -(b ^ 2 - F * 1 ^ 2) by ring, natDegree_neg,
        hdeg_norm_form b 1 one_ne_zero]; simp [max_comm]
    exact ⟨fun h0 => by simp [h0] at hdeg; omega, hdeg⟩
  have hbezout {a b q : k[X]} (hq : F - b ^ 2 = a * q) :
      ∃ u v w : k[X], u * a + v * q + w * (2 * b) = 1 := by
    let J : Ideal k[X] := Ideal.span {a, q, 2 * b}; let g := Submodule.IsPrincipal.generator J
    have hJ : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hdvd (x : k[X]) (hx : x ∈ ({a, q, 2 * b} : Set k[X])) : g ∣ x :=
      Ideal.mem_span_singleton.mp (hJ ▸ Ideal.subset_span hx)
    have hgb : g ∣ b := let ⟨t, ht⟩ := hdvd (2 * b) (by simp); ⟨C (2 : k)⁻¹ * t, by
      rw [← C_inv_mul h2 b, show C (2 : k) * b = g * t from ht]; ring⟩
    have htop : J = ⊤ := hJ ▸ Ideal.span_singleton_eq_top.mpr <| hFsf g <| by
      rw [show F = a * q + b * b by linear_combination hq]
      exact dvd_add (mul_dvd_mul (hdvd a (by simp)) (hdvd q (by simp))) (mul_dvd_mul hgb hgb)
    rcases Submodule.mem_span_insert.mp (show (1 : k[X]) ∈ J by rw [htop]; trivial) with
      ⟨u, z, hz, h1⟩
    rcases Ideal.mem_span_pair.mp hz with ⟨v, w, rfl⟩
    exact ⟨u, v, w, by rw [smul_eq_mul] at h1; linear_combination -h1⟩
  have hmum_cong {a b₁ b₂ t : k[X]} (ht : b₁ - b₂ = a * t) : M45 a b₁ = M45 a b₂ := by
    have hle : ∀ {x y s : k[X]}, x - y = a * s → M45 a x ≤ M45 a y := fun {x y s} hs => by
      rw [j45MumfordIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe]
      · exact mumA a y
      · convert Ideal.sub_mem _ (mumB a y) (Ideal.mul_mem_right (crRe s) _ (mumA a y)) using 1
        apply QuadraticAlgebra.ext <;> simp; linear_combination -hs
    exact le_antisymm (hle ht) (hle (s := -t) (by linear_combination -ht))
  have h_monic_gen (J : Ideal k[X]) (hJ : J ≠ ⊥) : ∃ g : k[X], g.Monic ∧ J = Ideal.span {g} := by
    let g := Submodule.IsPrincipal.generator J
    have hJg : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg : g ≠ 0 := fun h => hJ (by rw [← hJg, h, Ideal.span_singleton_eq_bot])
    exact ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hg, by
      rw [Ideal.span_singleton_mul_right_unit
        (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)).isUnit), hJg]⟩
  have h_hnf : ∀ I : Ideal (CoordRing45 k), I ≠ ⊥ →
      ∃ c a b : k[X], c.Monic ∧ a.Monic ∧ b.degree < a.degree ∧
        a ∣ F - b ^ 2 ∧ I = Ideal.span {crRe c} * M45 a b := by
    intro I hI
    let J_im : Ideal k[X] :=
      { carrier := {q | ∃ p, (⟨p, q⟩ : CoordRing45 k) ∈ I}, zero_mem' := ⟨0, I.zero_mem⟩
        add_mem' := fun ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ => ⟨p₁ + p₂, I.add_mem h₁ h₂⟩
        smul_mem' := fun r _ ⟨p, hp⟩ => ⟨r * p, hcrRe r p _ ▸ I.mul_mem_left (crRe r) hp⟩ }
    have hJim_ne : J_im ≠ ⊥ := fun hbot => hI <| eq_bot_iff.mpr fun z hz => by
      have h0 : ∀ x, x ∈ J_im → x = 0 := fun x hx => by rwa [hbot] at hx
      exact QuadraticAlgebra.ext (h0 z.re ⟨F * z.im, hcrY z.re z.im ▸ I.mul_mem_left ⟨0, 1⟩ hz⟩)
        (h0 z.im ⟨z.re, by simpa using hz⟩)
    rcases h_monic_gen J_im hJim_ne with ⟨c, hc_monic, hJim_eq⟩
    rcases (hJim_eq ▸ Ideal.subset_span (Set.mem_singleton c) : c ∈ J_im) with ⟨p₀, hp₀⟩
    have hp₀_mem : p₀ ∈ J_im := ⟨F * c, hcrY p₀ c ▸ I.mul_mem_left ⟨0, 1⟩ hp₀⟩
    rcases Ideal.mem_span_singleton.mp (hJim_eq ▸ hp₀_mem) with ⟨b₀', hb₀'⟩
    let b₀ := -b₀'; let J_re : Ideal k[X] := I.comap crRe
    have hb₀_in : (⟨-(c * b₀), c⟩ : CoordRing45 k) ∈ I := by simpa [b₀, hb₀'] using hp₀
    have hnorm_in {x : k[X]} (hx : (⟨-(c * x), c⟩ : CoordRing45 k) ∈ I) : c * (F - x ^ 2) ∈ J_re :=
      show crRe _ ∈ I from hcrConj c x ▸ I.mul_mem_left ⟨x, 1⟩ hx
    have hJre_ne : J_re ≠ ⊥ := fun hbot => mul_ne_zero hc_monic.ne_zero (hF_sub_sq b₀).1 <| by
      have := hnorm_in hb₀_in; rwa [hbot] at this
    rcases h_monic_gen J_re hJre_ne with ⟨d, hd_monic, hJre_eq⟩
    have hd_in : crRe d ∈ I := show d ∈ J_re from hJre_eq ▸ Ideal.subset_span (Set.mem_singleton d)
    have hd_im : d ∈ J_im := ⟨0, by
      convert I.mul_mem_left (⟨0, 1⟩ : CoordRing45 k) hd_in using 1; apply QuadraticAlgebra.ext <;>
        simp⟩
    rcases Ideal.mem_span_singleton.mp (hJim_eq ▸ hd_im) with ⟨a, ha_eq⟩
    have ha_monic : a.Monic := by
      rw [Monic]; simpa [hd_monic.leadingCoeff, hc_monic.leadingCoeff, leadingCoeff_mul] using
        (congrArg leadingCoeff ha_eq).symm
    let b := b₀ %ₘ a; let qb := b₀ /ₘ a; have hdiv : b + a * qb = b₀ := modByMonic_add_div b₀ a
    have hcb_in : (⟨-(c * b), c⟩ : CoordRing45 k) ∈ I := by
      convert I.add_mem hb₀_in (I.mul_mem_left (crRe qb) hd_in) using 1
      apply QuadraticAlgebra.ext <;> simp [ha_eq]; linear_combination -c * hdiv
    have ha_dvd : a ∣ F - b ^ 2 := (mul_dvd_mul_iff_left hc_monic.ne_zero).mp <| by
      have := hnorm_in hcb_in; rwa [hJre_eq, Ideal.mem_span_singleton, ha_eq] at this
    refine ⟨c, a, b, hc_monic, ha_monic, degree_modByMonic_lt b₀ ha_monic, ha_dvd,
      le_antisymm ?_ ?_⟩
    · intro z hz
      have hzim : z.im ∈ Ideal.span {c} := hJim_eq ▸ (⟨z.re, by simpa using hz⟩ : z.im ∈ J_im)
      rcases Ideal.mem_span_singleton.mp hzim with ⟨r, hr⟩
      have hzre : z.re + r * c * b ∈ J_re := by
        change crRe (z.re + r * c * b) ∈ I
        convert I.sub_mem hz (I.mul_mem_left (crRe r) hcb_in) using 1
        apply QuadraticAlgebra.ext <;> (simp [hr]; ring)
      rcases Ideal.mem_span_singleton.mp (hJre_eq ▸ hzre) with ⟨s, hs⟩
      have hc_sp : crRe c ∈ Ideal.span {crRe c} := Ideal.subset_span (Set.mem_singleton _)
      convert Ideal.add_mem _ (hM hc_sp (mumA a b) s) (hM hc_sp (mumB a b) r) using 1
      apply QuadraticAlgebra.ext <;> simp [hr]
      · rw [ha_eq] at hs; linear_combination hs
      · ring
    · rw [j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, rfl, _, (rfl | rfl), rfl⟩ <;> dsimp only <;> rw [SetLike.mem_coe, hcrRe]
      · rw [← ha_eq, mul_zero]; exact hd_in
      · rw [mul_one, mul_neg]; exact hcb_in
  have h_conj (a b : k[X]) (_ : a.Monic) :
      a ∣ F - b ^ 2 → M45 a b * M45 a (-b) = Ideal.span {crRe a} := by
    rintro ⟨q, hq⟩; apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, (rfl | rfl), _, (rfl | rfl), rfl⟩ <;>
        rw [SetLike.mem_coe, Ideal.mem_span_singleton] <;>
        first
        | exact dvd_mul_right _ _
        | exact dvd_mul_left _ _
        | exact ⟨crRe q, by apply QuadraticAlgebra.ext <;> simp; linear_combination hq⟩
    · rw [Ideal.span_singleton_le_iff_mem]; rcases hbezout hq with ⟨u, v, w, huvw⟩
      convert Ideal.add_mem _ (Ideal.add_mem _ (hM (mumA a b) (mumA a (-b)) u)
        (hM (mumB a b) (mumB a (-b)) v)) (Ideal.sub_mem _ (hM (mumA a b) (mumB a (-b)) w)
          (hM (mumB a b) (mumA a (-b)) w)) using 1
      apply QuadraticAlgebra.ext <;> simp; linear_combination -a * huvw - v * hq
  let mkUnit (a b : k[X]) (ha : a.Monic) (hdvd : a ∣ F - b ^ 2) : (FractionalIdeal S K)ˣ :=
    Units.mkOfMulEqOne (M45 a b : FractionalIdeal S K)
      (sS (fK (crRe a))⁻¹ * (M45 a (-b) : FractionalIdeal S K)) <| by
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, h_conj a b ha hdvd,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ (hfK (hreNe ha.ne_zero)), FractionalIdeal.spanSingleton_one]
  have h_ded : IsDedekindDomain (CoordRing45 k) := by
    rw [isDedekindDomain_iff_mul_inv_cancel (K := K)]
    intro J hJ; rw [FractionalIdeal.mul_inv_cancel_iff_isUnit K]
    rcases FractionalIdeal.exists_eq_spanSingleton_mul J with ⟨x, I, hx_ne, hJ_eq⟩
    rcases h_hnf I (fun h => hJ (by
      rw [FractionalIdeal.bot_eq_zero, hJ_eq, FractionalIdeal.coeIdeal_eq_zero.mpr h, mul_zero]))
      with ⟨c, a, b, hc_monic, ha_monic, _, ha_dvd, hI_eq⟩
    rw [hJ_eq, hI_eq, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
    refine IsUnit.mul (isUnit_iff_exists_inv.mpr ⟨sS ((fK x)⁻¹ * fK (crRe c))⁻¹, ?_⟩)
      (mkUnit a b ha_monic ha_dvd).isUnit
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero (hfK hx_ne)) (hfK (hreNe hc_monic.ne_zero))),
      FractionalIdeal.spanSingleton_one]
  have mk_mul_one {U₁ U₂ : (FractionalIdeal S K)ˣ} {I₁ I₂ : Ideal (CoordRing45 k)}
      {w : CoordRing45 k} (h₁ : (U₁ : FractionalIdeal S K) = I₁)
      (h₂ : (U₂ : FractionalIdeal S K) = I₂) (hw : w ≠ 0) (hp : I₁ * I₂ = Ideal.span {w}) :
      mk (U₁ * U₂) = 1 := (ClassGroup.mk_eq_one_of_coe_ideal (by
    rw [Units.val_mul, h₁, h₂, FractionalIdeal.coeIdeal_mul])).mpr ⟨w, hw, hp⟩
  have h_red_prod {a b q : k[X]} (hq : F - b ^ 2 = a * q) :
      M45 a b * M45 (q * C q.leadingCoeff⁻¹) b = Ideal.span {⟨-b, 1⟩} := by
    have hq_ne : q ≠ 0 := fun h0 => (hF_sub_sq b).1 (by rw [hq, h0, mul_zero])
    let cq := q.leadingCoeff; have hcq : cq ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
    let a' := q * C cq⁻¹; have hqa' : q = C cq * a' := monic_norm_eq hq_ne
    apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, (rfl | rfl), _, (rfl | rfl), rfl⟩ <;>
        rw [SetLike.mem_coe, Ideal.mem_span_singleton] <;>
        first
        | exact dvd_mul_left _ _
        | exact dvd_mul_right _ _
        | refine ⟨⟨C cq⁻¹ * b, C cq⁻¹⟩, ?_⟩
      have h1 : C cq⁻¹ * (F - b ^ 2) = a * a' := by
        rw [hq, hqa', mul_left_comm (C cq⁻¹), C_inv_mul hcq]
      apply QuadraticAlgebra.ext <;> simp
      · linear_combination -h1
      · ring
    · rw [Ideal.span_singleton_le_iff_mem]; rcases hbezout hq with ⟨u, v, w, huvw⟩
      convert Ideal.add_mem _ (Ideal.add_mem _ (hM (mumA a b) (mumB a' b) u)
        (hM (mumB a b) (mumA a' b) (v * C cq))) (Ideal.sub_mem _
          (hM (mumA a b) (mumA a' b) (w * C cq)) (hM (mumB a b) (mumB a' b) w)) using 1
      apply QuadraticAlgebra.ext <;> simp
      · linear_combination b * huvw + w * hq + (w * a - b * v) * hqa'
      · linear_combination -huvw + v * hqa'
  have h_reduce : ∀ (D : J45 k) (n : ℕ) (a b : k[X]),
      a.Monic → a.natDegree = n → b.degree < a.degree → a ∣ F - b ^ 2 →
      j45ClassOfIdeal D (M45 a b) →
      ∃ p : k[X] × k[X], IsReducedMumford45 p.1 p.2 ∧ j45ClassOfIdeal D (M45 p.1 p.2) := by
    intro D n; induction n using Nat.strong_induction_on with | h n ih =>
      intro a b ha hdeg hbd hdvd hD
      by_cases hle2 : n ≤ 2
      · exact ⟨(a, b), ⟨ha, hdeg ▸ hle2, hbd, hdvd⟩, hD⟩
      · rcases hdvd with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun h0 => (hF_sub_sq b).1 (by rw [hq, h0, mul_zero])
        let cq := q.leadingCoeff; let a' := q * C cq⁻¹
        have ha' : a'.Monic := monic_mul_leadingCoeff_inv hq_ne
        have ha'_dvd : a' ∣ F - b ^ 2 := ⟨a * C cq, by rw [hq, monic_norm_eq hq_ne]; ring⟩
        let b' := (-b) %ₘ a'; let qb' := (-b) /ₘ a'
        have hdiv' : b' + a' * qb' = -b := modByMonic_add_div (-b) a'
        have ha'_dvd_b' : a' ∣ F - b' ^ 2 :=
          (show F - b' ^ 2 = (F - b ^ 2) + a' * (qb' * (-b + b')) by
            linear_combination -(-b + b') * hdiv') ▸ dvd_add ha'_dvd (dvd_mul_right a' _)
        have hdeg_lt : a'.natDegree < n := by
          have hb_nat : b.natDegree < n := by
            by_cases hb0 : b = 0
            · simp [hb0]; omega
            · exact hdeg ▸ WithBot.coe_lt_coe.mp (by
                rwa [degree_eq_natDegree hb0, degree_eq_natDegree ha.ne_zero] at hbd)
          have hsum := (hF_sub_sq b).2
          rw [hq, natDegree_mul ha.ne_zero hq_ne, hdeg,
            ← natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq_ne))] at hsum
          dsimp only [a', cq]; omega
        rcases hD with ⟨U₁, hU₁, hD_eq⟩
        let U₂ := mkUnit a' b ha' ha'_dvd; let U₄ := mkUnit a' b' ha' ha'_dvd_b'
        have h12 := mk_mul_one hU₁ (U₂ := U₂) rfl
          (fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0)) (h_red_prod hq)
        have h24 := mk_mul_one (U₁ := U₂) (U₂ := U₄) rfl rfl (hreNe ha'.ne_zero)
          ((hmum_cong (a := a') (b₁ := -b) (b₂ := b') (t := qb')
            (by linear_combination -hdiv')) ▸ h_conj a' b ha' ha'_dvd)
        rw [map_mul] at h12 h24
        exact ih a'.natDegree hdeg_lt a' b' ha' rfl (degree_modByMonic_lt (-b) ha') ha'_dvd_b'
          ⟨U₄, rfl, hD_eq.trans (congrArg Additive.ofMul <| by
            rw [← mul_one (mk U₁), ← h24, ← mul_assoc, h12, one_mul])⟩
  have h_exists (D : J45 k) : ∃ p : k[X] × k[X], IsReducedMumford45 p.1 p.2 ∧
      j45ClassOfIdeal D (M45 p.1 p.2) := by
    obtain ⟨C, rfl⟩ : ∃ C, Additive.ofMul C = D := ⟨Additive.toMul D, rfl⟩
    refine ClassGroup.induction K (fun U => ?_) C
    rcases FractionalIdeal.exists_eq_spanSingleton_mul U.val with ⟨x, I, hx_ne, hU_eq⟩
    rcases h_hnf I (fun hbot => one_ne_zero <| by
      rw [← U.val_inv, hU_eq, FractionalIdeal.coeIdeal_eq_zero.mpr hbot, mul_zero, zero_mul])
      with ⟨c, a, b, hc_monic, ha_monic, hbd, ha_dvd, hI_eq⟩
    let Uab := mkUnit a b ha_monic ha_dvd
    have hxmap := hfK hx_ne; have hcmap := hfK (hreNe hc_monic.ne_zero)
    let y : Kˣ := Units.mk0 (fK x * (fK (crRe c))⁻¹) (mul_ne_zero hxmap (inv_ne_zero hcmap))
    have hUy : U * toPrincipalIdeal (CoordRing45 k) K y = Uab := Units.ext <| by
      rw [Units.val_mul, coe_toPrincipalIdeal, hU_eq, hI_eq, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_span_singleton]
      change (sS (fK x)⁻¹ * (sS (fK (crRe c)) * (M45 a b : FractionalIdeal S K))) *
        sS (fK x * (fK (crRe c))⁻¹) = (M45 a b : FractionalIdeal S K)
      rw [mul_right_comm, FractionalIdeal.spanSingleton_mul_spanSingleton, ← mul_assoc,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        show (fK x)⁻¹ * (fK x * (fK (crRe c))⁻¹) * fK (crRe c) = 1 by
          rw [← mul_assoc (fK x)⁻¹, inv_mul_cancel₀ hxmap, one_mul, inv_mul_cancel₀ hcmap],
        FractionalIdeal.spanSingleton_one, one_mul]
    exact h_reduce _ a.natDegree a b ha_monic rfl hbd ha_dvd
      ⟨Uab, rfl, congrArg Additive.ofMul (ClassGroup.mk_eq_mk.mpr ⟨y, hUy⟩)⟩
  have h_unique (D : J45 k) (a₁ b₁ a₂ b₂ : k[X])
      (h1 : IsReducedMumford45 a₁ b₁) (h2' : IsReducedMumford45 a₂ b₂)
      (hc1 : j45ClassOfIdeal D (M45 a₁ b₁)) (hc2 : j45ClassOfIdeal D (M45 a₂ b₂)) :
      a₁ = a₂ ∧ b₁ = b₂ := by
    rcases h1 with ⟨ha₁, hdeg₁, hbd₁, hdvd₁⟩; rcases h2' with ⟨ha₂, hdeg₂, hbd₂, hdvd₂⟩
    rcases hc1 with ⟨U₁, hU₁, hD₁⟩; rcases hc2 with ⟨U₂, hU₂, hD₂⟩
    let U₂' := mkUnit a₂ (-b₂) ha₂ (by simpa [neg_sq] using hdvd₂)
    have h12' : mk (U₁ * U₂') = 1 := by
      rw [map_mul, Additive.ofMul.injective (hD₁.symm.trans hD₂), ← map_mul]
      exact mk_mul_one hU₂ (U₂ := U₂') rfl (hreNe ha₂.ne_zero) (h_conj a₂ b₂ ha₂ hdvd₂)
    rcases (ClassGroup.mk_eq_one_of_coe_ideal (by
      rw [Units.val_mul, hU₁, FractionalIdeal.coeIdeal_mul]; rfl)).mp h12' with ⟨w, hw_ne, hJ_eq⟩
    let σ : CoordRing45 k →+* CoordRing45 k :=
      { toFun := fun z => ⟨z.re, -z.im⟩
        map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.im_one]
        map_mul' := fun _ _ => by apply QuadraticAlgebra.ext <;> simp; ring
        map_zero' := by apply QuadraticAlgebra.ext <;> simp
        map_add' := fun _ _ => by apply QuadraticAlgebra.ext <;> simp; ring }
    have hσ_mum (a b : k[X]) : Ideal.map σ (M45 a b) = M45 a (-b) := by
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span, Set.image_pair,
        show σ ⟨a, 0⟩ = ⟨a, 0⟩ by apply QuadraticAlgebra.ext <;> simp [σ],
        show σ ⟨-b, 1⟩ = -⟨-(-b), 1⟩ by apply QuadraticAlgebra.ext <;> simp [σ],
        Ideal.span_insert, Ideal.span_singleton_neg, ← Ideal.span_insert]
    have hJ_conj : M45 a₁ (-b₁) * M45 a₂ b₂ = Ideal.span {σ w} := by
      have hm := congrArg (Ideal.map σ) hJ_eq
      rwa [Ideal.map_mul, hσ_mum, hσ_mum, neg_neg, Ideal.map_span, Set.image_singleton] at hm
    have hnorm_ideal : Ideal.span {crRe (QuadraticAlgebra.norm w)} =
        Ideal.span {crRe (a₁ * a₂)} := by
      have hwσ : w * σ w = crRe (QuadraticAlgebra.norm w) := by
        apply QuadraticAlgebra.ext <;> simp [σ, QuadraticAlgebra.norm_def] <;> ring
      rw [← hwσ, ← Ideal.span_singleton_mul_span_singleton, ← hJ_eq, ← hJ_conj,
        mul_mul_mul_comm, mul_comm (M45 a₂ (-b₂)), h_conj a₁ b₁ ha₁ hdvd₁,
        h_conj a₂ b₂ ha₂ hdvd₂, Ideal.span_singleton_mul_span_singleton, ← map_mul]
    have hspan_re {x y : k[X]} (h : crRe x ∈ Ideal.span {crRe y}) : y ∣ x :=
      let ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
      ⟨z.re, by simpa using congrArg QuadraticAlgebra.re hz⟩
    have hdvd_n1 := hspan_re (hnorm_ideal ▸ Ideal.subset_span (Set.mem_singleton _))
    have hdvd_n2 := hspan_re (hnorm_ideal.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    have ha12_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁.ne_zero ha₂.ne_zero
    have hnw_ne : QuadraticAlgebra.norm w ≠ 0 := fun h0 => ha12_ne (zero_dvd_iff.mp (h0 ▸ hdvd_n2))
    have hdeg_norm : (QuadraticAlgebra.norm w).natDegree = a₁.natDegree + a₂.natDegree := by
      have h1 := natDegree_le_of_dvd hdvd_n1 hnw_ne
      have h2'' := natDegree_le_of_dvd hdvd_n2 ha12_ne
      rw [natDegree_mul ha₁.ne_zero ha₂.ne_zero] at h1 h2''; omega
    have hwim : w.im = 0 := by
      by_contra hq0
      have hge := hdeg_norm_form w.re w.im hq0
      rw [show w.re ^ 2 - F * w.im ^ 2 = QuadraticAlgebra.norm w by
        rw [QuadraticAlgebra.norm_def]; simp [F, sq, mul_assoc]] at hge; omega
    set p : k[X] := w.re; have hw_eq : w = crRe p := QuadraticAlgebra.ext rfl hwim
    have hp_ne : p ≠ 0 := fun h0 => hw_ne (by rw [hw_eq, h0]; rfl)
    have h2p_deg : 2 * p.natDegree = a₁.natDegree + a₂.natDegree := by
      rw [← hdeg_norm, hw_eq, QuadraticAlgebra.norm_def]; simpa [sq] using (natDegree_pow p 2).symm
    have hspan_im {x y : CoordRing45 k} (hx : x ∈ M45 a₁ b₁) (hy : y ∈ M45 a₂ (-b₂)) :
        p ∣ x.re * y.im + x.im * y.re := by
      rcases Ideal.mem_span_singleton.mp (hw_eq ▸ hJ_eq ▸ Ideal.mul_mem_mul hx hy) with ⟨z, hz⟩
      have him := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_mul, crRe_re, crRe_im, zero_mul, add_zero] at him
      exact ⟨z.im, him⟩
    have hp_dvd1 : p ∣ a₁ := by simpa using hspan_im (mumA a₁ b₁) (mumB a₂ (-b₂))
    have hp_dvd2 : p ∣ a₂ := by simpa using hspan_im (mumB a₁ b₁) (mumA a₂ (-b₂))
    have hp_deg1 := natDegree_le_of_dvd hp_dvd1 ha₁.ne_zero
    have hp_deg2 := natDegree_le_of_dvd hp_dvd2 ha₂.ne_zero
    have hmonic_eq (a : k[X]) (ha : a.Monic) (hpa : p ∣ a) (hdeq : a.natDegree = p.natDegree) :
        a = p * C p.leadingCoeff⁻¹ := by
      rcases hpa with ⟨t, ht⟩
      have htC : t = C (t.coeff 0) := eq_C_of_natDegree_eq_zero <| by
        have := congrArg natDegree ht
        rw [natDegree_mul hp_ne (fun h0 => ha.ne_zero (by rw [ht, h0, mul_zero])), hdeq] at this
        omega
      have hlc : p.leadingCoeff * t.coeff 0 = 1 := by
        have := congrArg leadingCoeff ht
        rw [ha.leadingCoeff, leadingCoeff_mul, htC, leadingCoeff_C] at this; exact this.symm
      rw [ht, htC, eq_inv_of_mul_eq_one_right hlc]
    have ha1_eq_p := hmonic_eq a₁ ha₁ hp_dvd1 (by omega)
    have ha_eq : a₁ = a₂ := ha1_eq_p.trans (hmonic_eq a₂ ha₂ hp_dvd2 (by omega)).symm
    have hp_dvd_sub : p ∣ b₂ - b₁ := by
      simpa [sub_eq_add_neg, add_comm] using hspan_im (mumB a₁ b₁) (mumB a₂ (-b₂))
    have ha1_dvd_sub : a₁ ∣ b₂ - b₁ := ha1_eq_p ▸ (associated_mul_unit_right p _
      (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp_ne)).isUnit)).dvd_iff_dvd_left.mp
        hp_dvd_sub
    exact ⟨ha_eq, (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt ha1_dvd_sub
      (lt_of_le_of_lt (degree_sub_le b₂ b₁) (max_lt (ha_eq ▸ hbd₂) hbd₁)))).symm⟩
  refine ⟨h_ded, h_hnf, h_conj, fun D => ?_⟩
  rcases h_exists D with ⟨p, hp_red, hp_cls⟩
  exact ⟨p, ⟨hp_red, hp_cls⟩, fun q ⟨hq_red, hq_cls⟩ => by
    rcases h_unique D q.1 q.2 p.1 p.2 hq_red hp_red hq_cls hp_cls with ⟨h1, h2⟩
    exact Prod.ext h1 h2⟩

end SingmastersConjecture
