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
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Helpers

@[expose] public section

namespace SingmastersConjecture

open scoped Polynomial
open Polynomial (C X aeval)

private theorem poly_factor_deg {p : ℕ} [Fact p.Prime] {P : (ZMod p)[X]} {d : ℕ}
    (hdeg : P.natDegree = d) (hd : 0 < d)
    (hno : ∀ u : (ZMod p)[X], u ∣ P → 1 ≤ u.natDegree → 2 * u.natDegree ≤ d → False) :
    Irreducible P := by
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv => ?_⟩
  by_contra hnu; push Not at hnu
  have hu_ne : u ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at huv; rw [huv, Polynomial.natDegree_zero] at hdeg; omega
  have hv_ne : v ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at huv; rw [huv, Polynomial.natDegree_zero] at hdeg; omega
  have hpos : ∀ w : (ZMod p)[X], w ≠ 0 → ¬ IsUnit w → 1 ≤ w.natDegree := fun w hw hnuw => by
    by_contra hlt; have h0 : w.natDegree = 0 := by omega
    apply hnuw; rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
      hw (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
  have hu_pos := hpos u hu_ne hnu.1; have hv_pos := hpos v hv_ne hnu.2
  have hadd : u.natDegree + v.natDegree = d := by
    rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hdeg]
  by_cases hle : 2 * u.natDegree ≤ d
  · exact hno u ⟨v, huv⟩ hu_pos hle
  · exact hno v ⟨u, by rw [huv, mul_comm]⟩ hv_pos (by omega)
private theorem quad_irreducible_of_euler (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (b c : ZMod p) (hΔ : (b ^ 2 - 4 * c) ^ ((p - 1) / 2) = -1) :
    Irreducible (X ^ 2 + C b * X + C c : (ZMod p)[X]) := by
  set P : (ZMod p)[X] := X ^ 2 + C b * X + C c; have hP_deg : P.natDegree = 2 := by
    rw [show P = X ^ 2 + (C b * X + C c) by simp only [P]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  refine poly_factor_deg hP_deg (by norm_num) fun u ⟨v, huv⟩ h1 h2 => ?_
  have hu1 : u.natDegree = 1 := by omega
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hu1; omega
  have hu_lc : u.coeff 1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hu_ne; rwa [Polynomial.leadingCoeff, hu1] at this
  have hu_eq : u = C (u.coeff 1) * X + C (u.coeff 0) := by
    ext k; match k with
    | 0 | 1 => simp
    | k + 2 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
  set r : ZMod p := -(u.coeff 0) * (u.coeff 1)⁻¹; have hr : P.eval r = 0 := by
    rw [huv, Polynomial.eval_mul, show u.eval r = 0 by
      rw [hu_eq]; simp [r]; field_simp [hu_lc]; ring, zero_mul]
  have hsq : (2 * r + b) ^ 2 = b ^ 2 - 4 * c := by
    have hP : r ^ 2 + b * r + c = 0 := by simpa [P] using hr
    linear_combination 4 * hP
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by have := hp.out.eq_two_or_odd; omega
  by_cases h2rb : 2 * r + b = 0
  · rw [show b ^ 2 - 4 * c = 0 by rw [← hsq, h2rb]; ring,
      zero_pow (by have := hp.out.two_le; omega)] at hΔ
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination hΔ)
  · have h1' : (2 * r + b) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2rb
    rw [← hodd, pow_mul, hsq, hΔ] at h1'; have hdvd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (show (2 : ZMod p) = 0 by linear_combination -h1')
    have := Nat.le_of_dvd (by norm_num) hdvd; have := hp.out.two_le; omega
private theorem zmod2_eval_f2 : ∀ r : ZMod 2, r ^ 5 + r ^ 3 + 1 ≠ 0 := by decide
private theorem zmod2_eq_one_of_ne_zero : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
private theorem euler29 : ((12 : ZMod 29) ^ 2 - 4 * 4) ^ ((29 - 1) / 2) = -1 := by decide
private theorem euler1009 : ((571 : ZMod 1009) ^ 2 - 4 * 997) ^ ((1009 - 1) / 2) = -1 := by
  have h0 : (571 : ZMod 1009) ^ 2 - 4 * 997 = 182 := by decide
  rw [h0, show (1009 - 1) / 2 = 8 * 9 * 7 by rfl, pow_mul, pow_mul]; decide
private theorem polyF45_mod2_irreducible : Irreducible (polyF45 (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hf2_eq : polyF45 (ZMod 2) = X ^ 5 + X ^ 3 + 1 := by
    calc polyF45 (ZMod 2) = X ^ 5 + X ^ 3 + 1 + 2 * (-3 * X ^ 3 + 2 * X + 2) := by
            simp only [polyF45]; ring
      _ = _ := by rw [h2z, zero_mul, add_zero]
  refine poly_factor_deg (by rw [hf2_eq]; compute_degree! : (polyF45 (ZMod 2)).natDegree = 5)
    (by norm_num) fun d hd h1 h2 => ?_
  have hd_ne : d ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at h1; omega
  have hlc : d.leadingCoeff = 1 :=
    zmod2_eq_one_of_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hd_ne)
  have hd_eval : ∀ r : ZMod 2, d.eval r = 1 := fun r => zmod2_eq_one_of_ne_zero _ fun h0 => by
    rcases hd with ⟨q, hq⟩
    exact zmod2_eval_f2 r (by simpa [h0] using congrArg (Polynomial.eval r) (hf2_eq.symm.trans hq))
  have hc0 : d.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, hd_eval 0]
  by_cases hd1 : d.natDegree = 1
  · have hd_eq : d = X + 1 := by
      ext k; match k with
      | 0 => simp [hc0]
      | 1 => have hc1 : d.coeff 1 = 1 := hd1 ▸ hlc; simp [hc1, Polynomial.coeff_one]
      | k + 2 => simp [Polynomial.coeff_X, Polynomial.coeff_one,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < k + 2)]
    have h := hd_eval 1; rw [hd_eq] at h; simp at h
  · have hd2 : d.natDegree = 2 := by omega
    have hd_form : d = X ^ 2 + C (d.coeff 1) * X + 1 := by
      ext k; match k with
      | 0 => simp [hc0]
      | 1 => simp [Polynomial.coeff_one]
      | 2 => have hc2 : d.coeff 2 = 1 := by rwa [Polynomial.leadingCoeff, hd2] at hlc
             simp [hc2, Polynomial.coeff_one]
      | k + 3 => simp [Polynomial.coeff_one,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < k + 3)]
    have hc1 : d.coeff 1 = 1 := zmod2_eq_one_of_ne_zero _ fun h0 => by
      have h := hd_eval 1; rw [hd_form, h0] at h; simp at h
    have hdiv_eq : polyF45 (ZMod 2) = d * (X ^ 3 + X ^ 2 + X) + (X + 1) := by
      rw [hf2_eq, show d = X ^ 2 + X + 1 by rw [hd_form, hc1, map_one, one_mul]]
      calc X ^ 5 + X ^ 3 + 1 = (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + X) + (X + 1) -
            2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
        _ = _ := by rw [h2z, zero_mul, sub_zero]
    have hd_rem : d ∣ X + 1 := by
      rw [show X + 1 = polyF45 (ZMod 2) - d * (X ^ 3 + X ^ 2 + X) by rw [hdiv_eq]; ring]
      exact dvd_sub hd (dvd_mul_right _ _)
    have hle := Polynomial.natDegree_le_of_dvd hd_rem (fun h0 => by
      have := congrArg (fun P => P.coeff 1) h0; simp [Polynomial.coeff_one] at this)
    have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    omega
private theorem polyF45_mod_eq (p : ℕ) (P h : ℤ[X]) (hfac : polyF45 ℤ = P + C (p : ℤ) * h) :
    polyF45 (ZMod p) = P.map (Int.castRingHom (ZMod p)) := by
  have := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hfac
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast,
    ZMod.natCast_self, map_zero, zero_mul, add_zero] at this
  simpa [polyF45] using this
section
variable [Fact (Irreducible (polyF45 ℚ))]
private theorem kd_linear (h_ok : integralClosure ℤ K45 = ZTheta45) (p : ℕ) [Fact p.Prime] (c : ℤ)
    (hdvd : (X + C c : ℤ[X]).map (Int.castRingHom (ZMod p)) ∣ polyF45 (ZMod p)) :
    ∃ v : SpecOK, v.asIdeal = Ideal.span {(p : OK45), aeval thetaO45 (X + C c : ℤ[X])} ∧
      v.asIdeal.IsMaximal ∧ Ideal.absNorm v.asIdeal = p := by
  have hm := Polynomial.monic_X_add_C c; have hdeg := Polynomial.natDegree_X_add_C c
  have hirr : Irreducible ((X + C c : ℤ[X]).map (Int.castRingHom (ZMod p))) :=
    Polynomial.irreducible_of_degree_eq_one
      (by rw [Polynomial.degree_eq_natDegree (hm.map _).ne_zero, hm.natDegree_map, hdeg]; rfl)
  rcases kummer_dedekind_prime h_ok p (X + C c) hm hirr hdvd with ⟨v, hsp, hmax, hnorm⟩
  rw [hdeg, pow_one] at hnorm; exact ⟨v, hsp, hmax, hnorm⟩
private theorem kd_quad (h_ok : integralClosure ℤ K45 = ZTheta45) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (b c : ℤ) (hΔ : ((b : ZMod p) ^ 2 - 4 * (c : ZMod p)) ^ ((p - 1) / 2) = -1)
    (hdvd : (X ^ 2 + C b * X + C c : ℤ[X]).map (Int.castRingHom (ZMod p)) ∣ polyF45 (ZMod p)) :
    ∃ v : SpecOK,
      v.asIdeal = Ideal.span {(p : OK45), aeval thetaO45 (X ^ 2 + C b * X + C c : ℤ[X])} ∧
      v.asIdeal.IsMaximal ∧ Ideal.absNorm v.asIdeal = p ^ 2 := by
  let g : ℤ[X] := X ^ 2 + C b * X + C c; have hm : g.Monic := by
    rw [show g = X ^ 2 + (C b * X + C c) by dsimp only [g]; ring]
    exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hdeg : g.natDegree = 2 := by
    rw [show g = X ^ 2 + (C b * X + C c) by dsimp only [g]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hirr : Irreducible (g.map (Int.castRingHom (ZMod p))) := by
    rw [show g.map (Int.castRingHom (ZMod p)) = X ^ 2 + C (b : ZMod p) * X + C (c : ZMod p) by
      simp [g]]
    exact quad_irreducible_of_euler p hp2 b c hΔ
  rcases kummer_dedekind_prime h_ok p g hm hirr hdvd with ⟨v, hsp, hmax, hnorm⟩
  exact ⟨v, hsp, hmax, by rwa [hdeg] at hnorm⟩
private theorem polyF45_primes_info (h_ok : integralClosure ℤ K45 = ZTheta45) :
    (∀ w : SpecOK, (29 : OK45) ∉ w.asIdeal → (1009 : OK45) ∉ w.asIdeal →
      w.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) ∧
    (∃ v₂ : SpecOK, (∀ w, (2 : OK45) ∈ w.asIdeal ↔ w = v₂) ∧ Ideal.absNorm v₂.asIdeal = 32) ∧
    (∃ v₂₉₁ v₂₉₂ : SpecOK, v₂₉₁ ≠ v₂₉₂ ∧ (∀ w, (29 : OK45) ∈ w.asIdeal ↔ w = v₂₉₁ ∨ w = v₂₉₂) ∧
      Ideal.absNorm v₂₉₁.asIdeal = 29 ∧ Ideal.absNorm v₂₉₂.asIdeal = 29 ^ 2 ∧
      v₂₉₂.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) ∧
    (∃ v₁ v₂ v₃ : SpecOK, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      (∀ w, (1009 : OK45) ∈ w.asIdeal ↔ w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
      Ideal.absNorm v₁.asIdeal = 1009 ∧ Ideal.absNorm v₂.asIdeal = 1009 ∧
      Ideal.absNorm v₃.asIdeal = 1009 ^ 2 ∧
      v₁.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 ∧
      v₃.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) := by
  let f'O : OK45 := 5 * thetaO45 ^ 4 - 15 * thetaO45 ^ 2 + 4
  have hf'_val : ∀ w : SpecOK, f'O ∉ w.asIdeal →
      w.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 := fun w hnm => by
    have hcoe : (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4 : K45) = algebraMap OK45 K45 f'O := by
      change _ = (f'O : K45); push_cast [f'O, thetaO45]; rfl
    rw [hcoe, w.valuation_of_algebraMap]; exact w.intValuation_eq_one_iff.mpr hnm
  have heq_of_span : ∀ (v₀ w : SpecOK) (x y : OK45), v₀.asIdeal = Ideal.span {x, y} →
      v₀.asIdeal.IsMaximal → x ∈ w.asIdeal → y ∈ w.asIdeal → w = v₀ :=
    fun v₀ w x y hsp hmax hx hy => IsDedekindDomain.HeightOneSpectrum.ext
      (hmax.eq_of_le w.isPrime.ne_top
        (by rw [hsp, Ideal.span_le]; rintro z (rfl | rfl) <;> assumption)).symm
  have hf'_of_bez : ∀ (w : SpecOK) (x y A B C : OK45), w.asIdeal = Ideal.span {y, x} →
      A * x + B * f'O - y * C = 1 →
      w.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 := fun w x y A B C hsp hbez =>
    hf'_val w fun hf' => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      rw [← hbez]; exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _
        (hsp ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        (Ideal.mul_mem_left _ _ hf')) (Ideal.mul_mem_right _ _
        (hsp ▸ Ideal.subset_span (Set.mem_insert _ _)))) isUnit_one)
  have hmem_p : ∀ (v : SpecOK) (x y : OK45), v.asIdeal = Ideal.span {x, y} → x ∈ v.asIdeal :=
    fun _ _ _ h => h ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hfac_mem : ∀ (w : SpecOK) (p : ℕ) (P h : ℤ[X]), (p : OK45) ∈ w.asIdeal →
      polyF45 ℤ = P + C (p : ℤ) * h → aeval thetaO45 P ∈ w.asIdeal := fun w p P h hpw hfac => by
    have h0 := thetaO45_aeval_polyF45
    rw [hfac, map_add, map_mul, Polynomial.aeval_C, eq_intCast, Int.cast_natCast] at h0
    rw [show aeval thetaO45 P = -(p : OK45) * aeval thetaO45 h by linear_combination h0, neg_mul]
    exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hpw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w h29 h1009; refine hf'_val w fun hf' => ?_
    have hbez : (-730 * thetaO45 ^ 4 - 500 * thetaO45 ^ 3 + 2340 * thetaO45 ^ 2 -
        125 * thetaO45 + 284) * f'O = (29 : OK45) * 1009 := by
      linear_combination -(3650 * thetaO45 ^ 3 + 2500 * thetaO45 ^ 2 - 4400 * thetaO45 + 5625) *
        thetaO45_poly_eq
    exact (w.isPrime.mem_or_mem (hbez ▸ Ideal.mul_mem_left _ _ hf')).elim h29 h1009
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hf2_map : (polyF45 ℤ).map (Int.castRingHom (ZMod 2)) = polyF45 (ZMod 2) := by
      simp [polyF45]
    rcases kummer_dedekind_prime h_ok 2 (polyF45 ℤ) (polyF45_monic ℤ)
        (hf2_map ▸ polyF45_mod2_irreducible) (hf2_map ▸ dvd_refl _) with
      ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
    refine ⟨v₂, fun w => ⟨fun h2w => heq_of_span v₂ w _ _ hv₂_eq hv₂_max h2w
      (by rw [thetaO45_aeval_polyF45]; exact Ideal.zero_mem _), fun h => h ▸ hmem_p _ _ _ hv₂_eq⟩,
      by rw [hv₂_norm, polyF45_natDegree]; norm_num⟩
  · have : Fact (Nat.Prime 29) := ⟨by norm_num⟩; let m29 := Int.castRingHom (ZMod 29)
    let g₁ : ℤ[X] := X + C (-4); let g₂ : ℤ[X] := X ^ 2 + C 12 * X + C 4
    let h₂₉ : ℤ[X] := 3 * X ^ 3 - 16 * X ^ 2 + 20 * X + 9
    have hfac : polyF45 ℤ = g₁ ^ 3 * g₂ + C (29 : ℤ) * h₂₉ := by
      simp only [polyF45, g₁, g₂, h₂₉, map_neg, map_ofNat]; ring
    let g₁b := g₁.map m29; let g₂b := g₂.map m29
    have hfac_bar : polyF45 (ZMod 29) = g₁b ^ 3 * g₂b := by
      have h := polyF45_mod_eq 29 (g₁ ^ 3 * g₂) h₂₉ hfac
      rwa [Polynomial.map_mul, Polynomial.map_pow] at h
    rcases kd_linear h_ok 29 (-4) ⟨g₁b ^ 2 * g₂b, by rw [hfac_bar]; dsimp only [g₁b, g₁, m29]; ring⟩
      with ⟨v₁, hv₁_eq, hv₁_max, hv₁_norm⟩
    rcases kd_quad h_ok 29 (by norm_num) 12 4 euler29
      ⟨g₁b ^ 3, by rw [hfac_bar]; dsimp only [g₂b, g₂, m29]; ring⟩ with
      ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
    refine ⟨v₁, v₂, fun h => by rw [h, hv₂_norm] at hv₁_norm; omega,
      fun w => ⟨fun h29w => ?_, fun h => h.elim (· ▸ hmem_p _ _ _ hv₁_eq)
        (· ▸ hmem_p _ _ _ hv₂_eq)⟩, hv₁_norm, hv₂_norm, ?_⟩
    · have hmem := hfac_mem w 29 (g₁ ^ 3 * g₂) h₂₉ h29w hfac; rw [map_mul, map_pow] at hmem
      exact (w.isPrime.mem_or_mem hmem).elim
        (fun h1 => Or.inl (heq_of_span v₁ w _ _ hv₁_eq hv₁_max h29w
          (w.isPrime.mem_of_pow_mem 3 h1)))
        (fun h2 => Or.inr (heq_of_span v₂ w _ _ hv₂_eq hv₂_max h29w h2))
    · exact hf'_of_bez v₂ (aeval thetaO45 g₂) 29
        (-9 * thetaO45 ^ 3 - 11 * thetaO45 ^ 2 - 8 * thetaO45 + 4) (-4 * thetaO45 - 11)
        (-thetaO45 ^ 5 - 6 * thetaO45 ^ 4 - 4 * thetaO45 ^ 3 + thetaO45 ^ 2 - 1) hv₂_eq
        (by simp only [g₂, f'O, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            simp only [eq_intCast, Int.cast_ofNat]; ring)
  · have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩; let m1009 := Int.castRingHom (ZMod 1009)
    let g₁ : ℤ[X] := X + C 80; let g₂ : ℤ[X] := X + C 179
    let g₃ : ℤ[X] := X ^ 2 + C 571 * X + C 997
    let h₁₀₀₉ : ℤ[X] := -X ^ 4 - 309 * X ^ 3 - 37313 * X ^ 2 - 1510537 * X - 2532795
    have hfac : polyF45 ℤ = g₁ * g₂ ^ 2 * g₃ + C (1009 : ℤ) * h₁₀₀₉ := by
      simp only [polyF45, g₁, g₂, g₃, h₁₀₀₉, map_ofNat]; ring
    let g₁b := g₁.map m1009; let g₂b := g₂.map m1009; let g₃b := g₃.map m1009
    have hfac_bar : polyF45 (ZMod 1009) = g₁b * g₂b ^ 2 * g₃b := by
      have h := polyF45_mod_eq 1009 (g₁ * g₂ ^ 2 * g₃) h₁₀₀₉ hfac
      rwa [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow] at h
    rcases kd_linear h_ok 1009 80
      ⟨g₂b ^ 2 * g₃b, by rw [hfac_bar]; dsimp only [g₁b, g₁, m1009]; ring⟩ with
      ⟨v₁, hv₁_eq, hv₁_max, hv₁_norm⟩
    rcases kd_linear h_ok 1009 179
      ⟨g₁b * g₂b * g₃b, by rw [hfac_bar]; dsimp only [g₂b, g₂, m1009]; ring⟩ with
      ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
    rcases kd_quad h_ok 1009 (by norm_num) 571 997 euler1009
      ⟨g₁b * g₂b ^ 2, by rw [hfac_bar]; dsimp only [g₃b, g₃, m1009]; ring⟩ with
      ⟨v₃, hv₃_eq, hv₃_max, hv₃_norm⟩
    have hne12 : v₁ ≠ v₂ := fun h => v₁.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _ (by
      have h1eq : 265 * (aeval thetaO45 g₂ - aeval thetaO45 g₁) - 26 * (1009 : OK45) = 1 := by
        simp only [g₁, g₂, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
        simp only [eq_intCast, Int.cast_ofNat]; ring
      rw [← h1eq]; exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _
        (h ▸ hv₂_eq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (hv₁_eq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
        (Ideal.mul_mem_left _ _ (hmem_p _ _ _ hv₁_eq))) isUnit_one
    refine ⟨v₁, v₂, v₃, hne12, fun h => by rw [h, hv₃_norm] at hv₁_norm; omega,
      fun h => by rw [h, hv₃_norm] at hv₂_norm; omega, fun w => ⟨fun h1009w => ?_, ?_⟩,
      hv₁_norm, hv₂_norm, hv₃_norm, ?_, ?_⟩
    · have hmem := hfac_mem w 1009 (g₁ * g₂ ^ 2 * g₃) h₁₀₀₉ h1009w hfac
      rw [map_mul, map_mul, map_pow] at hmem
      exact (w.isPrime.mem_or_mem hmem).elim (fun h12 => (w.isPrime.mem_or_mem h12).elim
        (fun h1 => Or.inl (heq_of_span v₁ w _ _ hv₁_eq hv₁_max h1009w h1))
        (fun h2 => Or.inr (Or.inl (heq_of_span v₂ w _ _ hv₂_eq hv₂_max h1009w
          (w.isPrime.mem_of_pow_mem 2 h2)))))
        (fun h3 => Or.inr (Or.inr (heq_of_span v₃ w _ _ hv₃_eq hv₃_max h1009w h3)))
    · rintro (rfl | rfl | rfl)
      · exact hmem_p _ _ _ hv₁_eq
      · exact hmem_p _ _ _ hv₂_eq
      · exact hmem_p _ _ _ hv₃_eq
    · exact hf'_of_bez v₁ (aeval thetaO45 g₁) 1009
        (-643 * (5 * thetaO45 ^ 3 - 400 * thetaO45 ^ 2 + 31985 * thetaO45 - 2558800)) 643 130450619
        hv₁_eq (by simp only [g₁, f'O, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
                   simp only [eq_intCast, Int.cast_ofNat]; ring)
    · exact hf'_of_bez v₃ (aeval thetaO45 g₃) 1009
        (72 * thetaO45 ^ 3 + 84 * thetaO45 ^ 2 + 107 * thetaO45 - 39) (-418 * thetaO45 - 369)
        (-2 * thetaO45 ^ 5 + 39 * thetaO45 ^ 4 + 125 * thetaO45 ^ 3 + 149 * thetaO45 ^ 2 +
          82 * thetaO45 - 40) hv₃_eq
        (by simp only [g₃, f'O, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            simp only [eq_intCast, Int.cast_ofNat]; ring)
private structure UnramCtx where
  p : ℕ
  hp : p.Prime
  hp2 : p ≠ 2
  hp5 : p ≠ 5
  w : SpecOK
  wp : SpecZ
  hwp : wp.asIdeal = Ideal.span {(p : ℤ)}
  e : ℕ
  he : 1 ≤ e
  hpow : ∀ c : ℚ, w.valuation K45 (c : K45) = (wp.valuation ℚ c) ^ e
  hf' : w.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1
namespace UnramCtx
private noncomputable abbrev vK (U : UnramCtx) : Valuation K45 ValG := U.w.valuation K45
private noncomputable abbrev vP (U : UnramCtx) : Valuation ℚ ValG := U.wp.valuation ℚ
private theorem he0 (U : UnramCtx) : U.e ≠ 0 := by have := U.he; omega
private theorem vP_int (U : UnramCtx) (n : ℤ) : U.vP (n : ℚ) ≤ 1 := val_int_le_one U.wp n
private theorem vP2 (U : UnramCtx) : U.vP 2 = 1 :=
  val_unit_of_not_dvd U.hwp fun h => U.hp2 ((Nat.prime_dvd_prime_iff_eq U.hp Nat.prime_two).mp h)
private theorem vP5 (U : UnramCtx) : U.vP 5 = 1 :=
  val_unit_of_not_dvd U.hwp fun h => U.hp5 ((Nat.prime_dvd_prime_iff_eq U.hp (by norm_num)).mp h)
private theorem vK_eq1 (U : UnramCtx) {c : ℚ} (h : U.vP c = 1) : U.vK (c : K45) = 1 := by
  rw [vK, U.hpow c]; change U.vP c ^ U.e = 1; rw [h, one_pow]
private theorem vK2 (U : UnramCtx) : U.vK 2 = 1 := by simpa using U.vK_eq1 U.vP2
private theorem vK5 (U : UnramCtx) : U.vK 5 = 1 := by simpa using U.vK_eq1 U.vP5
private theorem vK_le1 (U : UnramCtx) {c : ℚ} (h : U.vP c ≤ 1) : U.vK (c : K45) ≤ 1 := by
  rw [vK, U.hpow c]; simpa using pow_le_pow_left₀ zero_le h U.e
private theorem vK_gt1 (U : UnramCtx) {c : ℚ} (h : 1 < U.vP c) : 1 < U.vK (c : K45) := by
  rw [vK, U.hpow c]; simpa using pow_lt_pow_left₀ h zero_le U.he0
private theorem vK_int (U : UnramCtx) (n : ℤ) : U.vK (n : K45) ≤ 1 := by
  simpa using U.vK_le1 (U.vP_int n)
private theorem vK_theta (U : UnramCtx) : U.vK theta45 ≤ 1 := by
  change U.w.valuation K45 (algebraMap OK45 K45 thetaO45) ≤ 1
  rw [U.w.valuation_of_algebraMap]; exact U.w.intValuation_le_one thetaO45
private theorem sq_of_vP (U : UnramCtx) {c : ℚ} (h : IsSquare (U.vP c)) :
    IsSquare (U.vK (c : K45)) := by
  rcases h with ⟨y, hy⟩
  exact ⟨y ^ U.e, by rw [vK, U.hpow c]; change U.vP c ^ U.e = _; rw [hy, mul_pow]⟩
private theorem taylor (U : UnramCtx) {r : ℚ} (hr : U.vK (r : K45) ≤ 1)
    (hlt1 : U.vK (theta45 - (r : K45)) < 1) :
    U.vK (5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5)) =
      U.vK (theta45 - (r : K45)) := by
  have hdn : U.vK ((r : K45) - theta45) = U.vK (theta45 - (r : K45)) := by
    rw [← neg_sub theta45 (r : K45), Valuation.map_neg]
  let G : K45 := (r : K45) ^ 3 + 2 * (r : K45) ^ 2 * theta45 + 3 * (r : K45) * theta45 ^ 2 +
    4 * theta45 ^ 3 - 5 * (r : K45) - 10 * theta45
  have htay : (r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5 = ((r : K45) - theta45) *
      ((5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) + ((r : K45) - theta45) * G) := by
    dsimp only [G]; linear_combination theta45_poly_eq
  have hG : U.vK G ≤ 1 := by
    dsimp only [G]
    repeat' first
      | apply val_sub_le_one | apply val_add_le_one | apply val_mul_le_one | apply val_pow_le_one
      | exact U.vK_int _ | exact hr | exact U.vK_theta
  have hlt : U.vK (((r : K45) - theta45) * G) < U.vK (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) := by
    rw [map_mul, hdn, U.hf']
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right hG (U.vK (theta45 - (r : K45)))) hlt1
  rw [map_mul, U.vK5, one_mul, htay, map_mul, hdn,
    Valuation.map_add_eq_of_lt_left U.vK hlt, U.hf', mul_one]
end UnramCtx
private theorem even_val_deg2_int (U : UnramCtx) {a b : ℚ[X]} (hred : IsReducedMumford45 a b)
    (hdeg : a.natDegree = 2) (hs1 : U.vP (-a.coeff 1) ≤ 1) (hs2 : U.vP (a.coeff 0) ≤ 1) :
    IsSquare (U.vK (aeval theta45 a)) := by
  rcases reduced_mumford_deg2 hred hdeg with ⟨ha_eq, hb_eq, hdiv_exact, hrem1, hrem0⟩
  set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
  set q₂ := 5 * s₁; set q₁ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  set q₀ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
  set q : ℚ[X] := 5 * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀
  have haeval : aeval theta45 a = theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45) := by
    rw [ha_eq]; simp
  have hbeval : aeval theta45 b = (b₁ : K45) * theta45 + (b₀ : K45) := by rw [hb_eq]; simp
  have hqeval : aeval theta45 q =
      5 * theta45 ^ 3 + (q₂ : K45) * theta45 ^ 2 + (q₁ : K45) * theta45 + (q₀ : K45) := by
    simp [q, map_ofNat]
  have haq_eq_b2 : aeval theta45 a * (-aeval theta45 q) = (aeval theta45 b) ^ 2 := by
    have h0 := congrArg (aeval theta45) hdiv_exact
    rw [map_sub, map_pow, map_mul, aeval_theta45_curvePoly45, zero_sub] at h0; linear_combination h0
  have hvKs1 := U.vK_le1 hs1; have hvKs2 := U.vK_le1 hs2
  have hq2K : (q₂ : K45) = 5 * (s₁ : K45) := by exact_mod_cast (rfl : q₂ = 5 * s₁)
  have hq1K : (q₁ : K45) = 5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25 := by
    exact_mod_cast (rfl : q₁ = 5 * s₁ ^ 2 - 5 * s₂ - 25)
  have hq0K : (q₀ : K45) = -(b₁ : K45) ^ 2 + 5 * (s₁ : K45) ^ 3 -
      10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45) := by
    exact_mod_cast (rfl : q₀ = -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)
  by_cases hb_int : U.vP b₁ ≤ 1 ∧ U.vP b₀ ≤ 1
  · have hvKb1 := U.vK_le1 hb_int.1
    have hvKq2 : U.vK (q₂ : K45) ≤ 1 := by rw [hq2K]; exact val_mul_le_one U.vK (U.vK_int 5) hvKs1
    have hvKq1 : U.vK (q₁ : K45) ≤ 1 := U.vK_le1 <| by
      dsimp only [q₁]
      repeat' first
        | apply val_sub_le_one | apply val_mul_le_one | apply val_pow_le_one
        | exact U.vP_int _ | exact hs1 | exact hs2
    have hvKq0 : U.vK (q₀ : K45) ≤ 1 := U.vK_le1 <| by
      dsimp only [q₀]
      repeat' first
        | exact U.vP_int _ | exact hb_int.1 | exact hs1 | exact hs2
        | apply val_sub_le_one | apply val_add_le_one | apply val_mul_le_one
        | apply val_pow_le_one | rw [Valuation.map_neg]
    have hvKa : U.vK (aeval theta45 a) ≤ 1 := by
      rw [haeval]
      repeat' first
        | apply val_add_le_one | apply val_sub_le_one | apply val_mul_le_one
        | apply val_pow_le_one | exact U.vK_theta | exact hvKs1 | exact hvKs2
    have hvKq : U.vK (aeval theta45 q) ≤ 1 := by
      rw [hqeval]
      repeat' first
        | apply val_add_le_one | apply val_mul_le_one | apply val_pow_le_one
        | exact U.vK_int _ | exact U.vK_theta | exact hvKq2 | exact hvKq1 | exact hvKq0
    rcases eq_or_lt_of_le hvKa with h1 | hlt1
    · rw [h1]; exact ⟨1, by simp⟩
    · have hvKq_eq1 : U.vK (aeval theta45 q) = 1 :=
        (eq_or_lt_of_le hvKq).resolve_right fun hqlt => by
          have hb_lt : U.vK (aeval theta45 b) < 1 := by
            by_contra hge; push Not at hge
            have hb2_lt : U.vK (aeval theta45 b) ^ 2 < 1 := by
              rw [← map_pow, ← haq_eq_b2, map_mul, Valuation.map_neg]
              exact lt_of_le_of_lt (by simpa using mul_le_mul_right hvKq _) hlt1
            exact not_lt_of_ge (by simpa using pow_le_pow_left₀ zero_le hge 2) hb2_lt
          have hderiv : 5 * (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) =
              2 * aeval theta45 b * (b₁ : K45) + (2 * theta45 - (s₁ : K45)) * aeval theta45 q +
              aeval theta45 a * (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45)) := by
            have hrem1_K : 2 * (b₁ : K45) * (b₀ : K45) =
                20 + (s₁ : K45) * (q₀ : K45) - (s₂ : K45) * (q₁ : K45) := by exact_mod_cast hrem1
            rw [haeval, hbeval, hqeval, hq2K, hq1K, hq0K]; rw [hq1K, hq0K] at hrem1_K
            linear_combination -hrem1_K
          have ht1 : U.vK (2 * aeval theta45 b * (b₁ : K45)) < 1 := by
            rw [map_mul, map_mul, U.vK2, one_mul]
            exact lt_of_le_of_lt (by simpa using mul_le_mul_right hvKb1 _) hb_lt
          have ht2 : U.vK ((2 * theta45 - (s₁ : K45)) * aeval theta45 q) < 1 := by
            rw [map_mul]; exact lt_of_le_of_lt (by
              simpa using mul_le_mul_left
                (val_sub_le_one U.vK (val_mul_le_one U.vK (U.vK_int 2) U.vK_theta) hvKs1) _) hqlt
          have ht3 : U.vK (aeval theta45 a *
              (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45))) < 1 := by
            rw [map_mul]
            have hq' : U.vK (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45)) ≤ 1 := by
              repeat' first
                | apply val_add_le_one | apply val_mul_le_one | apply val_pow_le_one
                | exact U.vK_int _ | exact U.vK_theta | exact hvKq2 | exact hvKq1
            exact lt_of_le_of_lt (by simpa using mul_le_mul_right hq' _) hlt1
          exact ne_of_lt (show U.vK (5 * (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4)) < 1 by
            rw [hderiv]; exact lt_of_le_of_lt (U.vK.map_add _ _)
              (max_lt (lt_of_le_of_lt (U.vK.map_add _ _) (max_lt ht1 ht2)) ht3))
            (by rw [map_mul, U.vK5, one_mul]; exact U.hf')
      exact ⟨U.vK (aeval theta45 b), by
        rw [← mul_one (U.vK (aeval theta45 a)), ← hvKq_eq1,
          ← Valuation.map_neg U.vK (aeval theta45 q), ← map_mul, haq_eq_b2, sq, map_mul]⟩
  · have hb0_le_b1 : U.vP b₀ ≤ U.vP b₁ := by
      by_contra hlt; push Not at hlt
      have hb0_gt1 : 1 < U.vP b₀ := by
        by_contra hle; push Not at hle; exact hb_int ⟨le_trans hlt.le hle, hle⟩
      have hP_le1 : U.vP (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) ≤ 1 := by
        repeat' first
          | apply val_add_le_one | apply val_mul_le_one | apply val_pow_le_one
          | exact U.vP_int _ | exact hs1 | exact hs2
      exact lt_irrefl (U.vP (b₀ ^ 2)) <| by
        conv_lhs => rw [show b₀ ^ 2 = b₁ ^ 2 * s₂ +
          (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) by
          dsimp only [q₀] at hrem0; linarith only [hrem0]]
        exact lt_of_le_of_lt (U.vP.map_add _ _) (max_lt
          (by rw [map_mul, map_pow, map_pow]
              exact lt_of_le_of_lt (by simpa using mul_le_mul_right hs2 (U.vP b₁ ^ 2))
                (pow_lt_pow_left₀ hlt zero_le (by norm_num)))
          (lt_of_le_of_lt hP_le1
            (by rw [map_pow]; simpa using pow_lt_pow_right₀ hb0_gt1 (by norm_num : 0 < 2))))
    have hb1_gt1 : 1 < U.vP b₁ := by
      by_contra hle; push Not at hle; exact hb_int ⟨hle, le_trans hb0_le_b1 hle⟩
    have hvKb1_gt1 := U.vK_gt1 hb1_gt1
    have hvKq_eq : U.vK (aeval theta45 q) = U.vK (b₁ : K45) ^ 2 := by
      let Rq : K45 := 5 * theta45 ^ 3 + 5 * (s₁ : K45) * theta45 ^ 2 +
        (5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25) * theta45 +
        (5 * (s₁ : K45) ^ 3 - 10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45))
      have hrest_le : U.vK Rq ≤ 1 := by
        dsimp only [Rq]
        repeat' first
          | apply val_add_le_one | apply val_sub_le_one | apply val_mul_le_one
          | apply val_pow_le_one | exact U.vK_int _ | exact U.vK_theta | exact hvKs1 | exact hvKs2
      rw [show aeval theta45 q = -((b₁ : K45) ^ 2) + Rq by
            dsimp only [Rq]; rw [hqeval, hq2K, hq1K, hq0K]; ring,
        Valuation.map_add_eq_of_lt_left U.vK, Valuation.map_neg, map_pow]
      rw [Valuation.map_neg, map_pow]; exact lt_of_le_of_lt hrest_le
        (by simpa using pow_lt_pow_right₀ hvKb1_gt1 (by norm_num : 0 < 2))
    exact isSquare_cancel_sq (ne_of_gt (lt_trans zero_lt_one hvKb1_gt1))
      ⟨U.vK (aeval theta45 b), by
        rw [mul_comm, ← hvKq_eq, ← Valuation.map_neg U.vK (aeval theta45 q), ← map_mul,
          haq_eq_b2, map_pow, sq]⟩
private theorem even_val_deg2_s2_dom (U : UnramCtx) {a b : ℚ[X]} (hred : IsReducedMumford45 a b)
    (hdeg : a.natDegree = 2) (hs2_gt1 : 1 < U.vP (a.coeff 0))
    (hs2_dom : U.vP (-a.coeff 1) < U.vP (a.coeff 0)) : IsSquare (U.vK (aeval theta45 a)) := by
  rcases reduced_mumford_deg2 hred hdeg with ⟨ha_eq, _, _, _, _⟩
  set s₁ := -a.coeff 1; set s₂ := a.coeff 0
  set V := U.vP s₂; have hV_pos : 0 < V := lt_trans zero_lt_one hs2_gt1
  let t (c : ℤ) (i j : ℕ) : ℚ := (c : ℚ) * s₁ ^ i * s₂ ^ j
  have hterm : ∀ (c : ℤ) (i j : ℕ), i + j ≤ 5 → (i ≠ 0 ∨ j < 5) → U.vP (t c i j) < V ^ 5 :=
    fun c i j hij hne => by
      dsimp only [t]; rw [map_mul, map_mul, map_pow, map_pow]
      calc U.vP (c : ℚ) * U.vP s₁ ^ i * V ^ j
          ≤ 1 * U.vP s₁ ^ i * V ^ j := mul_le_mul_left (mul_le_mul_left (U.vP_int c) _) _
        _ = U.vP s₁ ^ i * V ^ j := by rw [one_mul]
        _ < V ^ 5 := by
          by_cases hi0 : i = 0
          · subst hi0; rw [pow_zero, one_mul]
            exact pow_lt_pow_right₀ hs2_gt1 (hne.resolve_left (by simp))
          · calc U.vP s₁ ^ i * V ^ j < V ^ i * V ^ j := mul_lt_mul_of_pos_right
                  (pow_lt_pow_left₀ hs2_dom zero_le hi0) (pow_pos hV_pos j)
              _ = V ^ (i + j) := (pow_add V i j).symm
              _ ≤ V ^ 5 := pow_le_pow_right₀ hs2_gt1.le hij
  have hadd_lt : ∀ x y : ℚ, U.vP x < V ^ 5 → U.vP y < V ^ 5 → U.vP (x + y) < V ^ 5 :=
    fun x y hx hy => lt_of_le_of_lt (U.vP.map_add x y) (max_lt hx hy)
  let R := t 10 0 4 + t 33 0 3 + t 40 0 2 + t 16 0 1 + t 25 0 0 + t (-5) 2 3 + t 5 5 0 + t 4 4 1 +
    t (-25) 3 1 + t (-25) 3 0 + t (-16) 2 2 + t (-20) 2 1 + t 25 1 2 + t 75 1 1 + t 20 1 0
  have haeval : aeval theta45 a = theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45) := by
    rw [ha_eq]; simp
  have hR_lt : U.vP R < V ^ 5 := by
    dsimp only [R]; repeat' first | apply hadd_lt | exact hterm _ _ _ (by norm_num) (by decide)
  have hvP_norm : U.vP (Algebra.norm ℚ (aeval theta45 a)) = V ^ 5 := by
    rw [haeval,
      show Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) = s₂ ^ 5 + R by
        dsimp only [R, t]; rw [j45_norm_deg2 s₁ s₂]; dsimp only [normDeg2Poly]; push_cast; ring,
      Valuation.map_add_eq_of_lt_left U.vP (by rw [map_pow]; exact hR_lt), map_pow]
  rcases j45_mumford_norm_is_square a b hred with ⟨r, _, hr_sq⟩
  rw [hdeg, show (-5 : K45) ^ 2 = algebraMap ℚ K45 (25 : ℚ) by norm_num, map_mul,
    Algebra.norm_algebraMap] at hr_sq
  have hV5_sq : V ^ 5 = (U.vP r) ^ 2 := by
    have h := congrArg U.vP hr_sq; rwa [map_mul, map_pow, show U.vP (25 : ℚ) = 1 by
      rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow, U.vP5, one_pow],
      one_pow, one_mul, hvP_norm, map_pow] at h
  have hlt_s2 : U.vK (theta45 ^ 2 - (s₁ : K45) * theta45) < U.vK (s₂ : K45) := by
    refine lt_of_le_of_lt (U.vK.map_sub _ _)
      (max_lt (lt_of_le_of_lt (val_pow_le_one U.vK 2 U.vK_theta) (U.vK_gt1 hs2_gt1)) ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (by simpa using mul_le_mul_right U.vK_theta (U.vK (s₁ : K45))) ?_
    rw [UnramCtx.vK, U.hpow s₁, U.hpow s₂]; exact pow_lt_pow_left₀ hs2_dom zero_le U.he0
  rw [haeval, Valuation.map_add_eq_of_lt_right U.vK hlt_s2]
  exact U.sq_of_vP (isSquare_of_pow_five_eq_sq (ne_of_gt hV_pos) hV5_sq)
private theorem even_val_deg2_s1_dom (U : UnramCtx) {a b : ℚ[X]} (hred : IsReducedMumford45 a b)
    (hdeg : a.natDegree = 2) (hV_gt1 : 1 < U.vP (-a.coeff 1))
    (hs2_le : U.vP (a.coeff 0) ≤ U.vP (-a.coeff 1)) : IsSquare (U.vK (aeval theta45 a)) := by
  rcases reduced_mumford_deg2 hred hdeg with ⟨ha_eq, _, hdiv_exact, hrem1, hrem0⟩
  set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
  set V := U.vP s₁; set q₂ := 5 * s₁; set q₁ := 5 * s₁ ^ 2 - 5 * s₂ - 25
  set q₀ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
  set q : ℚ[X] := 5 * X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀
  have hV_pos : 0 < V := lt_trans zero_lt_one hV_gt1; have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hdom_res := s1_dominant_b1_sq U.vP U.vP_int U.vP2 (by rw [U.vP5]; exact one_ne_zero)
    hV_gt1 hs2_le (by rw [U.vP5, one_mul]; exact hV_gt1.le) hrem1 hrem0
  simp only [U.vP5, one_mul] at hdom_res; rcases hdom_res with ⟨hvq1, _, hvb1_sq⟩
  change U.vP q₁ = V ^ 2 at hvq1; change U.vP b₁ ^ 2 = V ^ 3 at hvb1_sq
  have hvq2 : U.vP q₂ = V := by dsimp only [q₂]; rw [map_mul, U.vP5, one_mul]
  rcases val_gt1_exp hV_gt1 with ⟨m, hm1, hm_exp⟩
  have ⟨d, hd⟩ := (isSquare_exp_iff (3 * (m : ℤ))).mp ⟨U.vP b₁, by
    rw [← sq, hvb1_sq, hm_exp, ← WithZero.exp_nsmul]; congr 1⟩
  set t : ℕ := m / 2; have ht_pos : 1 ≤ t := by omega
  have hV_2t : V = WithZero.exp ((2 * t : ℕ) : ℤ) := by rw [hm_exp]; congr 1; omega
  have hvq0_le : U.vP q₀ ≤ V ^ 2 := by
    by_contra hgt; push Not at hgt
    have hvq0_pos : 0 < U.vP q₀ := lt_trans (pow_pos hV_pos 2) hgt
    have hV3_lt : V ^ 3 < V * U.vP q₀ := by
      rw [pow_succ' V 2]; exact mul_lt_mul_of_pos_left hgt hV_pos
    have hdom : U.vP (20 - s₂ * q₁) < U.vP (s₁ * q₀) := by
      rw [map_mul]; refine lt_of_le_of_lt (U.vP.map_sub _ _) (max_lt
        (lt_of_le_of_lt (U.vP_int 20)
          (lt_trans (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 0 < 3)) hV3_lt)) ?_)
      rw [map_mul, hvq1]
      exact lt_of_le_of_lt (by rw [pow_succ' V 2]; exact mul_le_mul_left hs2_le (V ^ 2)) hV3_lt
    have hb1b0 : U.vP b₁ * U.vP b₀ = V * U.vP q₀ := by
      have h := congrArg U.vP (show 2 * b₁ * b₀ = s₁ * q₀ + (20 - s₂ * q₁) by linarith only [hrem1])
      rwa [map_mul, map_mul, U.vP2, one_mul, Valuation.map_add_eq_of_lt_left U.vP hdom,
        map_mul] at h
    have hb0_le : U.vP b₀ ^ 2 ≤ V * U.vP q₀ := by
      rw [← map_pow, hrem0]; exact le_trans (U.vP.map_sub _ _) (max_le
        (le_trans (U.vP_int 25) (le_of_lt
          (lt_trans (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 0 < 3)) hV3_lt)))
        (by rw [map_mul]; exact mul_le_mul_left hs2_le _))
    have hle_mul : (V ^ 2 * U.vP q₀) * U.vP q₀ ≤ (V ^ 2 * U.vP q₀) * V ^ 2 :=
      calc (V ^ 2 * U.vP q₀) * U.vP q₀ = (V * U.vP q₀) ^ 2 := by rw [mul_pow, mul_assoc, ← sq]
        _ = U.vP b₁ ^ 2 * U.vP b₀ ^ 2 := by rw [← hb1b0, mul_pow]
        _ ≤ V ^ 3 * (V * U.vP q₀) := by rw [hvb1_sq]; exact mul_le_mul_right hb0_le _
        _ = (V ^ 2 * U.vP q₀) * V ^ 2 := by
            rw [← mul_assoc, ← pow_succ V 3, show (3 + 1 : ℕ) = 2 + 2 by rfl, pow_add,
              mul_right_comm]
    exact not_lt_of_ge (le_of_mul_le_mul_left hle_mul (mul_pos (pow_pos hV_pos 2) hvq0_pos)) hgt
  let P : ℚ := (U.p : ℚ) ^ (2 * t)
  have hP_ne : P ≠ 0 := pow_ne_zero (2 * t) (Nat.cast_ne_zero.mpr U.hp.ne_zero)
  have hvP_P : U.vP P = WithZero.exp (-((2 * t : ℕ) : ℤ)) := by
    dsimp only [P]; rw [map_pow, val_prime_self U.hp U.hwp, ← WithZero.exp_nsmul]; congr 1; simp
  let c₁ := P * s₁; let c₂ := P * s₂; have hvc1 : U.vP c₁ = 1 := by
    dsimp only [c₁]; rw [map_mul, hvP_P]; change WithZero.exp _ * V = 1
    rw [hV_2t, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have hc1_ne : c₁ ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, map_zero] at hvc1)
  have hvc2 : U.vP c₂ ≤ 1 := by
    dsimp only [c₂]; rw [map_mul, hvP_P]; exact le_trans (mul_le_mul_right hs2_le _)
      (by rw [hV_2t, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero])
  let A : ℚ → ℚ := fun x => P * x ^ 2 - c₁ * x + c₂; let A' : ℚ → ℚ := fun x => 2 * P * x - c₁
  have hA'_one : ∀ x : ℚ, U.vP x ≤ 1 → U.vP (A' x) = 1 := fun x hx => by
    have hlt : U.vP (2 * P * x) < U.vP c₁ := by
      rw [hvc1, map_mul, map_mul, U.vP2, one_mul, hvP_P]
      exact lt_of_le_of_lt (mul_le_mul_right hx _)
        (by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    dsimp only [A']; rw [Valuation.map_sub_eq_of_lt_right U.vP hlt, hvc1]
  have hNewton : ∀ n : ℕ, ∃ r : ℚ,
      U.vP r ≤ 1 ∧ U.vP (A' r) = 1 ∧ U.vP (A r) ≤ WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ)) := by
    intro n; induction n with
    | zero =>
      have hr0 : U.vP (c₂ / c₁) ≤ 1 := by rw [map_div₀, hvc1, div_one]; exact hvc2
      refine ⟨c₂ / c₁, hr0, hA'_one _ hr0, ?_⟩
      rw [show A (c₂ / c₁) = P * (c₂ / c₁) ^ 2 by dsimp only [A]; field_simp [hc1_ne]; ring,
        map_mul, hvP_P, map_pow]
      exact le_trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hr0 2) _)
        (by rw [one_pow, mul_one, WithZero.exp_le_exp]; norm_num; omega)
    | succ n ih =>
      rcases ih with ⟨rn, hrn, hA'n, hAn⟩; let wn := A rn / A' rn
      have hA'n_ne : A' rn ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, map_zero] at hA'n)
      have hvn : U.vP wn ≤ WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ)) := by
        dsimp only [wn]; rw [map_div₀, hA'n, div_one]; exact hAn
      have hr_succ : U.vP (rn - wn) ≤ 1 := le_trans (U.vP.map_sub _ _) (max_le hrn (le_trans hvn
        (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonpos.mpr (by positivity))))
      refine ⟨rn - wn, hr_succ, hA'_one _ hr_succ, ?_⟩; rw [show A (rn - wn) = P * wn ^ 2 by
        have hwm : A' rn * wn = A rn := mul_div_cancel₀ _ hA'n_ne
        dsimp only [A, A'] at hwm ⊢; linear_combination -hwm, map_mul, hvP_P, map_pow]
      refine le_trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hvn 2) _) ?_
      rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp,
        show (2 ^ (n + 1 + 1) : ℕ) = 2 * 2 ^ (n + 1) by ring]; simp
  have hvKa_ne : U.vK (aeval theta45 a) ≠ 0 := fun h0 =>
    aeval_theta45_ne_zero_of_monic_deg_le_two hred.1 hred.2.1 ((Valuation.zero_iff U.vK).mp h0)
  set d : ℤ := -((U.vK (aeval theta45 a)).log)
  have hvKa_exp : U.vK (aeval theta45 a) = WithZero.exp (-d) := by
    simp only [d, neg_neg]; exact (WithZero.exp_log hvKa_ne).symm
  let n := d.toNat + 8 * t; rcases hNewton n with ⟨r, hr_le1, _, hAr_le⟩
  have hgap : d < (U.e : ℤ) * ((2 : ℤ) ^ (n + 1) - 8 * (t : ℤ)) := by
    have h2pow : (d.toNat : ℤ) + 8 * (t : ℤ) + 1 < (2 : ℤ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self : n + 1 < 2 ^ (n + 1))
    have hd_le := Int.self_le_toNat d; have heZ : (1 : ℤ) ≤ U.e := by exact_mod_cast U.he
    nlinarith
  have hvP_ar : U.vP (a.eval r) ≤ WithZero.exp (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ)) := by
    rw [show a.eval r = P⁻¹ * A r by rw [ha_eq]; simp [A, c₁, c₂]; field_simp [hP_ne],
      map_mul, map_inv₀, hvP_P, exp_inv, neg_neg]
    exact le_trans (mul_le_mul_right hAr_le _) (by rw [← WithZero.exp_add]; rfl)
  have hvK_ar_le : U.vK ((a.eval r : ℚ) : K45) ≤
      WithZero.exp ((U.e : ℤ) * (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ))) := by
    rw [UnramCtx.vK, U.hpow (a.eval r)]
    exact le_trans (pow_le_pow_left₀ zero_le hvP_ar U.e) (by rw [← WithZero.exp_nsmul]; rfl)
  have hvK_ar_lt : U.vK ((a.eval r : ℚ) : K45) < U.vK (aeval theta45 a) := by
    rw [hvKa_exp]; refine lt_of_le_of_lt hvK_ar_le (WithZero.exp_lt_exp.mpr ?_)
    have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht_pos
    have heZ : (1 : ℤ) ≤ U.e := by exact_mod_cast U.he
    push_cast; nlinarith
  have hvK_r := U.vK_le1 hr_le1
  have hvK_s1 : U.vK (s₁ : K45) = WithZero.exp ((2 * t * U.e : ℕ) : ℤ) := by
    rw [UnramCtx.vK, U.hpow s₁]; change V ^ U.e = _
    rw [hV_2t, ← WithZero.exp_nsmul]; congr 1; simp; ring
  have hvK_fac2 : U.vK (theta45 + (r : K45) - (s₁ : K45)) =
      WithZero.exp ((2 * t * U.e : ℕ) : ℤ) := by
    rw [Valuation.map_sub_eq_of_lt_right U.vK (by
      rw [hvK_s1]; refine lt_of_le_of_lt (val_add_le_one U.vK U.vK_theta hvK_r) ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) ht_pos) U.he), hvK_s1]
  have hvKa_factor : U.vK (aeval theta45 a) =
      WithZero.exp ((2 * t * U.e : ℕ) : ℤ) * U.vK (theta45 - (r : K45)) := by
    rw [← Valuation.map_sub_eq_of_lt_left U.vK hvK_ar_lt,
      show aeval theta45 a - ((a.eval r : ℚ) : K45) =
        (theta45 - (r : K45)) * (theta45 + (r : K45) - (s₁ : K45)) by rw [ha_eq]; simp; ring,
      map_mul, hvK_fac2, mul_comm]
  rcases eq_or_lt_of_le (val_sub_le_one U.vK U.vK_theta hvK_r) with h1 | hlt1
  · rw [hvKa_factor, h1, mul_one]
    exact ⟨WithZero.exp ((t * U.e : ℕ) : ℤ), by rw [← WithZero.exp_add]; congr 1; push_cast; ring⟩
  · have h5fr := U.taylor hvK_r hlt1
    have hdiff_exp : U.vK (theta45 - (r : K45)) = WithZero.exp (-d - ((2 * t * U.e : ℕ) : ℤ)) :=
      mul_left_cancel₀ WithZero.exp_ne_zero <| by
        rw [← hvKa_factor, hvKa_exp, ← WithZero.exp_add]; congr 1; ring
    have hvP_qr : U.vP (q.eval r) ≤ V ^ 2 := by
      rw [show q.eval r = 5 * r ^ 3 + q₂ * r ^ 2 + q₁ * r + q₀ by simp [q]]
      have hle2 : ∀ x y : ℚ, U.vP x ≤ V ^ 2 → U.vP y ≤ V ^ 2 → U.vP (x + y) ≤ V ^ 2 :=
        fun x y hx hy => le_trans (U.vP.map_add x y) (max_le hx hy)
      refine hle2 _ _ (hle2 _ _ (hle2 _ _ ?_ ?_) ?_) hvq0_le
      · rw [map_mul, U.vP5, one_mul, map_pow]
        exact le_trans (by simpa using pow_le_pow_left₀ zero_le hr_le1 3)
          (by simpa using pow_le_pow_right₀ hV_gt1.le (by norm_num : 0 ≤ 2))
      · rw [map_mul, hvq2, map_pow]
        exact le_trans (by simpa using mul_le_mul_right (pow_le_pow_left₀ zero_le hr_le1 2) V)
          (by simpa using pow_le_pow_right₀ hV_gt1.le (by norm_num : 1 ≤ 2))
      · rw [map_mul, hvq1]; simpa using mul_le_mul_right hr_le1 (V ^ 2)
    have hvK_qr : U.vK ((q.eval r : ℚ) : K45) ≤ WithZero.exp ((4 * t * U.e : ℕ) : ℤ) := by
      rw [UnramCtx.vK, U.hpow (q.eval r)]; exact le_trans (pow_le_pow_left₀ zero_le hvP_qr U.e)
        (le_of_eq (by rw [hV_2t, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]; congr 1; simp; ring))
    have hvK_arqr_lt : U.vK (((a.eval r : ℚ) : K45) * ((q.eval r : ℚ) : K45)) <
        U.vK (5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5)) := by
      rw [map_mul, h5fr, hdiff_exp]; refine lt_of_le_of_lt (mul_le_mul' hvK_ar_le hvK_qr) ?_
      rw [← WithZero.exp_add, WithZero.exp_lt_exp]; push_cast; linarith only [hgap]
    have hbr_sq : ((b.eval r : ℚ) : K45) ^ 2 =
        5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5) -
        ((a.eval r : ℚ) : K45) * ((q.eval r : ℚ) : K45) := by
      have hev := congrArg (Polynomial.eval r) hdiv_exact
      simp only [curvePoly45, polyF45, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
      exact_mod_cast (show b.eval r ^ 2 =
        5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) - a.eval r * q.eval r by linarith only [hev])
    have hvK_br : U.vK ((b.eval r : ℚ) : K45) ^ 2 = U.vK (theta45 - (r : K45)) := by
      rw [← map_pow, hbr_sq, Valuation.map_sub_eq_of_lt_left U.vK hvK_arqr_lt, h5fr]
    rw [hvKa_factor, ← hvK_br]
    refine ⟨WithZero.exp ((t * U.e : ℕ) : ℤ) * U.vK ((b.eval r : ℚ) : K45), ?_⟩
    rw [show WithZero.exp ((2 * t * U.e : ℕ) : ℤ) = WithZero.exp ((t * U.e : ℕ) : ℤ) ^ 2 by
      rw [← WithZero.exp_nsmul]; congr 1; simp; ring, ← mul_pow, sq]
private theorem even_val_unram_core (U : UnramCtx) {a b : ℚ[X]} (hred : IsReducedMumford45 a b) :
    IsSquare (U.vK (aeval theta45 a)) := by
  have hdeg_le := hred.2.1; interval_cases hdeg : a.natDegree
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg, map_one, map_one]; exact ⟨1, by simp⟩
  · rcases reduced_mumford_deg1 hred hdeg with ⟨ha_eq, _, hy0_sq⟩
    set u := -a.coeff 0; set y₀ := b.coeff 0
    rw [ha_eq]; simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast]
    by_cases hu : 1 < U.vP u
    · have hrest : U.vP (-5 * u ^ 3 + 4 * u + 5) < U.vP (u ^ 5) := by
        rw [map_pow]; refine lt_of_le_of_lt (U.vP.map_add _ _) (max_lt
          (lt_of_le_of_lt (U.vP.map_add _ _) (max_lt ?_ ?_)) ?_)
        · rw [map_mul, Valuation.map_neg, U.vP5, one_mul, map_pow]
          exact pow_lt_pow_right₀ hu (by norm_num)
        · rw [map_mul]
          exact lt_of_le_of_lt (by simpa using mul_le_mul_left (U.vP_int 4) (U.vP u))
            (by simpa using pow_lt_pow_right₀ hu (by norm_num : 1 < 5))
        · rw [U.vP5]; simpa using pow_lt_pow_right₀ hu (by norm_num : 0 < 5)
      have hy5 : (U.vP u) ^ 5 = (U.vP y₀) ^ 2 := by
        have := congrArg U.vP hy0_sq; rw [map_pow, map_mul, U.vP5, one_mul,
          show u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = u ^ 5 + (-5 * u ^ 3 + 4 * u + 5) by ring,
          Valuation.map_add_eq_of_lt_left U.vP hrest, map_pow] at this
        exact this.symm
      rw [Valuation.map_sub_eq_of_lt_right U.vK (lt_of_le_of_lt U.vK_theta (U.vK_gt1 hu))]
      exact U.sq_of_vP (isSquare_of_pow_five_eq_sq (ne_of_gt (lt_trans zero_lt_one hu)) hy5)
    · have hvKu := U.vK_le1 (le_of_not_gt hu)
      rcases eq_or_lt_of_le (val_sub_le_one U.vK U.vK_theta hvKu) with h1 | hlt1
      · rw [h1]; exact ⟨1, by simp⟩
      · have hy0_K : (y₀ : K45) ^ 2 =
            5 * ((u : K45) ^ 5 - 5 * (u : K45) ^ 3 + 4 * (u : K45) + 5) := by exact_mod_cast hy0_sq
        exact ⟨U.vK (y₀ : K45), by rw [← U.taylor hvKu hlt1, ← hy0_K, sq, map_mul]⟩
  · by_cases hs : U.vP (-a.coeff 1) ≤ 1 ∧ U.vP (a.coeff 0) ≤ 1
    · exact even_val_deg2_int U hred hdeg hs.1 hs.2
    · by_cases hs2_dom : U.vP (-a.coeff 1) < U.vP (a.coeff 0)
      · exact even_val_deg2_s2_dom U hred hdeg
          (by by_contra hle; push Not at hle; exact hs ⟨le_trans hs2_dom.le hle, hle⟩) hs2_dom
      · have hs2_le : U.vP (a.coeff 0) ≤ U.vP (-a.coeff 1) := le_of_not_gt hs2_dom
        exact even_val_deg2_s1_dom U hred hdeg
          (by by_contra hle; push Not at hle; exact hs ⟨hle, le_trans hs2_le hle⟩) hs2_le
theorem j45_even_val_outside_five (h_ok : integralClosure ℤ K45 = ZTheta45) (a b : ℚ[X])
    (hred : IsReducedMumford45 a b) (v : SpecOK) (hv5 : (5 : OK45) ∉ v.asIdeal) :
    IsSquare (v.valuation K45 ((-5 : K45) ^ a.natDegree * aeval theta45 a)) := by
  classical
  have h_s3 := polyF45_primes_info h_ok; let α : K45 := (-5 : K45) ^ a.natDegree * aeval theta45 a
  change IsSquare (v.valuation K45 α)
  rcases j45_mumford_norm_is_square a b hred with ⟨r, hr_ne, hnorm_α⟩
  change Algebra.norm ℚ α = r ^ 2 at hnorm_α
  have hα_ne : α ≠ 0 := fun h0 => pow_ne_zero 2 hr_ne (by rw [← hnorm_α, h0, Algebra.norm_zero])
  have hval_α_ne : ∀ w : SpecOK, w.valuation K45 α ≠ 0 := fun w h0 =>
    hα_ne ((Valuation.zero_iff (w.valuation K45)).mp h0)
  have h_unram : ∀ (U : UnramCtx), (5 : OK45) ∉ U.w.asIdeal → IsSquare (U.w.valuation K45 α) :=
    fun U hw5 => by
      have hw_neg5 : U.w.valuation K45 (-5 : K45) = 1 := by
        rw [Valuation.map_neg, show (5 : K45) = algebraMap OK45 K45 5 from (map_ofNat _ 5).symm,
          U.w.valuation_of_algebraMap]
        exact U.w.intValuation_eq_one_iff.mpr hw5
      dsimp only [α]; rw [map_mul, map_pow, hw_neg5, one_pow, one_mul]
      exact even_val_unram_core U hred
  have hprime_not_mem : ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ q → ∀ w : SpecOK,
      Ideal.under ℤ w.asIdeal = Ideal.span {(p : ℤ)} → (q : OK45) ∉ w.asIdeal :=
    fun p q hp hq hpq w hunder hqw => by
      have hmem : (q : ℤ) ∈ Ideal.under ℤ w.asIdeal := by simpa using hqw
      rw [hunder, Ideal.mem_span_singleton] at hmem
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hmem))
  rcases heightOne_under_prime v with ⟨p, vp, e, hp, hvp, hunder, he, hpow, _⟩
  have hp_mem : (p : OK45) ∈ v.asIdeal := by
    have : (p : ℤ) ∈ Ideal.under ℤ v.asIdeal := by rw [hunder]; exact Ideal.subset_span rfl
    simpa using this
  have hp5 : p ≠ 5 := by rintro rfl; exact hv5 (by simpa using hp_mem)
  have hvp_norm_sq : vp.valuation ℚ (Algebra.norm ℚ α) = (vp.valuation ℚ r) ^ 2 := by
    rw [hnorm_α, map_pow]
  by_cases hp2 : p = 2
  · subst hp2; rcases h_s3.2.1 with ⟨v₂, hv₂_iff, hv₂_norm⟩
    have hv_eq : v = v₂ := (hv₂_iff v).mp hp_mem; subst hv_eq
    have hprod := val_norm_eq_prod_above 2 hp vp hvp {v} (fun w => by simp [hv₂_iff w]) α hα_ne
    have : Fact (Nat.Prime 2) := ⟨hp⟩
    rw [hvp_norm_sq, Finset.prod_singleton, hv₂_norm, show (32 : ℕ) = 2 ^ 5 by norm_num,
      padicValNat.prime_pow] at hprod
    exact isSquare_of_pow_five_eq_sq (hval_α_ne v) hprod.symm
  · by_cases hp29 : p = 29
    · subst hp29; rcases h_s3.2.2.1 with ⟨v₂₉₁, v₂₉₂, hne29, hiff29, hnorm1, hnorm2, hf'2⟩
      rcases (hiff29 v).mp hp_mem with rfl | rfl
      · have hprod := val_norm_eq_prod_above 29 hp vp hvp {v, v₂₉₂}
          (fun w => by simp [hiff29 w]) α hα_ne
        have : Fact (Nat.Prime 29) := ⟨hp⟩
        rw [hvp_norm_sq, Finset.prod_pair hne29, hnorm1, hnorm2, padicValNat.self hp.one_lt,
          padicValNat.prime_pow 2, pow_one, mul_comm] at hprod
        exact isSquare_cancel_sq (hval_α_ne v₂₉₂) ⟨vp.valuation ℚ r, by rw [← hprod, sq]⟩
      · exact h_unram ⟨29, hp, hp2, hp5, v, vp, hvp, e, he, hpow, hf'2⟩ hv5
    · by_cases hp1009 : p = 1009
      · subst hp1009
        rcases h_s3.2.2.2 with ⟨v₁, v₂, v₃, h12, h13, h23, hiff1009, hnorm1, hnorm2, hnorm3,
          hf'1, hf'3⟩
        rcases (hiff1009 v).mp hp_mem with rfl | rfl | rfl
        · exact h_unram ⟨1009, hp, hp2, hp5, v, vp, hvp, e, he, hpow, hf'1⟩ hv5
        · rcases heightOne_under_prime v₁ with ⟨q₁, wp1, e1, hq1, hwp1, hunder1, he1, hpow1, _⟩
          have hq1_eq : 1009 = q₁ := by
            have hmem : (1009 : ℤ) ∈ Ideal.under ℤ v₁.asIdeal := by
              simpa using (hiff1009 v₁).mpr (Or.inl rfl)
            rw [hunder1, Ideal.mem_span_singleton] at hmem
            exact ((Nat.prime_dvd_prime_iff_eq hq1 hp).mp (Int.natCast_dvd_natCast.mp hmem)).symm
          subst hq1_eq; rcases h_unram ⟨1009, hp, hp2, hp5, v₁, wp1, hwp1, e1, he1, hpow1, hf'1⟩
            (hprime_not_mem 1009 5 hp Nat.prime_five hp5 v₁ hunder1) with ⟨u₁, hu₁⟩
          have hu1_ne : u₁ ≠ 0 := fun h0 => hval_α_ne v₁ (by rw [hu₁, h0, mul_zero])
          have hprod := val_norm_eq_prod_above 1009 hp vp hvp {v₁, v, v₃}
            (fun w => by simp [hiff1009 w]) α hα_ne
          have : Fact (Nat.Prime 1009) := ⟨hp⟩
          rw [hvp_norm_sq, Finset.prod_insert (by simp [h12, h13]), Finset.prod_pair h23,
            hnorm1, hnorm2, hnorm3, padicValNat.self hp.one_lt, padicValNat.prime_pow 2,
            pow_one, pow_one, hu₁, ← sq] at hprod
          have hfac : (u₁ * v₃.valuation K45 α) ^ 2 * v.valuation K45 α =
              (vp.valuation ℚ r) ^ 2 := by rw [mul_pow, hprod]; ac_rfl
          exact isSquare_cancel_sq (mul_ne_zero hu1_ne (hval_α_ne v₃))
            ⟨vp.valuation ℚ r, by rw [hfac, sq]⟩
        · exact h_unram ⟨1009, hp, hp2, hp5, v, vp, hvp, e, he, hpow, hf'3⟩ hv5
      · exact h_unram ⟨p, hp, hp2, hp5, v, vp, hvp, e, he, hpow,
          h_s3.1 v (hprime_not_mem p 29 hp (by norm_num) hp29 v hunder)
            (hprime_not_mem p 1009 hp (by norm_num) hp1009 v hunder)⟩ hv5
end
end SingmastersConjecture
