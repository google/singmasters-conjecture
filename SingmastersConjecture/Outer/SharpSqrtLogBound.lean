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

public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum
public import SingmastersConjecture.Outer.SqrtLogBound.HermitePade
public import SingmastersConjecture.Outer.SqrtLogBound.LocalWronskian
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB
public import SingmastersConjecture.Outer.SqrtLogBound

/-!
# Sharp Unconditional `N(t) ≤ 650 √(log t)` Bound (Milestone 1)

Instantiates the unified `GenRegime` Steps C–D engine (`SqrtLogBound`) and geometric-shell
summation engine (`DyadicSum`) with the sharp `d_n = 2` parameters (`C_* = 92`, shell ratio
`33 / 32`).
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- Sharp unconditional single-subinterval bound (`C_* = 92`). -/
theorem sharpSubintervalBoundProp_holds :
    ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
      L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
      ∀ {M m0 : ℝ},
        92 * Real.sqrt (Real.log (t : ℝ)) ≤ M →
        M ≤ m0 → m0 ≤ 2 * M →
        m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ m0 + (1201 / 1000000 : ℝ) * M ^ ((1 : ℝ) / 3) *
            (Real.log (t : ℝ)) ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
          3 * (Nat.floor ((137 / 1000 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) + 2 := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {M m0} hM hMm0 hm0M hm0 => ?_⟩
  have hreg : InSharpSubintervalRegime t M m0 := ⟨ht, hL3, hM, hMm0, hm0M, hm0⟩
  set L : ℝ := Real.log (t : ℝ); set Δ : ℝ := sharpSubWidth L M; set m : ℕ := sharpMDeg L m0
  change ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ 3 * (m : ℝ) + 2
  by_contra hgt; push Not at hgt
  have hcard : 3 * m + 3 ≤ {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
    have : 3 * m + 2 < {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
      exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs, hsol, hI⟩ := extract_subinterval_solutions (by omega) hcard
  obtain ⟨hgen, hMpos, hM2, -, hΔM, -⟩ := sharpGenRegime_of_inRegime hreg
  have hLm0 : 92 ^ 2 * L ≤ m0 ^ 2 := hM2.trans (pow_le_pow_left₀ hMpos.le hMm0 2)
  have hm_m0 : (m : ℝ) / m0 ≤ 162 / 10 ^ 7 := by
    have hm0p := hgen.hm0pos
    rw [div_le_iff₀ hm0p]
    have h1 := mul_le_mul_of_nonneg_right hgen.hm_le hm0p.le
    rw [mul_assoc, div_mul_cancel₀ L hm0p.ne'] at h1
    unfold sharpEps at h1
    exact le_of_mul_le_mul_right (a := m0) (by nlinarith) hm0p
  have hpert : (2 * (m : ℝ) + 1) * (520 * (1803 / 100) / m0) ≤ 1 / 3 := by
    have hm0p := hgen.hm0pos
    have h1 : (2 * (m : ℝ) + 1) * (520 * (1803 / 100) / m0) =
        187512 / 10 * ((m : ℝ) / m0) + 93756 / 10 / m0 := by ring
    have h2 : 93756 / 10 / m0 ≤ 1 / 10 ^ 5 := by rw [div_le_iff₀ hm0p]; linarith [hgen.m0_ge]
    linarith
  have hρ : (47 / 20 : ℝ) * (3 * (m : ℝ) + 3) ≤ (97 / 100) * (2000 / 2001) * (L / m0) := by
    have hmle := hgen.hm_le; unfold sharpEps at hmle; linarith [hgen.Λ_ge]
  exact hgen.false_of_stepAB_dn2 (by linarith [hgen.m0_ge, hm0M]) hMm0
    (by linarith [hm0M, hΔM, hMpos]) xs hxs hI hρ hpert
    (sharpStepAB_local_relation hreg rfl xs ys hxs hsol hI)

/-- Geometric-shell tail coefficient at threshold `C` for ratio `33 / 32`. -/
noncomputable def sharpTailCoeff (C : ℝ) : ℝ :=
  3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) * C ^ (-(1 : ℝ) / 3) +
    3 * (137 / 1000 : ℝ) * 33 / C

lemma sharpTailCoeff_eq_geom (C : ℝ) :
    sharpTailCoeff C = geomTailCoeff (33 / 32) (137 / 1000) (1201 / 1000000) C := by
  have hq : (33 / 32 : ℝ) ^ (-(1 : ℝ) / 3) = (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
  unfold sharpTailCoeff geomTailCoeff; rw [hq]; ring

lemma sharp_q_rpow_lt : (32 / 33 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9898 / 10000 := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Helper bounding `sharpTailCoeff C` from a lower cube-root bound `r ≤ C ^ (1 / 3)`. -/
lemma sharpTailCoeff_le_of_rpow {C r B : ℝ} (hC : 0 < C) (hr0 : 0 < r)
    (hr : r ≤ C ^ ((1 : ℝ) / 3))
    (hnum : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
        (1 - 9898 / 10000 : ℝ) * r⁻¹ + 3 * (137 / 1000 : ℝ) * 33 / C ≤ B) :
    sharpTailCoeff C ≤ B := by
  have h1 : C ^ (-(1 : ℝ) / 3) ≤ r⁻¹ := by
    rw [neg_div, Real.rpow_neg hC.le]; exact inv_anti₀ hr0 hr
  have h2 : (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ (1 - 9898 / 10000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [sharp_q_rpow_lt])
  have hm1 : 3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) /
      (1 - (32 / 33 : ℝ) ^ ((1 : ℝ) / 3)) ≤
      3 * (137 / 1000 : ℝ) * (1 / 32 : ℝ) / (1201 / 1000000 : ℝ) / (1 - 9898 / 10000 : ℝ) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hmain := mul_le_mul hm1 h1 (by positivity) (by norm_num)
  unfold sharpTailCoeff; linarith

/-- `sharpTailCoeff 92 ≤ 232.5`. -/
theorem sharpTailCoeff_92_le : sharpTailCoeff 92 ≤ 2325 / 10 := by
  refine sharpTailCoeff_le_of_rpow (r := 4514 / 1000) (by norm_num) (by norm_num) ?_ (by norm_num)
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((92 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]; norm_num

/-- Sharp geometric-shell tail bound above `C √(log t)` for every `C ≥ 92`. -/
theorem sharp_tail_bound {C : ℝ} (hC : 92 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) /
            (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard : ℝ) ≤
        (sharpTailCoeff C + δ) * Real.sqrt (Real.log (t : ℝ)) := by
  rw [sharpTailCoeff_eq_geom]
  exact geom_tail_bound (kq := 23) (q := 33 / 32) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC hδ sharpSubintervalBoundProp_holds

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Sharp unconditional `√(log t)` bound (`650`)**. -/
theorem multiplicity_le_650_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 650 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := SqrtLogBound.sharp_tail_bound (le_refl (92 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact SqrtLogBound.multiplicity_le_of_tail_bound (C := 92) (K := 2326 / 10) (by norm_num)
    (by norm_num) ⟨T, fun t ht => (hT t ht).trans (mul_le_mul_of_nonneg_right
      (by linarith [SqrtLogBound.sharpTailCoeff_92_le]) (Real.sqrt_nonneg _))⟩

/-- **Milestone 1 unconditional bound (`765`)**. -/
theorem multiplicity_le_765_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 765 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_650_sqrt_log
  exact ⟨T, fun t ht => (hT t ht).trans (by nlinarith [Real.sqrt_nonneg (Real.log (t : ℝ))])⟩

end SingmastersConjecture.Outer
