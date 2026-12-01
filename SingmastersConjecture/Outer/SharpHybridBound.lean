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
public import SingmastersConjecture.Outer.SqrtLogBound.SharpStepAB1
public import SingmastersConjecture.Outer.SharpSqrtLogBound

/-!
# Hybrid Unconditional `N(t) ≤ 420 √(log t)` Bound (Milestone 2)

Instantiates the unified `GenRegime` linear (`d_n = 1`) Steps C–D engine from `SqrtLogBound` on
`[42 √L, 2688 √L]`, sums via a telescoping harmonic window, and splices with the `d_n = 2` tail
above `2688 √L` from `SharpSqrtLogBound` to obtain `N(t) ≤ 420 √(log t)`.
-/

@[expose] public section

open Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- **Linear (`d_n = 1`) unconditional subinterval bound (`C₁ = 42`)**. -/
theorem sharp1SubintervalBoundProp_holds :
    ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
      L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
      ∀ {m0 : ℝ},
        42 * Real.sqrt (Real.log (t : ℝ)) ≤ m0 →
        m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ m0 + (93 / 5000 : ℝ) * Real.sqrt (Real.log (t : ℝ))}.ncard : ℝ) ≤
          2 * (Nat.floor ((103 / 500 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) := by
  refine ⟨10 ^ 8, fun {t} ht hL3 {m0} hm0_lo hm0 => ?_⟩
  have hreg : InSharp1SubintervalRegime t m0 := ⟨ht, hL3, hm0_lo, hm0⟩
  set L : ℝ := Real.log (t : ℝ); set Δ : ℝ := sharp1SubWidth L; set m : ℕ := sharp1MDeg L m0
  change ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ 2 * (m : ℝ)
  by_contra hgt; push Not at hgt
  have hcard : 2 * m + 1 ≤ {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
    have : 2 * m < {p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard := by
      exact_mod_cast hgt
    omega
  obtain ⟨xs, ys, hxs, hsol, hI⟩ := extract_subinterval_solutions (by omega) hcard
  obtain ⟨hgen, -, -, -⟩ := sharp1GenRegime_of_inRegime hreg
  have hLm0 : 42 ^ 2 * L ≤ m0 ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hm0_lo 2
    rwa [mul_pow, Real.sq_sqrt hgen.L_pos.le] at h1
  have hm_m0 : (m : ℝ) / m0 ≤ 117 / 10 ^ 6 := by
    have hm0p := hgen.hm0pos
    rw [div_le_iff₀ hm0p]
    have h1 := mul_le_mul_of_nonneg_right hgen.hm_le hm0p.le
    rw [mul_assoc, div_mul_cancel₀ L hm0p.ne'] at h1
    unfold sharp1Eps at h1
    exact le_of_mul_le_mul_right (a := m0) (by nlinarith) hm0p
  have hpert : ((m : ℝ) + 1) * (230 * (861 / 100) / m0) ≤ 1 / 3 := by
    have hm0p := hgen.hm0pos
    have h1 : ((m : ℝ) + 1) * (230 * (861 / 100) / m0) =
        19803 / 10 * ((m : ℝ) / m0) + 19803 / 10 / m0 := by ring
    have h2 : 19803 / 10 / m0 ≤ 1 / 10 ^ 5 := by rw [div_le_iff₀ hm0p]; linarith [hgen.m0_ge]
    linarith
  have hρ : (47 / 20 : ℝ) * (2 * (m : ℝ) + 1) ≤ (97 / 100) * (2000 / 2001) * (L / m0) := by
    have hmle := hgen.hm_le; unfold sharp1Eps at hmle; linarith [hgen.Λ_ge]
  obtain ⟨d, hd_lo, hd_res⟩ := sharp1StepAB_local_relation hreg rfl xs ys hxs hsol hI
  exact hgen.false_of_stepAB_dn1 (by linarith [hgen.m0_ge]) le_rfl
    (by linarith [hgen.hΔ_le, hgen.hm0pos]) (by dsimp [m, L]; omega) xs hxs hI hρ hpert d hd_lo
    (fun r' => by
      have hr := hd_res r'
      have hcast : Fin.cast (by omega : m + 1 + m = 2 * m + 1) r' =
          Fin.castLE (by dsimp [m, L]; omega) r' := Fin.ext rfl
      rw [hcast] at hr; exact hr)

private lemma sharpTailCoeff_2688_le : sharpTailCoeff 2688 ≤ 755 / 10 := by
  refine sharpTailCoeff_le_of_rpow (r := 139 / 10) (by norm_num) (by norm_num) ?_ (by norm_num)
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((2688 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by norm_num)]; norm_num

private lemma sharp1_harmonic_sum_le {M : ℕ} (hM_hi : 42 + (M : ℝ) * (93 / 5000) ≤ 2688) :
    ∑ k ∈ Finset.range (M + 1),
        2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) ≤ 922 / 10 := by
  let a : ℕ → ℝ := fun k => 42 + (k : ℝ) * (93 / 5000)
  have ha_pos : ∀ k, 0 < a k := fun k => by dsimp [a]; positivity
  have hstep : ∀ k : ℕ, (93 / 5000 : ℝ) / a (k + 1) ≤ Real.log (a (k + 1)) - Real.log (a k) := by
    intro k
    have hk0 := ha_pos k; have hk1 := ha_pos (k + 1)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have e : a (k + 1) - a k = 93 / 5000 := by dsimp [a]; push_cast; ring
    have e2 : 1 - a k / a (k + 1) = (93 / 5000 : ℝ) / a (k + 1) := by rw [← e]; field_simp [hk1.ne']
    linarith
  have htail : ∑ k ∈ Finset.range M, (93 / 5000 : ℝ) / a (k + 1) ≤ 6 * Real.log 2 := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range M) => hstep k
    rw [Finset.sum_range_sub (fun k => Real.log (a k)) M] at h1
    have h6 : Real.log (2688 : ℝ) - Real.log (42 : ℝ) = 6 * Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num),
        show (2688 : ℝ) / 42 = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
      push_cast; ring
    have hle := Real.log_le_log (ha_pos M) hM_hi
    have ha0 : a 0 = 42 := by dsimp [a]; simp
    rw [ha0] at h1; linarith
  have hsplit : ∑ k ∈ Finset.range (M + 1), 2 * (103 / 500 : ℝ) / a k =
      2 * (103 / 500 : ℝ) / 42 +
        (2 * (103 / 500 : ℝ) / (93 / 5000 : ℝ)) *
          ∑ k ∈ Finset.range M, (93 / 5000 : ℝ) / a (k + 1) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    have e : ∑ k ∈ Finset.range M,
          2 * (103 / 500 : ℝ) / (93 / 5000 : ℝ) * ((93 / 5000 : ℝ) / a (k + 1)) =
        ∑ k ∈ Finset.range M, 2 * (103 / 500 : ℝ) / a (k + 1) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e, add_comm]; simp [a]
  change ∑ k ∈ Finset.range (M + 1), 2 * (103 / 500 : ℝ) / a k ≤ 922 / 10
  rw [hsplit]
  have hm := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2 * (103 / 500) / (93 / 5000))
  linarith [Real.log_two_lt_d9]

/-- Total left-half solutions in `[42 √L, 2688 √L]` are at most `92.2 √L` for large `t`. -/
theorem sharp1_mid_window_bound :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | 42 * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 2688 * Real.sqrt (Real.log (t : ℝ))}.ncard : ℝ) ≤
        (922 / 10 : ℝ) * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨L3min, hsub⟩ := sharp1SubintervalBoundProp_holds
  obtain ⟨T1, hT1⟩ :=
    Filter.eventually_atTop.mp (tendsto_log3.eventually_ge_atTop (max L3min (10 ^ 8)))
  refine ⟨max 16 T1, fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have hL3 := hT1 t (le_trans (le_max_right _ _) ht)
  have hsub' := @hsub t ht16 (le_trans (le_max_left _ _) hL3)
  obtain ⟨hL_pos, _, hL2_large, hL_ge⟩ := dyadic_log_facts ht16 (le_trans (le_max_right _ _) hL3)
  set L : ℝ := Real.log (t : ℝ); set L2 : ℝ := Real.log L; set s : ℝ := Real.sqrt L
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hLs : L = s * s := (Real.mul_self_sqrt hL_pos.le).symm
  have hsL2 : L2 ^ 5 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hL_ge
    rwa [show L2 ^ 10 = (L2 ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hupper_B : 2688 * s ≤ 32 * L / L2 ^ ((4 : ℝ) / 3) := by
    have h43 : L2 ^ ((4 : ℝ) / 3) ≤ L2 ^ 2 := by
      rw [← Real.rpow_natCast L2 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hL23 : (84 : ℝ) ≤ L2 ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 8) hL2_large 3; linarith
    have h2688 : 2688 * L2 ^ ((4 : ℝ) / 3) ≤ 32 * L2 ^ 5 := by nlinarith [sq_nonneg L2]
    rw [le_div_iff₀ (by positivity)]
    calc 2688 * s * L2 ^ ((4 : ℝ) / 3) = s * (2688 * L2 ^ ((4 : ℝ) / 3)) := by ring
      _ ≤ s * (32 * s) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ = 32 * L := by rw [hLs]; ring
  set M : ℕ := 142258
  have hgrid : (4410000 / 31 : ℝ) < ((M + 1 : ℕ) : ℝ) := by norm_num [M]
  have hM_hi : 42 + (M : ℝ) * (93 / 5000) ≤ 2688 := by norm_num [M]
  have hΔpos : 0 < (93 / 5000 : ℝ) * s := by positivity
  let m0s : ℕ → ℝ := fun k => (42 + (k : ℝ) * (93 / 5000)) * s
  let blk : ℕ → Set (ℕ × ℕ) := fun k =>
    {p ∈ leftHalfSet t | m0s k ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0s k + (93 / 5000 : ℝ) * s}
  have hcover : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s} ⊆
      ⋃ k ∈ Finset.range (M + 1), blk k := by
    intro p ⟨hp, hpA, hpB⟩
    let k : ℕ := Nat.floor (((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s))
    have hq_nn : 0 ≤ ((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s) :=
      div_nonneg (sub_nonneg.mpr hpA) hΔpos.le
    have hq_lt : ((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s) < ((M + 1 : ℕ) : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (by linarith : (p.2 : ℝ) - 42 * s ≤ 2688 * s - 42 * s)
        hΔpos.le
      have hnum : (2688 * s - 42 * s) / ((93 / 5000 : ℝ) * s) = 4410000 / 31 := by
        field_simp [hs0.ne']; norm_num
      linarith
    refine Set.mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr ((Nat.floor_lt hq_nn).mpr hq_lt), hp, ?_, ?_⟩
    · dsimp [m0s]; linarith [(le_div_iff₀ hΔpos).mp (Nat.floor_le hq_nn)]
    · dsimp [m0s]
      have hlt := Nat.lt_floor_add_one (((p.2 : ℝ) - 42 * s) / ((93 / 5000 : ℝ) * s))
      linarith [(div_lt_iff₀ hΔpos).mp hlt]
  have hfinU := (leftHalfSet_finite ht2).subset
    (Set.iUnion₂_subset fun _ _ _ hp => hp.1 : (⋃ k ∈ Finset.range (M + 1), blk k) ⊆ _)
  have hcardR : ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1), ((blk k).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hcover hfinU).trans (Finset.set_ncard_biUnion_le _ _)
  have hpiece : ∀ k ∈ Finset.range (M + 1),
      ((blk k).ncard : ℝ) ≤ 2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) * s := by
    intro k hk
    have hkR : (k : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_lo : 42 * s ≤ m0s k := by dsimp [m0s]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_hi : m0s k ≤ 2688 * s := by
      have hk_mul : (k : ℝ) * (93 / 5000) ≤ (M : ℝ) * (93 / 5000) :=
        mul_le_mul_of_nonneg_right hkR (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hk_mul, hM_hi]) hs0.le
    have hp := hsub' hk_lo (hk_hi.trans hupper_B)
    have hm0k_pos : 0 < m0s k := lt_of_lt_of_le (mul_pos (by norm_num) hs0) hk_lo
    have hfl : (Nat.floor ((103 / 500 : ℝ) * L / m0s k) : ℝ) ≤ (103 / 500 : ℝ) * L / m0s k :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) hL_pos.le) hm0k_pos.le)
    have heq : 2 * ((103 / 500 : ℝ) * L / m0s k) =
        2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000)) * s := by
      dsimp [m0s]; rw [hLs]; field_simp [hs0.ne']
    linarith
  calc _ ≤ ∑ k ∈ Finset.range (M + 1), ((blk k).ncard : ℝ) := hcardR
    _ ≤ (∑ k ∈ Finset.range (M + 1),
          2 * (103 / 500 : ℝ) / (42 + (k : ℝ) * (93 / 5000))) * s := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hpiece
    _ ≤ (922 / 10 : ℝ) * s := mul_le_mul_of_nonneg_right (sharp1_harmonic_sum_le hM_hi) hs0.le

end SingmastersConjecture.Outer.SqrtLogBound

namespace SingmastersConjecture.Outer

/-- **Hybrid unconditional `√(log t)` bound (`420`)**. -/
theorem multiplicity_le_420_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 420 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T2, hT2⟩ := SqrtLogBound.sharp1_mid_window_bound
  obtain ⟨T3, hT3⟩ := SqrtLogBound.sharp_tail_bound (show (92 : ℝ) ≤ 2688 by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 10)
  refine SqrtLogBound.multiplicity_le_of_tail_bound (C := 42) (K := 1678 / 10) (by norm_num)
    (by norm_num) ⟨max 2 (max T2 T3), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htT2 : T2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htT3 : T3 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  set s := Real.sqrt (Real.log (t : ℝ))
  set B := 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)
  have hsub : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s} ∪
      {p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} := fun p ⟨hp, h1, h2⟩ =>
    (le_total (p.2 : ℝ) (2688 * s)).elim (fun h => Or.inl ⟨hp, h1, h⟩) (fun h => Or.inr ⟨hp, h, h2⟩)
  have hfin1 := (leftHalfSet_finite ht2).subset
    (fun _ hp => hp.1 : {p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s} ⊆ _)
  have hfin2 := (leftHalfSet_finite ht2).subset
    (fun _ hp => hp.1 : {p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆ _)
  have hsplit : ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ({p ∈ leftHalfSet t | 42 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2688 * s}.ncard : ℝ) +
      ({p ∈ leftHalfSet t | 2688 * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)
  have hmid := hT2 t htT2; have htail := hT3 t htT3
  have hK' := mul_le_mul_of_nonneg_right
    (by linarith [SqrtLogBound.sharpTailCoeff_2688_le] :
      SqrtLogBound.sharpTailCoeff 2688 + 1 / 10 ≤ 756 / 10)
    (Real.sqrt_nonneg (Real.log (t : ℝ)))
  linarith

/-- **Milestone 2 unconditional bound (`436`)**. -/
theorem multiplicity_le_436_sqrt_log :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 436 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_420_sqrt_log
  exact ⟨T, fun t ht => (hT t ht).trans (by nlinarith [Real.sqrt_nonneg (Real.log (t : ℝ))])⟩

end SingmastersConjecture.Outer
