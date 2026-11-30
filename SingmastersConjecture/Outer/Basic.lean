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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import SingmastersConjecture.Statements
public import SingmastersConjecture.MainTheorem
public import SingmastersConjecture.Analytic.KaneEstimate
public import SingmastersConjecture.Distance.DistanceBound
public import SingmastersConjecture.Equidistribution.Equidistribution
public import SingmastersConjecture.Prerequisites.StrongPNT
public import SingmastersConjecture.Prerequisites.VinogradovExpSumProof

/-!
# Shared Foundation for Outer-Triangle Hypotheses (H1–H9)

This module defines the canonical Pascal-triangle multiplicity `multiplicity` (shorthand `N`),
the left-half solution set `leftHalfSet`, the outer left-half solution set `outerLeftSet`, and the
outer count `outerLeftCount`. It establishes the exact reflection identity, the unconditional
master bound `N t ≤ 6 + 2 * outerLeftCount ε t` from `MRSTT` (and directly from
`Theorem1_3_interior`), column injectivity, monotonicity in `ε`, and elementary binomial bounds.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Core Definitions -/

/-- The multiplicity of `t` in Pascal's triangle: the number of pairs `(n, m)` with
`n.choose m = t`. For `t ≥ 2`, the solution set is finite (`finite_solutions`) and every solution
satisfies `1 ≤ m < n ≤ t` (`solution_bounds`). -/
noncomputable def multiplicity (t : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1.choose p.2 = t}.ncard

/-- Standard shorthand `N(t)` for `multiplicity t`. -/
noncomputable abbrev N (t : ℕ) : ℕ := multiplicity t

/-- Left-half solutions `(n, m)` to `C(n, m) = t` satisfying `2 * m ≤ n`. -/
def leftHalfSet (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 ≤ p.1}

/-- Outer left-half solutions `(n, m)` to `C(n, m) = t`:
`2 ≤ m < exp((log n)^(2/3 + ε))` and `2 * m ≤ n`. -/
def outerLeftSet (ε : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧
    (p.2 : ℝ) < Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε)) ∧
    2 * p.2 ≤ p.1}

/-- Number of outer left-half solutions `O_ε(t)` at threshold parameter `ε`. -/
noncomputable def outerLeftCount (ε : ℝ) (t : ℕ) : ℕ :=
  (outerLeftSet ε t).ncard

/-- Pascal's triangle reflection map `(n, m) ↦ (n, n - m)`. -/
def swapCoord (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, p.1 - p.2)

/-! ## Acyclic Unconditional Baseline Bridges -/

/-- Unconditional `Proposition1_9` assembled directly from the baseline modules so `Outer.*`
avoids importing the top-level `SingmastersConjecture` root. -/
theorem proposition1_9_base : Proposition1_9 :=
  let h12i := proposition1_12_i strong_pnt Prerequisites.vinogradov_exp_sum
  let h12ii := proposition1_12_ii h12i
  Distance.proposition1_9 strong_pnt h12i h12ii

/-- Unconditional `MRSTT` assembled directly from the baseline modules. -/
theorem mrstt_base : MRSTT :=
  mrstt_of_propositions proposition1_9_base proposition1_10

/-- Unconditional `Theorem1_3_interior` assembled directly from the baseline modules. -/
theorem theorem1_3_interior_base : Theorem1_3_interior :=
  theorem1_3_interior_of_mrstt mrstt_base

/-! ## Finiteness and Containment -/

/-- The left-half solution set is finite for every `t ≥ 2`. -/
theorem leftHalfSet_finite {t : ℕ} (ht : 2 ≤ t) : (leftHalfSet t).Finite :=
  (finite_solutions ht).subset fun _ hp => hp.1

/-- Every outer left-half solution lies in `leftHalfSet t`. -/
theorem outerLeftSet_subset_leftHalfSet (ε : ℝ) (t : ℕ) :
    outerLeftSet ε t ⊆ leftHalfSet t :=
  fun _ hp => ⟨hp.1, hp.2.2.2⟩

/-- There are no outer left-half solutions when `t < 2` (since `2 ≤ m` and `2 * m ≤ n` force
`4 ≤ n ≤ n.choose m = t`). -/
theorem outerLeftSet_eq_empty_of_lt_two (ε : ℝ) {t : ℕ} (ht : t < 2) :
    outerLeftSet ε t = ∅ := by
  ext ⟨n, m⟩
  simp only [outerLeftSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hch, hm2, _, h2m⟩
  have hle : n ≤ n.choose m := le_choose_of_one_le_of_lt (by omega) (by omega)
  omega

/-- The outer left-half solution set is finite for all `ε : ℝ` and all `t : ℕ`. -/
theorem outerLeftSet_finite (ε : ℝ) (t : ℕ) : (outerLeftSet ε t).Finite := by
  rcases lt_or_ge t 2 with ht | ht
  · rw [outerLeftSet_eq_empty_of_lt_two ε ht]
    exact Set.finite_empty
  · exact (leftHalfSet_finite ht).subset (outerLeftSet_subset_leftHalfSet ε t)

/-! ## Reflection Symmetry and Left-Half Multiplicity Bounds -/

/-- There is at most one central binomial representation `(2 * m).choose m = t`. -/
theorem central_solutions_subsingleton (t : ℕ) :
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.Subsingleton := by
  rintro ⟨n₁, m₁⟩ ⟨h₁, heq₁⟩ ⟨n₂, m₂⟩ ⟨h₂, heq₂⟩
  dsimp only at h₁ heq₁ h₂ heq₂
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hle : n₁.choose m₁ ≤ n₂.choose m₁ := Nat.choose_le_choose m₁ (by omega)
      have hlt' : n₂.choose m₁ < n₂.choose m₂ := choose_strictMono_right_half hlt (by omega)
      omega
    · exact heq
    · have hle : n₂.choose m₂ ≤ n₁.choose m₂ := Nat.choose_le_choose m₂ (by omega)
      have hlt' : n₁.choose m₂ < n₁.choose m₁ := choose_strictMono_right_half hgt (by omega)
      omega
  exact Prod.ext (by omega) hm

/-- The number of central binomial representations of `t` is at most `1`. -/
theorem central_solutions_ncard_le_one (t : ℕ) :
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.ncard ≤ 1 :=
  (Set.ncard_le_one (central_solutions_subsingleton t).finite).mpr
    fun _ ha _ hb => central_solutions_subsingleton t ha hb

/-- Exact reflection identity: `N t` plus the central-binomial indicator equals twice the
number of left-half solutions. -/
theorem multiplicity_add_central_eq_two_mul_leftHalf (t : ℕ) (ht : 2 ≤ t) :
    N t + {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.ncard =
      2 * (leftHalfSet t).ncard := by
  have hfin : (leftHalfSet t).Finite := leftHalfSet_finite ht
  have hEq : {p : ℕ × ℕ | p.1.choose p.2 = t} =
      leftHalfSet t ∪ swapCoord '' leftHalfSet t := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, swapCoord]
    constructor
    · intro hch
      have hmn : m ≤ n := (solution_bounds ht hch).2.1.le
      by_cases h2m : 2 * m ≤ n
      · exact Or.inl ⟨hch, h2m⟩
      · refine Or.inr ⟨(n, n - m), ⟨?_, by omega⟩, Prod.ext rfl (by omega)⟩
        rw [Nat.choose_symm hmn]
        exact hch
    · rintro (⟨hch, _⟩ | ⟨⟨a, b⟩, ⟨hch, h2b⟩, heq⟩)
      · exact hch
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [Nat.choose_symm (by omega : b ≤ a)]
        exact hch
  have hInter : leftHalfSet t ∩ swapCoord '' leftHalfSet t =
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1} := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, swapCoord]
    constructor
    · rintro ⟨⟨hch, h2m⟩, ⟨⟨a, b⟩, ⟨_, h2b⟩, heq⟩⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hch, by omega⟩
    · rintro ⟨hch, h2m⟩
      refine ⟨⟨hch, by omega⟩, ⟨(n, m), ⟨hch, by omega⟩, Prod.ext rfl (by omega)⟩⟩
  have hInj : Set.InjOn swapCoord (leftHalfSet t) := by
    rintro ⟨n₁, m₁⟩ ⟨_, h2m₁⟩ ⟨n₂, m₂⟩ ⟨_, h2m₂⟩ heq
    simp only [swapCoord, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (by omega)
  have hcard := Set.ncard_union_add_ncard_inter (leftHalfSet t)
    (swapCoord '' leftHalfSet t) hfin (hfin.image swapCoord)
  rw [← hEq, hInter, hInj.ncard_image, ← Nat.two_mul] at hcard
  exact hcard

/-- Symmetry upper bound: `N t ≤ 2 * (leftHalfSet t).ncard` for every `t ≥ 2`. -/
theorem multiplicity_le_two_mul_leftHalf (t : ℕ) (ht : 2 ≤ t) :
    N t ≤ 2 * (leftHalfSet t).ncard := by
  have h := multiplicity_add_central_eq_two_mul_leftHalf t ht
  omega

/-- Symmetry lower bound: `2 * (leftHalfSet t).ncard - 1 ≤ N t` for every `t ≥ 2`. -/
theorem two_mul_leftHalf_sub_one_le (t : ℕ) (ht : 2 ≤ t) :
    2 * (leftHalfSet t).ncard - 1 ≤ N t := by
  have h1 := multiplicity_add_central_eq_two_mul_leftHalf t ht
  have h2 := central_solutions_ncard_le_one t
  omega

/-- When `t ≥ 2` is not a central binomial coefficient, `N t = 2 * (leftHalfSet t).ncard`. -/
theorem multiplicity_eq_two_mul_leftHalf_of_no_central (t : ℕ) (ht : 2 ≤ t)
    (hnc : ∀ m : ℕ, (2 * m).choose m ≠ t) : N t = 2 * (leftHalfSet t).ncard := by
  have h1 := multiplicity_add_central_eq_two_mul_leftHalf t ht
  have hempty : {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1} = ∅ := by
    ext ⟨n, m⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hch, heq⟩
    rw [← heq] at hch
    exact hnc m hch
  rw [hempty, Set.ncard_empty, add_zero] at h1
  exact h1

/-- Any set `A` of strictly left-half solutions (`2 * m < n`) to `C(n, m) = t` contributes at least
`2 * A.ncard` to `N t` via Pascal's triangle reflection. -/
theorem two_mul_ncard_le_multiplicity_of_strictLeft {t : ℕ} (ht : 2 ≤ t) {A : Set (ℕ × ℕ)}
    (hA : ∀ p ∈ A, p.1.choose p.2 = t ∧ 2 * p.2 < p.1) : 2 * A.ncard ≤ N t := by
  have hAfin : A.Finite := (finite_solutions ht).subset fun p hp => (hA p hp).1
  have hInj : Set.InjOn swapCoord A := by
    rintro ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ heq
    have h1 := (hA _ hp₁).2
    have h2 := (hA _ hp₂).2
    simp only [swapCoord, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (by omega)
  have hDisj : Disjoint A (swapCoord '' A) := by
    rw [Set.disjoint_left]
    rintro ⟨n, m⟩ hp ⟨⟨a, b⟩, hq, heq⟩
    have h1 := (hA _ hp).2
    have h2 := (hA _ hq).2
    simp only [swapCoord, Prod.mk.injEq] at heq
    omega
  have hSub : A ∪ swapCoord '' A ⊆ {p : ℕ × ℕ | p.1.choose p.2 = t} := by
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact (hA p hp).1
    · have h2 := (hA q hq).2
      change q.1.choose (q.1 - q.2) = t
      rw [Nat.choose_symm (by omega : q.2 ≤ q.1)]
      exact (hA q hq).1
  calc 2 * A.ncard = A.ncard + A.ncard := Nat.two_mul A.ncard
    _ = A.ncard + (swapCoord '' A).ncard := by rw [hInj.ncard_image]
    _ = (A ∪ swapCoord '' A).ncard := (Set.ncard_union_eq hDisj hAfin (hAfin.image swapCoord)).symm
    _ ≤ N t := Set.ncard_le_ncard hSub (finite_solutions ht)

/-! ## Master Outer-Region Multiplicity Bounds -/

/-- Master outer-region bound from `MRSTT`: for any `0 < ε < 1` and all sufficiently large `t`,
`N t ≤ 6 + 2 * outerLeftCount ε t`. -/
theorem multiplicity_le_six_add_two_mul_outer_of_mrstt (hM : MRSTT)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t := by
  obtain ⟨t₁, ht₁⟩ := hM ε hε0 hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set I : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 2 := ht₁ t htt₁
  have hsub : leftHalfSet t ⊆ ({(t, 1)} ∪ outerLeftSet ε t) ∪ I := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    have hm1 : 1 ≤ m := (solution_bounds ht2 hch).1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · left; left
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Set.mem_singleton _
    · by_cases hlt : (m : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε))
      · left; right
        exact ⟨hch, hm2, hlt, h2m⟩
      · right
        exact ⟨hch, le_of_not_gt hlt, h2m⟩
  have hfinU : (({(t, 1)} ∪ outerLeftSet ε t) ∪ I).Finite :=
    ((Set.finite_singleton _).union (outerLeftSet_finite ε t)).union hIfin
  have hle1 : (leftHalfSet t).ncard ≤ (({(t, 1)} ∪ outerLeftSet ε t) ∪ I).ncard :=
    Set.ncard_le_ncard hsub hfinU
  have hle2 : (({(t, 1)} ∪ outerLeftSet ε t) ∪ I).ncard ≤
      ({(t, 1)} ∪ outerLeftSet ε t).ncard + I.ncard :=
    Set.ncard_union_le _ _
  have hle3 : ({(t, 1)} ∪ outerLeftSet ε t).ncard ≤
      ({(t, 1)} : Set (ℕ × ℕ)).ncard + outerLeftCount ε t :=
    Set.ncard_union_le _ _
  have hsing : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton (t, 1)
  have hmult : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t ht2
  omega

/-- Master outer-region bound directly from `Theorem1_3_interior`: for any `0 < ε < 1` and all
sufficiently large `t`, `N t ≤ 6 + 2 * outerLeftCount ε t`. -/
theorem multiplicity_le_six_add_two_mul_outer_of_theorem1_3_interior
    (hInt : Theorem1_3_interior) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t := by
  obtain ⟨t₁, ht₁⟩ := hInt ε hε0 hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set I : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧
      Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε))}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 4 := ht₁ t htt₁
  set E : Set (ℕ × ℕ) := {(t, 1), (t, t - 1)}
  have hEfin : E.Finite := (Set.finite_singleton _).insert _
  have hEcard : E.ncard ≤ 2 := by
    calc E.ncard ≤ ({(t, t - 1)} : Set (ℕ × ℕ)).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]
  have hsub : {p : ℕ × ℕ | p.1.choose p.2 = t} ⊆
      (E ∪ I) ∪ (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t) := by
    rintro ⟨n, m⟩ hch
    simp only [Set.mem_ofPred_eq] at hch
    obtain ⟨hm1, hmn, _⟩ := solution_bounds ht2 hch
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Or.inl (Or.inl (Set.mem_insert _ _))
    · by_cases hm_eq : m = n - 1
      · have hch' : n.choose 1 = t := by
          have hsym := Nat.choose_symm (n := n) (k := 1) (by omega)
          rw [← hm_eq] at hsym
          exact hsym.symm.trans hch
        rw [Nat.choose_one_right] at hch'
        subst hch'
        subst hm_eq
        exact Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · by_cases h2m : 2 * m ≤ n
        · by_cases hlt : (m : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε))
          · exact Or.inr (Or.inl ⟨hch, by omega, hlt, h2m⟩)
          · have hge : Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) :=
              le_of_not_gt hlt
            have h2mr : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
            exact Or.inl (Or.inr ⟨hch, hge, by linarith⟩)
        · have hsym : n.choose (n - m) = t := by
            rw [Nat.choose_symm (by omega : m ≤ n)]
            exact hch
          have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) :=
            Nat.cast_sub (by omega : m ≤ n)
          by_cases hlt :
              ((n - m : ℕ) : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε))
          · refine Or.inr (Or.inr ⟨(n, n - m), ⟨hsym, by omega, hlt, by omega⟩, ?_⟩)
            simp only [swapCoord]
            exact Prod.ext rfl (by omega)
          · have hge : Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤
                (n : ℝ) - (m : ℝ) := by
              rw [← hcast]
              exact le_of_not_gt hlt
            have h2mr : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : n < 2 * m)
            exact Or.inl (Or.inr ⟨hch, by linarith, by linarith⟩)
  have hO := outerLeftSet_finite ε t
  have hfinAll : ((E ∪ I) ∪ (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t)).Finite :=
    (hEfin.union hIfin).union (hO.union (hO.image swapCoord))
  have h1 : N t ≤ ((E ∪ I) ∪ (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t)).ncard :=
    Set.ncard_le_ncard hsub hfinAll
  have h2 := Set.ncard_union_le (E ∪ I) (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t)
  have h3 := Set.ncard_union_le E I
  have h4 : (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t).ncard ≤
      outerLeftCount ε t + (swapCoord '' outerLeftSet ε t).ncard :=
    Set.ncard_union_le _ _
  have h5 : (swapCoord '' outerLeftSet ε t).ncard ≤ outerLeftCount ε t :=
    Set.ncard_image_le hO
  omega

/-- Unconditional master outer-region bound: for every `0 < ε < 1`, there exists `T` such that
`N t ≤ 6 + 2 * outerLeftCount ε t` for all `t ≥ T`. -/
theorem multiplicity_le_six_add_two_mul_outer (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t :=
  multiplicity_le_six_add_two_mul_outer_of_mrstt mrstt_base ε hε0 hε1

/-! ## Column Injectivity and Monotonicity in `ε` -/

/-- Column injectivity for `t ≥ 2`: at most one row `n` satisfies `n.choose m = t`. -/
theorem choose_eq_imp_left_eq {t n₁ n₂ m : ℕ} (ht : 2 ≤ t)
    (h₁ : n₁.choose m = t) (h₂ : n₂.choose m = t) : n₁ = n₂ := by
  have hm1 : 1 ≤ m := (solution_bounds ht h₁).1
  have hmn₁ : m ≤ n₁ := (solution_bounds ht h₁).2.1.le
  have hmn₂ : m ≤ n₂ := (solution_bounds ht h₂).2.1.le
  rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · have := choose_strictMono_left hm1 hmn₁ hlt
    omega
  · exact heq
  · have := choose_strictMono_left hm1 hmn₂ hgt
    omega

/-- Column injectivity restricted to `leftHalfSet t`. -/
theorem choose_eq_imp_left_eq_of_leftHalf {t n₁ n₂ m : ℕ} (ht : 2 ≤ t)
    (h₁ : (n₁, m) ∈ leftHalfSet t) (h₂ : (n₂, m) ∈ leftHalfSet t) : n₁ = n₂ :=
  choose_eq_imp_left_eq ht h₁.1 h₂.1

/-- The column projection `Prod.snd` is injective on `leftHalfSet t` for `t ≥ 2`. -/
theorem injOn_snd_leftHalfSet {t : ℕ} (ht : 2 ≤ t) :
    Set.InjOn Prod.snd (leftHalfSet t) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h₂ : p₂.1.choose p₁.2 = t := by
    rw [heq]
    exact hp₂.1
  exact Prod.ext (choose_eq_imp_left_eq ht hp₁.1 h₂) heq

/-- Any subset of `leftHalfSet t` whose column coordinates are bounded by `M` has cardinality
at most `M`. -/
theorem ncard_le_of_subset_leftHalfSet_of_snd_le {t M : ℕ} (ht : 2 ≤ t) {S : Set (ℕ × ℕ)}
    (hS : S ⊆ leftHalfSet t) (hM : ∀ p ∈ S, p.2 ≤ M) : S.ncard ≤ M := by
  have hmaps : ∀ p ∈ S, p.2 ∈ (Finset.Icc 1 M : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨(solution_bounds ht (hS hp).1).1, hM p hp⟩
  have hle := Set.ncard_le_ncard_of_injOn Prod.snd hmaps
    (Set.InjOn.mono hS (injOn_snd_leftHalfSet ht)) (Finset.finite_toSet (Finset.Icc 1 M))
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
  omega

/-- For every natural number `n ≥ 3`, `1 < Real.log n`. -/
lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.lt_log_iff_exp_lt hpos]
  exact lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn)

/-- Monotonicity of `outerLeftSet` in the exponent parameter `ε`. -/
theorem outerLeftSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (t : ℕ) :
    outerLeftSet ε₁ t ⊆ outerLeftSet ε₂ t := by
  rintro ⟨n, m⟩ ⟨hch, hm2, hlt, h2m⟩
  have hlog1 : 1 ≤ Real.log (n : ℝ) := (one_lt_log_of_three_le (by omega : 3 ≤ n)).le
  have hrpow : Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε₁) ≤
      Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε₂) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  exact ⟨hch, hm2, lt_of_lt_of_le hlt (Real.exp_le_exp.mpr hrpow), h2m⟩

/-- Monotonicity of `outerLeftCount` in the exponent parameter `ε`. -/
theorem outerLeftCount_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (t : ℕ) :
    outerLeftCount ε₁ t ≤ outerLeftCount ε₂ t :=
  Set.ncard_le_ncard (outerLeftSet_mono hε t) (outerLeftSet_finite ε₂ t)

/-! ## Elementary Binomial Bounds -/

/-- Upper bound `m! * C(n, m) ≤ n ^ m` in `ℕ`. -/
theorem factorial_mul_choose_le_pow (n m : ℕ) : m.factorial * n.choose m ≤ n ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n m

/-- Upper bound `C(n, m) ≤ n ^ m / m!` in `ℝ`. -/
theorem choose_le_pow_div_factorial (n m : ℕ) :
    (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have h : ((m.factorial * n.choose m : ℕ) : ℝ) ≤ ((n ^ m : ℕ) : ℝ) := by
    exact_mod_cast factorial_mul_choose_le_pow n m
  push_cast at h
  linarith

/-- Lower bound `n ^ m ≤ m ^ m * C(n, m)` in `ℕ` for `m ≤ n`. -/
theorem pow_le_pow_mul_choose (m : ℕ) : ∀ {n : ℕ}, m ≤ n → n ^ m ≤ m ^ m * n.choose m := by
  induction m with
  | zero =>
    intro n _
    simp only [pow_zero, Nat.choose_zero_right, mul_one, le_refl]
  | succ m ih =>
    intro n hmn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmn' : m ≤ n' := by omega
    have hmul : (n' + 1) * m ≤ n' * (m + 1) := by nlinarith
    have hpow : ((n' + 1) * m) ^ m ≤ (n' * (m + 1)) ^ m := Nat.pow_le_pow_left hmul m
    rw [mul_pow, mul_pow] at hpow
    have hih : n' ^ m ≤ m ^ m * n'.choose m := ih hmn'
    have hstep1 : (n' + 1) ^ m * m ^ m ≤ (n'.choose m * (m + 1) ^ m) * m ^ m := by
      calc (n' + 1) ^ m * m ^ m ≤ n' ^ m * (m + 1) ^ m := hpow
        _ ≤ (m ^ m * n'.choose m) * (m + 1) ^ m := Nat.mul_le_mul_right _ hih
        _ = (n'.choose m * (m + 1) ^ m) * m ^ m := by ring
    have hstep2 : (n' + 1) ^ m ≤ n'.choose m * (m + 1) ^ m :=
      Nat.le_of_mul_le_mul_right hstep1 Nat.pow_self_pos
    have hstep3 : (n' + 1) ^ (m + 1) ≤ ((n' + 1) * n'.choose m) * (m + 1) ^ m := by
      calc (n' + 1) ^ (m + 1) = (n' + 1) * (n' + 1) ^ m := by rw [pow_succ']
        _ ≤ (n' + 1) * (n'.choose m * (m + 1) ^ m) := Nat.mul_le_mul_left _ hstep2
        _ = ((n' + 1) * n'.choose m) * (m + 1) ^ m := by ring
    rw [Nat.add_one_mul_choose_eq n' m] at hstep3
    calc (n' + 1) ^ (m + 1)
        ≤ ((n' + 1).choose (m + 1) * (m + 1)) * (m + 1) ^ m := hstep3
      _ = (m + 1) ^ (m + 1) * (n' + 1).choose (m + 1) := by rw [pow_succ']; ring

/-- Lower bound `(n / m) ^ m ≤ C(n, m)` in `ℝ` for `m ≤ n`. -/
theorem div_pow_le_choose {n m : ℕ} (hmn : m ≤ n) :
    ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, le_refl]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [div_pow, div_le_iff₀ (pow_pos hm_pos m)]
    have h : ((n ^ m : ℕ) : ℝ) ≤ ((m ^ m * n.choose m : ℕ) : ℝ) := by
      exact_mod_cast pow_le_pow_mul_choose m hmn
    push_cast at h
    linarith

end SingmastersConjecture
