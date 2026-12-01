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

Defines `multiplicity` (`N`), `leftHalfSet`, `outerLeftSet`, `outerLeftCount`, and `swapCoord`, and
proves reflection identities, the unconditional master bound `N t ≤ 6 + 2 * outerLeftCount ε t`,
column injectivity, monotonicity in `ε`, and elementary binomial inequalities.
-/

@[expose] public section

namespace SingmastersConjecture

/-- The multiplicity of `t` in Pascal's triangle: `#{(n, m) | n.choose m = t}`. -/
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

/-- Unconditional `Proposition1_9` assembled directly from the baseline modules. -/
theorem proposition1_9_base : Proposition1_9 :=
  let h12i := proposition1_12_i strong_pnt Prerequisites.vinogradov_exp_sum
  Distance.proposition1_9 strong_pnt h12i (proposition1_12_ii h12i)

/-- Unconditional `MRSTT` assembled directly from the baseline modules. -/
theorem mrstt_base : MRSTT :=
  mrstt_of_propositions proposition1_9_base proposition1_10

/-- Unconditional `Theorem1_3_interior` assembled directly from the baseline modules. -/
theorem theorem1_3_interior_base : Theorem1_3_interior :=
  theorem1_3_interior_of_mrstt mrstt_base

theorem leftHalfSet_finite {t : ℕ} (ht : 2 ≤ t) : (leftHalfSet t).Finite :=
  (finite_solutions ht).subset fun _ hp => hp.1

theorem outerLeftSet_subset_leftHalfSet (ε : ℝ) (t : ℕ) :
    outerLeftSet ε t ⊆ leftHalfSet t :=
  fun _ hp => ⟨hp.1, hp.2.2.2⟩

theorem outerLeftSet_eq_empty_of_lt_two (ε : ℝ) {t : ℕ} (ht : t < 2) :
    outerLeftSet ε t = ∅ := by
  ext ⟨n, m⟩
  simp only [outerLeftSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hch, hm2, _, h2m⟩
  have := le_choose_of_one_le_of_lt (n := n) (m := m) (by omega) (by omega)
  omega

theorem outerLeftSet_finite (ε : ℝ) (t : ℕ) : (outerLeftSet ε t).Finite := by
  rcases lt_or_ge t 2 with ht | ht
  · simp [outerLeftSet_eq_empty_of_lt_two ε ht]
  · exact (leftHalfSet_finite ht).subset (outerLeftSet_subset_leftHalfSet ε t)

theorem central_solutions_subsingleton (t : ℕ) :
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.Subsingleton := by
  rintro ⟨n₁, m₁⟩ ⟨h₁, heq₁⟩ ⟨n₂, m₂⟩ ⟨h₂, heq₂⟩
  dsimp only at h₁ heq₁ h₂ heq₂
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have := Nat.choose_le_choose m₁ (show n₁ ≤ n₂ by omega)
      have := choose_strictMono_right_half hlt (show 2 * m₂ ≤ n₂ by omega); omega
    · rfl
    · have := Nat.choose_le_choose m₂ (show n₂ ≤ n₁ by omega)
      have := choose_strictMono_right_half hgt (show 2 * m₁ ≤ n₁ by omega); omega
  exact Prod.ext (by omega) hm

theorem central_solutions_ncard_le_one (t : ℕ) :
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.ncard ≤ 1 :=
  (Set.ncard_le_one (central_solutions_subsingleton t).finite).mpr
    fun _ ha _ hb => central_solutions_subsingleton t ha hb

/-- Exact reflection identity: `N t + #{central} = 2 * #(leftHalfSet t)`. -/
theorem multiplicity_add_central_eq_two_mul_leftHalf (t : ℕ) (ht : 2 ≤ t) :
    N t + {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1}.ncard =
      2 * (leftHalfSet t).ncard := by
  have hfin := leftHalfSet_finite ht
  have hEq : {p : ℕ × ℕ | p.1.choose p.2 = t} =
      leftHalfSet t ∪ swapCoord '' leftHalfSet t := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, swapCoord]
    refine ⟨fun hch => ?_, ?_⟩
    · have hmn := (solution_bounds ht hch).2.1.le
      by_cases h2m : 2 * m ≤ n
      · exact Or.inl ⟨hch, h2m⟩
      · exact Or.inr ⟨(n, n - m), ⟨Nat.choose_symm hmn ▸ hch, by omega⟩, Prod.ext rfl (by omega)⟩
    · rintro (⟨hch, _⟩ | ⟨⟨a, b⟩, ⟨hch, h2b⟩, heq⟩)
      · exact hch
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Nat.choose_symm (by omega : b ≤ a) ▸ hch
  have hInter : leftHalfSet t ∩ swapCoord '' leftHalfSet t =
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1} := by
    ext ⟨n, m⟩
    simp only [leftHalfSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, swapCoord]
    refine ⟨?_, fun ⟨hch, h2m⟩ => ⟨⟨hch, by omega⟩, ⟨(n, m), ⟨hch, by omega⟩,
      Prod.ext rfl (by omega)⟩⟩⟩
    rintro ⟨⟨hch, h2m⟩, ⟨⟨a, b⟩, ⟨_, h2b⟩, heq⟩⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hch, by omega⟩
  have hInj : Set.InjOn swapCoord (leftHalfSet t) := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ heq => by
    simp only [swapCoord, Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
  have hcard := Set.ncard_union_add_ncard_inter _ _ hfin (hfin.image swapCoord)
  rwa [← hEq, hInter, hInj.ncard_image, ← Nat.two_mul] at hcard

theorem multiplicity_le_two_mul_leftHalf (t : ℕ) (ht : 2 ≤ t) :
    N t ≤ 2 * (leftHalfSet t).ncard := by
  have := multiplicity_add_central_eq_two_mul_leftHalf t ht; omega

theorem two_mul_leftHalf_sub_one_le (t : ℕ) (ht : 2 ≤ t) :
    2 * (leftHalfSet t).ncard - 1 ≤ N t := by
  have := multiplicity_add_central_eq_two_mul_leftHalf t ht
  have := central_solutions_ncard_le_one t; omega

theorem multiplicity_eq_two_mul_leftHalf_of_no_central (t : ℕ) (ht : 2 ≤ t)
    (hnc : ∀ m : ℕ, (2 * m).choose m ≠ t) : N t = 2 * (leftHalfSet t).ncard := by
  have h1 := multiplicity_add_central_eq_two_mul_leftHalf t ht
  have hempty : {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 * p.2 = p.1} = ∅ := by
    ext ⟨n, m⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hch, rfl⟩; exact hnc m hch
  simpa [hempty] using h1

theorem two_mul_ncard_le_multiplicity_of_strictLeft {t : ℕ} (ht : 2 ≤ t) {A : Set (ℕ × ℕ)}
    (hA : ∀ p ∈ A, p.1.choose p.2 = t ∧ 2 * p.2 < p.1) : 2 * A.ncard ≤ N t := by
  have hAfin : A.Finite := (finite_solutions ht).subset fun p hp => (hA p hp).1
  have hInj : Set.InjOn swapCoord A := fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ heq => by
    have := (hA _ hp₁).2; have := (hA _ hp₂).2
    simp only [swapCoord, Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
  have hDisj : Disjoint A (swapCoord '' A) := Set.disjoint_left.mpr fun ⟨_, _⟩ hp ⟨⟨_, _⟩, hq, h⟩ =>
    by have := (hA _ hp).2; have := (hA _ hq).2; simp only [swapCoord, Prod.mk.injEq] at h; omega
  have hSub : A ∪ swapCoord '' A ⊆ {p : ℕ × ℕ | p.1.choose p.2 = t} := by
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact (hA p hp).1
    · change q.1.choose (q.1 - q.2) = t
      rw [Nat.choose_symm (by have := (hA q hq).2; omega)]; exact (hA q hq).1
  calc 2 * A.ncard = A.ncard + (swapCoord '' A).ncard := by rw [Nat.two_mul, hInj.ncard_image]
    _ = (A ∪ swapCoord '' A).ncard := (Set.ncard_union_eq hDisj hAfin (hAfin.image swapCoord)).symm
    _ ≤ N t := Set.ncard_le_ncard hSub (finite_solutions ht)

/-- Master outer-region bound from `MRSTT`: `N t ≤ 6 + 2 * outerLeftCount ε t` for large `t`. -/
theorem multiplicity_le_six_add_two_mul_outer_of_mrstt (hM : MRSTT)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t := by
  obtain ⟨t₁, ht₁⟩ := hM ε hε0 hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  set I : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1.choose p.2 = t ∧
    Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 2 := ht₁ t ((le_max_right _ _).trans ht)
  have hsub : leftHalfSet t ⊆ ({(t, 1)} ∪ outerLeftSet ε t) ∪ I := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    rcases eq_or_lt_of_le (solution_bounds ht2 hch).1 with rfl | hm2
    · rw [Nat.choose_one_right] at hch; subst hch; exact Or.inl (Or.inl rfl)
    · by_cases hlt : (m : ℝ) < Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε))
      · exact Or.inl (Or.inr ⟨hch, hm2, hlt, h2m⟩)
      · exact Or.inr ⟨hch, le_of_not_gt hlt, h2m⟩
  have hle1 := Set.ncard_le_ncard hsub
    (((Set.finite_singleton _).union (outerLeftSet_finite ε t)).union hIfin)
  have hle2 := Set.ncard_union_le ({(t, 1)} ∪ outerLeftSet ε t) I
  have hle3 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) (outerLeftSet ε t)
  have hsing : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton (t, 1)
  have hmult := multiplicity_le_two_mul_leftHalf t ht2
  change _ ≤ _ + outerLeftCount ε t at hle3; omega

/-- Master outer-region bound directly from `Theorem1_3_interior`. -/
theorem multiplicity_le_six_add_two_mul_outer_of_theorem1_3_interior
    (hInt : Theorem1_3_interior) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t := by
  obtain ⟨t₁, ht₁⟩ := hInt ε hε0 hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  set I : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1.choose p.2 = t ∧
    Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε)) ≤ (p.2 : ℝ) ∧
    (p.2 : ℝ) ≤ (p.1 : ℝ) - Real.exp (Real.log (p.1 : ℝ) ^ ((2 : ℝ) / 3 + ε))}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hIcard : I.ncard ≤ 4 := ht₁ t ((le_max_right _ _).trans ht)
  set E : Set (ℕ × ℕ) := {(t, 1), (t, t - 1)}
  have hEcard : E.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_singleton])
  have hsub : {p : ℕ × ℕ | p.1.choose p.2 = t} ⊆
      (E ∪ I) ∪ (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t) := by
    rintro ⟨n, m⟩ hch
    simp only [Set.mem_ofPred_eq] at hch
    obtain ⟨hm1, hmn, _⟩ := solution_bounds ht2 hch
    let B := Real.exp (Real.log (n : ℝ) ^ ((2 : ℝ) / 3 + ε))
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; rw [Nat.choose_one_right] at hch; subst hch; exact Or.inl (Or.inl (Or.inl rfl))
    · by_cases hm_eq : m = n - 1
      · rw [hm_eq, Nat.choose_symm (k := 1) (by omega), Nat.choose_one_right] at hch
        subst hch; subst hm_eq; exact Or.inl (Or.inl (Or.inr rfl))
      · by_cases h2m : 2 * m ≤ n
        · by_cases hlt : (m : ℝ) < B
          · exact Or.inr (Or.inl ⟨hch, by omega, hlt, h2m⟩)
          · have h2mr : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
            exact Or.inl (Or.inr ⟨hch, le_of_not_gt hlt, by linarith⟩)
        · have hsym : n.choose (n - m) = t := Nat.choose_symm (by omega : m ≤ n) ▸ hch
          by_cases hlt : ((n - m : ℕ) : ℝ) < B
          · refine Or.inr (Or.inr ⟨(n, n - m), ⟨hsym, by omega, hlt, by omega⟩, ?_⟩)
            simp only [swapCoord]; exact Prod.ext rfl (by omega)
          · have hge : B ≤ (n : ℝ) - (m : ℝ) :=
              Nat.cast_sub (R := ℝ) (by omega : m ≤ n) ▸ le_of_not_gt hlt
            have h2mr : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : n < 2 * m)
            exact Or.inl (Or.inr ⟨hch, by linarith, by linarith⟩)
  have hO := outerLeftSet_finite ε t
  have h1 := Set.ncard_le_ncard hsub
    ((((Set.finite_singleton _).insert _).union hIfin).union (hO.union (hO.image swapCoord)))
  have h2 := Set.ncard_union_le (E ∪ I) (outerLeftSet ε t ∪ swapCoord '' outerLeftSet ε t)
  have h3 := Set.ncard_union_le E I
  have h4 := Set.ncard_union_le (outerLeftSet ε t) (swapCoord '' outerLeftSet ε t)
  have h5 := Set.ncard_image_le (f := swapCoord) hO
  change N t ≤ _ at h1; change _ ≤ outerLeftCount ε t + _ at h4
  change _ ≤ outerLeftCount ε t at h5; omega

theorem multiplicity_le_six_add_two_mul_outer (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * outerLeftCount ε t :=
  multiplicity_le_six_add_two_mul_outer_of_mrstt mrstt_base ε hε0 hε1

theorem choose_eq_imp_left_eq {t n₁ n₂ m : ℕ} (ht : 2 ≤ t)
    (h₁ : n₁.choose m = t) (h₂ : n₂.choose m = t) : n₁ = n₂ := by
  have hm1 := (solution_bounds ht h₁).1
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have := choose_strictMono_left hm1 (solution_bounds ht h₁).2.1.le hlt; omega
  · rfl
  · have := choose_strictMono_left hm1 (solution_bounds ht h₂).2.1.le hgt; omega

theorem choose_eq_imp_left_eq_of_leftHalf {t n₁ n₂ m : ℕ} (ht : 2 ≤ t)
    (h₁ : (n₁, m) ∈ leftHalfSet t) (h₂ : (n₂, m) ∈ leftHalfSet t) : n₁ = n₂ :=
  choose_eq_imp_left_eq ht h₁.1 h₂.1

theorem injOn_snd_leftHalfSet {t : ℕ} (ht : 2 ≤ t) :
    Set.InjOn Prod.snd (leftHalfSet t) := fun _ hp₁ _ hp₂ heq =>
  Prod.ext (choose_eq_imp_left_eq ht hp₁.1 (heq ▸ hp₂.1)) heq

theorem ncard_le_of_subset_leftHalfSet_of_snd_le {t M : ℕ} (ht : 2 ≤ t) {S : Set (ℕ × ℕ)}
    (hS : S ⊆ leftHalfSet t) (hM : ∀ p ∈ S, p.2 ≤ M) : S.ncard ≤ M := by
  have hle := Set.ncard_le_ncard_of_injOn Prod.snd
    (fun p hp => Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨(solution_bounds ht (hS hp).1).1, hM p hp⟩))
    ((injOn_snd_leftHalfSet ht).mono hS) (Finset.finite_toSet (Finset.Icc 1 M))
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hle; omega

lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn))

theorem outerLeftSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (t : ℕ) :
    outerLeftSet ε₁ t ⊆ outerLeftSet ε₂ t := fun ⟨n, _⟩ ⟨hch, hm2, hlt, h2m⟩ =>
  ⟨hch, hm2, hlt.trans_le (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
    (one_lt_log_of_three_le (by omega : 3 ≤ n)).le (by linarith))), h2m⟩

theorem outerLeftCount_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (t : ℕ) :
    outerLeftCount ε₁ t ≤ outerLeftCount ε₂ t :=
  Set.ncard_le_ncard (outerLeftSet_mono hε t) (outerLeftSet_finite ε₂ t)

theorem factorial_mul_choose_le_pow (n m : ℕ) : m.factorial * n.choose m ≤ n ^ m :=
  Nat.descFactorial_eq_factorial_mul_choose n m ▸ Nat.descFactorial_le_pow n m

theorem choose_le_pow_div_factorial (n m : ℕ) :
    (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (mul_comm m.factorial (n.choose m) ▸ factorial_mul_choose_le_pow n m)

theorem pow_le_pow_mul_choose (m : ℕ) : ∀ {n : ℕ}, m ≤ n → n ^ m ≤ m ^ m * n.choose m := by
  intro n hmn
  have hle : ∏ j ∈ Finset.range m, n * (m - j) ≤ ∏ j ∈ Finset.range m, (n - j) * m :=
    Finset.prod_le_prod' fun j hj => by
      have := Finset.mem_range.mp hj
      zify [show j ≤ m by omega, show j ≤ n by omega]; nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hle
  exact Nat.le_of_mul_le_mul_right (by linarith) (Nat.factorial_pos m)

theorem div_pow_le_choose {n m : ℕ} (hmn : m ≤ n) :
    ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hm) m)]
    exact_mod_cast (mul_comm (m ^ m) (n.choose m) ▸ pow_le_pow_mul_choose m hmn)

end SingmastersConjecture
