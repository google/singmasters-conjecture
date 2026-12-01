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
public import SingmastersConjecture.Outer.OuterUniqueness
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
namespace SingmastersConjecture
def multiplicityGeSet (k X : ℕ) : Set ℕ := {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ k ≤ N t}
noncomputable def countMultiplicityGe (k X : ℕ) : ℕ := (multiplicityGeSet k X).ncard
def colValSet (m X : ℕ) : Set ℕ := {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ ∃ n : ℕ, 2 * m ≤ n ∧ n.choose m = t}
def largeColTailSet (M X : ℕ) : Set ℕ :=
  {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ ∃ n m : ℕ, M ≤ m ∧ 2 * m ≤ n ∧ n.choose m = t}
def pairCollisionAll (a b : ℕ) : Set ℕ :=
  {t : ℕ | ∃ n₁ n₂ : ℕ, 2 * a ≤ n₁ ∧ 2 * b ≤ n₂ ∧ n₁.choose a = t ∧ n₂.choose b = t}
def pairCollisionSet (a b X : ℕ) : Set ℕ := {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ t ∈ pairCollisionAll a b}
def solvedPairs : Finset (ℕ × ℕ) :=
  {(2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 4), (3, 6), (4, 6), (4, 8)}
def ellipticSolvedPairs : Finset (ℕ × ℕ) :=
  {(2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (4, 6), (4, 8)}
def SolvedPairsFinite : Prop := ∀ p ∈ solvedPairs, (pairCollisionAll p.1 p.2).Finite
def EllipticSolvedPairsFinite : Prop := ∀ p ∈ ellipticSolvedPairs, (pairCollisionAll p.1 p.2).Finite
theorem ellipticSolvedPairsFinite_of_solvedPairsFinite (h : SolvedPairsFinite) :
    EllipticSolvedPairsFinite :=
  fun p hp => h p (Finset.mem_of_subset (by decide) hp)
def BombieriPilaPairBound : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → ∀ ε : ℝ, 0 < ε →
    (fun X : ℕ => ((pairCollisionSet a b X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / ((a * b : ℕ) : ℝ) + ε))
private lemma finite_of_le_X {X : ℕ} {S : Set ℕ} (hS : ∀ t ∈ S, t ≤ X) : S.Finite :=
  (Finset.range (X + 1)).finite_toSet.subset fun t ht => by
    simp only [Finset.coe_range, Set.mem_Iio]; have := hS t ht; omega
theorem multiplicityGeSet_finite (k X : ℕ) : (multiplicityGeSet k X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1
theorem colValSet_finite (m X : ℕ) : (colValSet m X).Finite := finite_of_le_X fun _ ht => ht.2.1
theorem largeColTailSet_finite (M X : ℕ) : (largeColTailSet M X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1
theorem pairCollisionSet_finite (a b X : ℕ) : (pairCollisionSet a b X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1
theorem countMultiplicityGe_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : ℕ) :
    countMultiplicityGe k₂ X ≤ countMultiplicityGe k₁ X :=
  Set.ncard_le_ncard (fun _ ht => ⟨ht.1, ht.2.1, hk.trans ht.2.2⟩) (multiplicityGeSet_finite k₁ X)
private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ (s : Set ι), f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
theorem colValSet_ncard_le {m X : ℕ} (hm : 1 ≤ m) :
    ((colValSet m X).ncard : ℝ) ≤ (m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; set U : ℕ := ⌊(m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹)⌋₊
  have hsub : colValSet m X ⊆ (fun n : ℕ => n.choose m) '' (Finset.Icc 1 U : Set ℕ) := by
    rintro t ⟨_, htX, n, h2m, hch⟩
    refine ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩), hch⟩
    have hdiv : ((n : ℝ) / m) ^ m ≤ X :=
      (div_pow_le_choose (by omega)).trans (by exact_mod_cast hch.trans_le htX)
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hrpow
    linarith [(div_le_iff₀ hm_pos).mp hrpow]
  have hcard : (colValSet m X).ncard ≤ U :=
    (Set.ncard_le_ncard hsub ((Finset.Icc 1 U).finite_toSet.image _)).trans
      ((Set.ncard_image_le (Finset.Icc 1 U).finite_toSet).trans_eq
        (by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega))
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
theorem largeColTailSet_ncard_le {M X : ℕ} (hM : 1 ≤ M) (hX : 2 ≤ X) :
    ((largeColTailSet M X).ncard : ℝ) ≤
      (Real.log (X : ℝ) / Real.log 2) ^ 2 * (X : ℝ) ^ ((M : ℝ)⁻¹) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  set K : ℕ := ⌊Real.log (X : ℝ) / Real.log 2⌋₊
  have hsub : largeColTailSet M X ⊆ ⋃ m ∈ (Finset.Icc M K : Set ℕ), colValSet m X := by
    rintro t ⟨ht2, htX, n, m, hMm, h2m, hch⟩
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hMm, Nat.le_floor ?_⟩))
      ⟨ht2, htX, n, h2m, hch⟩
    exact (le_log_div_log_two_of_choose_eq ht2 hch h2m).trans (div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast htX)) hlog2.le)
  have hncard : (largeColTailSet M X).ncard ≤ ∑ m ∈ Finset.Icc M K, (colValSet m X).ncard :=
    (Set.ncard_le_ncard hsub ((Finset.Icc M K).finite_toSet.biUnion
      fun m _ => colValSet_finite m X)).trans (ncard_biUnion_finset_le _ _)
  have hKle : (K : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
  have hterm : ∀ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ) ≤
      (Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹) := fun m hm => by
    obtain ⟨hm1', hm2'⟩ := Finset.mem_Icc.mp hm
    exact (colValSet_ncard_le (le_trans hM hm1')).trans (mul_le_mul
      ((Nat.cast_le.mpr hm2').trans hKle)
      (Real.rpow_le_rpow_of_exponent_le hX1
        (inv_anti₀ (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hm1')))
      (by positivity) (by positivity))
  have hcardK : ((Finset.Icc M K).card : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
    (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega : (Finset.Icc M K).card ≤ K)).trans hKle
  calc ((largeColTailSet M X).ncard : ℝ)
      ≤ ∑ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ) := by exact_mod_cast hncard
    _ ≤ ((Finset.Icc M K).card : ℝ) *
          ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (Real.log (X : ℝ) / Real.log 2) *
          ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hcardK (by positivity)
    _ = (Real.log (X : ℝ) / Real.log 2) ^ 2 * (X : ℝ) ^ ((M : ℝ)⁻¹) := by ring
theorem largeColTailSet_isBigO (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => ((largeColTailSet M X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / (M : ℝ) + ε)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 / ε) ^ 2 / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXp : (0 : ℝ) < X := by linarith
  have h1 := Real.add_one_le_exp (Real.log ((X : ℝ) ^ (ε / 2)))
  rw [Real.exp_log (Real.rpow_pos_of_pos hXp _), Real.log_rpow hXp] at h1
  have h2 : Real.log (X : ℝ) ≤ (2 / ε) * (X : ℝ) ^ (ε / 2) := by
    have hm := mul_le_mul_of_nonneg_left (by linarith : ε / 2 * Real.log X ≤ (X : ℝ) ^ (ε / 2))
      (by positivity : (0 : ℝ) ≤ 2 / ε)
    rwa [show (2 / ε) * (ε / 2 * Real.log (X : ℝ)) = Real.log X by field_simp] at hm
  have hsq : (Real.log (X : ℝ)) ^ 2 ≤ (2 / ε) ^ 2 * (X : ℝ) ^ ε := by
    calc (Real.log (X : ℝ)) ^ 2 ≤ ((2 / ε) * (X : ℝ) ^ (ε / 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg hX1) h2 2
      _ = (2 / ε) ^ 2 * (X : ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hXp.le]; norm_num
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc ((largeColTailSet M X).ncard : ℝ)
      ≤ ((Real.log (X : ℝ)) ^ 2 / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / M) := by
        simpa only [div_pow, one_div] using largeColTailSet_ncard_le hM hX
    _ ≤ (((2 / ε) ^ 2 * (X : ℝ) ^ ε) / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / M) := by gcongr
    _ = ((2 / ε) ^ 2 / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / M + ε) := by
        rw [Real.rpow_add hXp]; ring
private lemma isBigO_rpow_of_le {f : ℕ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : f =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ α)) :
    f =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ β) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  obtain ⟨C, hC⟩ := hf; obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC
  refine ⟨max C 0, Filter.eventually_atTop.mpr ⟨max 1 X₀, fun X hX => ?_⟩⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_left 1 X₀).trans hX
  have h1 := hX₀ X ((le_max_right 1 X₀).trans hX)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) α)] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) β)]
  exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hαβ) (le_max_right _ _)))
private lemma isBigO_of_finite_pairCollision {a b : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hfin : (pairCollisionAll a b).Finite) :
    (fun X : ℕ => ((pairCollisionSet a b X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((pairCollisionAll a b).ncard : ℝ), Filter.eventually_atTop.mpr ⟨1, fun X hX => ?_⟩⟩
  have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hX) hα
  have hsub : pairCollisionSet a b X ⊆ pairCollisionAll a b := fun _ ht => ht.2.2
  have hle : ((pairCollisionSet a b X).ncard : ℝ) ≤ (pairCollisionAll a b).ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  nlinarith
private lemma isBigO_add_nonneg {f₁ f₂ g : ℕ → ℝ}
    (hf₁ : ∀ X, 0 ≤ f₁ X) (hf₂ : ∀ X, 0 ≤ f₂ X) (hg : ∀ X, 0 ≤ g X)
    (h₁ : f₁ =O[Filter.atTop] g) (h₂ : f₂ =O[Filter.atTop] g) :
    (fun X => f₁ X + f₂ X) =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff] at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁⟩ := h₁; obtain ⟨C₂, hC₂⟩ := h₂
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hC₁
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hC₂
  refine ⟨C₁ + C₂, Filter.eventually_atTop.mpr ⟨max X₁ X₂, fun X hX => ?_⟩⟩
  have b₁ := hX₁ X ((le_max_left _ _).trans hX); have b₂ := hX₂ X ((le_max_right _ _).trans hX)
  rw [Real.norm_of_nonneg (hf₁ X), Real.norm_of_nonneg (hg X)] at b₁
  rw [Real.norm_of_nonneg (hf₂ X), Real.norm_of_nonneg (hg X)] at b₂
  rw [Real.norm_of_nonneg (add_nonneg (hf₁ X) (hf₂ X)), Real.norm_of_nonneg (hg X)]; linarith
private lemma isBigO_finset_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i ∈ s, ∀ X, 0 ≤ f i X) (hg : ∀ X, 0 ≤ g X)
    (hO : ∀ i ∈ s, f i =O[Filter.atTop] g) : (fun X => ∑ i ∈ s, f i X) =O[Filter.atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Asymptotics.isBigO_iff]
    exact ⟨0, Filter.eventually_atTop.mpr ⟨0, fun _ _ => by simp⟩⟩
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using isBigO_add_nonneg
      (hf a (Finset.mem_insert_self a s))
      (fun X => Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi) X) hg
      (hO a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hO i (Finset.mem_insert_of_mem hi)))
private lemma isBigO_of_le_nonneg {f h g : ℕ → ℝ}
    (hf : ∀ X, 0 ≤ f X) (hh : ∀ X, 0 ≤ h X) (hg : ∀ X, 0 ≤ g X)
    (hle : ∀ X, f X ≤ h X) (hO : h =O[Filter.atTop] g) : f =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO; obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC
  refine ⟨C, Filter.eventually_atTop.mpr ⟨X₀, fun X hX => ?_⟩⟩
  have hb := hX₀ X hX; rw [Real.norm_of_nonneg (hh X), Real.norm_of_nonneg (hg X)] at hb
  rw [Real.norm_of_nonneg (hf X), Real.norm_of_nonneg (hg X)]; exact (hle X).trans hb
private lemma ncard_cols_ge_two {t : ℕ} (ht : 2 ≤ t) :
    N t ≤ 2 * ({p ∈ leftHalfSet t | 2 ≤ p.2}.ncard + 1) := by
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 2 ≤ p.2}
  have hS₂_fin : S₂.Finite := (leftHalfSet_finite ht).subset fun _ hp => hp.1
  have hsub : leftHalfSet t ⊆ {(t, 1)} ∪ S₂ := fun ⟨n, m⟩ ⟨hch, h2m⟩ => by
    rcases eq_or_lt_of_le (solution_bounds ht hch).1 with rfl | hm2
    · rw [Nat.choose_one_right] at hch; exact Or.inl (hch ▸ Set.mem_singleton _)
    · exact Or.inr ⟨⟨hch, h2m⟩, hm2⟩
  have h1 := Set.ncard_le_ncard hsub ((Set.finite_singleton _).union hS₂_fin)
  have h2 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) S₂
  have h3 : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton _
  have := multiplicity_le_two_mul_leftHalf t ht; omega
private lemma exists_two_cols_ge_two_of_five_le {t : ℕ} (ht : 2 ≤ t) (hN : 5 ≤ N t) :
    ∃ a b : ℕ, 2 ≤ a ∧ a < b ∧ t ∈ pairCollisionAll a b := by
  have := ncard_cols_ge_two ht
  have hfin : {p ∈ leftHalfSet t | 2 ≤ p.2}.Finite := (leftHalfSet_finite ht).subset fun _ h => h.1
  obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, ⟨⟨hc1, h2m1⟩, hm1⟩, ⟨⟨hc2, h2m2⟩, hm2⟩, hne⟩ :=
    (Set.one_lt_ncard_iff hfin).mp (by omega)
  dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2
  have hm_ne : m₁ ≠ m₂ := fun h => hne (Prod.ext (choose_eq_imp_left_eq ht hc1 (h ▸ hc2)) h)
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact ⟨m₁, m₂, hm1, hlt, n₁, n₂, h2m1, h2m2, hc1, hc2⟩
  · exact ⟨m₂, m₁, hm2, hgt, n₂, n₁, h2m2, h2m1, hc2, hc1⟩
private lemma exists_three_cols_ge_two_of_seven_le {t : ℕ} (ht : 2 ≤ t) (hN : 7 ≤ N t) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧
      t ∈ pairCollisionAll a b ∧ t ∈ pairCollisionAll a c ∧ t ∈ pairCollisionAll b c := by
  have := ncard_cols_ge_two ht
  have hfin : {p ∈ leftHalfSet t | 2 ≤ p.2}.Finite := (leftHalfSet_finite ht).subset fun _ h => h.1
  obtain ⟨p₁, p₂, p₃, h1, h2, h3, h12, h13, h23⟩ := (Set.two_lt_ncard_iff hfin).mp (by omega)
  have col_ne {p q : ℕ × ℕ} (hp : p ∈ leftHalfSet t) (hq : q ∈ leftHalfSet t) (h : p ≠ q) :
      p.2 ≠ q.2 := fun hm => h (Prod.ext (choose_eq_imp_left_eq ht hp.1 (hm ▸ hq.1)) hm)
  have mk {p q : ℕ × ℕ} (hp : p ∈ leftHalfSet t) (hq : q ∈ leftHalfSet t) :
      t ∈ pairCollisionAll p.2 q.2 := ⟨p.1, q.1, hp.2, hq.2, hp.1, hq.1⟩
  rcases lt_or_gt_of_ne (col_ne h1.1 h2.1 h12) with h12' | h21'
  · rcases lt_or_gt_of_ne (col_ne h2.1 h3.1 h23) with h23' | h32'
    · exact ⟨p₁.2, p₂.2, p₃.2, h1.2, h12', h23', mk h1.1 h2.1, mk h1.1 h3.1, mk h2.1 h3.1⟩
    · rcases lt_or_gt_of_ne (col_ne h1.1 h3.1 h13) with h13' | h31'
      · exact ⟨p₁.2, p₃.2, p₂.2, h1.2, h13', h32', mk h1.1 h3.1, mk h1.1 h2.1, mk h3.1 h2.1⟩
      · exact ⟨p₃.2, p₁.2, p₂.2, h3.2, h31', h12', mk h3.1 h1.1, mk h3.1 h2.1, mk h1.1 h2.1⟩
  · rcases lt_or_gt_of_ne (col_ne h1.1 h3.1 h13) with h13' | h31'
    · exact ⟨p₂.2, p₁.2, p₃.2, h2.2, h21', h13', mk h2.1 h1.1, mk h2.1 h3.1, mk h1.1 h3.1⟩
    · rcases lt_or_gt_of_ne (col_ne h2.1 h3.1 h23) with h23' | h32'
      · exact ⟨p₂.2, p₃.2, p₁.2, h2.2, h23', h31', mk h2.1 h3.1, mk h2.1 h1.1, mk h3.1 h1.1⟩
      · exact ⟨p₃.2, p₂.2, p₁.2, h3.2, h32', h21', mk h3.1 h2.1, mk h3.1 h1.1, mk h2.1 h1.1⟩
theorem countMultiplicityGe_five_le_tail_add_pairs (M X : ℕ) :
    countMultiplicityGe 5 X ≤
      (largeColTailSet M X).ncard +
        ∑ p ∈ ((Finset.range M ×ˢ Finset.range M).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2),
          (pairCollisionSet p.1 p.2 X).ncard := by
  set P := (Finset.range M ×ˢ Finset.range M).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2
  have hsub : multiplicityGeSet 5 X ⊆
      largeColTailSet M X ∪ ⋃ p ∈ (P : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X := by
    rintro t ⟨ht2, htX, hN⟩
    obtain ⟨a, b, ha, hab, n₁, n₂, h2a, h2b, hc1, hc2⟩ := exists_two_cols_ge_two_of_five_le ht2 hN
    by_cases hbM : M ≤ b
    · exact Or.inl ⟨ht2, htX, n₂, b, hbM, h2b, hc2⟩
    · refine Or.inr (Set.mem_biUnion (x := (a, b)) ?_ ⟨ht2, htX, n₁, n₂, h2a, h2b, hc1, hc2⟩)
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, ha, hab⟩
  have hfinU := (largeColTailSet_finite M X).union
    (P.finite_toSet.biUnion fun p _ => pairCollisionSet_finite p.1 p.2 X)
  have h1 := Set.ncard_le_ncard hsub hfinU
  have h2 := Set.ncard_union_le (largeColTailSet M X)
    (⋃ p ∈ (P : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X)
  have h3 := ncard_biUnion_finset_le P fun p => pairCollisionSet p.1 p.2 X
  unfold countMultiplicityGe; omega
private lemma isBigO_of_le_tail_add_pairs {k M : ℕ} {P : Finset (ℕ × ℕ)} {α : ℝ}
    (hle : ∀ X, countMultiplicityGe k X ≤
      (largeColTailSet M X).ncard + ∑ p ∈ P, (pairCollisionSet p.1 p.2 X).ncard)
    (htail : (fun X : ℕ => ((largeColTailSet M X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α))
    (hpairs : ∀ p ∈ P, (fun X : ℕ => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α)) :
    (fun X : ℕ => (countMultiplicityGe k X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α) := by
  have hg : ∀ X : ℕ, 0 ≤ (X : ℝ) ^ α := fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hs := isBigO_finset_sum_nonneg P (fun p X => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) _
    (fun _ _ _ => Nat.cast_nonneg _) hg hpairs
  exact isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) hg
    (fun X => by exact_mod_cast hle X)
    (isBigO_add_nonneg (fun _ => Nat.cast_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hg htail hs)
private lemma pairs14_ge :
    ∀ p ∈ (Finset.range 14 ×ˢ Finset.range 14).filter (fun p => 2 ≤ p.1 ∧ p.1 < p.2),
      p ∉ solvedPairs → 14 ≤ p.1 * p.2 := by decide
theorem countMultiplicityGe_five_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 5 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 14 + ε)) := by
  refine isBigO_of_le_tail_add_pairs (countMultiplicityGe_five_le_tail_add_pairs 14)
    (by simpa using largeColTailSet_isBigO 14 (by decide) ε hε) fun p hp => ?_
  obtain ⟨_, ha, hab⟩ := Finset.mem_filter.mp hp
  by_cases hmem : p ∈ solvedPairs
  · exact isBigO_of_finite_pairCollision (by positivity) (hSP p hmem)
  · have hdiv : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤ 1 / 14 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast pairs14_ge p hp hmem)
    exact isBigO_rpow_of_le (by linarith) (hBP p.1 p.2 ha hab ε hε)
private lemma isBigO_count_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : ℝ}
    (h : (fun X : ℕ => (countMultiplicityGe k₁ X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α)) :
    (fun X : ℕ => (countMultiplicityGe k₂ X : ℝ)) =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ α) :=
  isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _)
    (fun X => by exact_mod_cast countMultiplicityGe_antitone hk X) h
theorem countMultiplicityGe_six_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 6 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 14 + ε)) :=
  isBigO_count_mono (by decide) (countMultiplicityGe_five_isBigO hBP hSP ε hε)
private lemma thirtyfive_le_mul_of_not_ellipticSolved {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h1 : (a, b) ∉ ellipticSolvedPairs) (h2 : (a, c) ∉ ellipticSolvedPairs) : 35 ≤ b * c := by
  have nm {x y : ℕ} (h : (x, y) ∉ ellipticSolvedPairs) :
      (x, y) ≠ (2, 3) ∧ (x, y) ≠ (2, 4) ∧ (x, y) ≠ (2, 6) ∧ (x, y) ≠ (3, 4) ∧
      (x, y) ≠ (3, 6) ∧ (x, y) ≠ (4, 6) := by
    simp only [ellipticSolvedPairs, Finset.mem_insert, Finset.mem_singleton] at h; tauto
  have u1 := nm h1; have u2 := nm h2
  simp only [ne_eq, Prod.mk.injEq, not_and] at u1 u2
  rcases (by omega : 7 ≤ b ∨ 5 ≤ a ∨ a = 2 ∨ a = 3 ∨ a = 4) with hb7 | ha5 | rfl | rfl | rfl
  · nlinarith
  · nlinarith
  all_goals have : 5 ≤ b := (by omega); have : 7 ≤ c := (by omega); nlinarith
theorem countMultiplicityGe_seven_isBigO_of_elliptic
    (hBP : BombieriPilaPairBound) (hES : EllipticSolvedPairsFinite) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 7 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 35 + ε)) := by
  set U := (Finset.range 35 ×ˢ Finset.range 35).filter
    fun p => 2 ≤ p.1 ∧ p.1 < p.2 ∧ 35 ≤ p.1 * p.2
  refine isBigO_of_le_tail_add_pairs (P := ellipticSolvedPairs ∪ U) (M := 35) (fun X => ?_)
    (by simpa using largeColTailSet_isBigO 35 (by decide) ε hε) fun p hp => ?_
  · have hsub : multiplicityGeSet 7 X ⊆ largeColTailSet 35 X ∪
        ⋃ p ∈ ((ellipticSolvedPairs ∪ U : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
          pairCollisionSet p.1 p.2 X := by
      rintro t ⟨ht2, htX, hN⟩
      obtain ⟨a, b, c, ha, hab, hbc, htab, htac, htbc⟩ :=
        exists_three_cols_ge_two_of_seven_le ht2 hN
      by_cases hc35 : 35 ≤ c
      · obtain ⟨_, n₃, _, h2c, _, hc3⟩ := htbc
        exact Or.inl ⟨ht2, htX, n₃, c, hc35, h2c, hc3⟩
      by_cases h1 : (a, b) ∈ ellipticSolvedPairs
      · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_union_left _ h1))
          ⟨ht2, htX, htab⟩)
      by_cases h2 : (a, c) ∈ ellipticSolvedPairs
      · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_union_left _ h2))
          ⟨ht2, htX, htac⟩)
      have h35 := thirtyfive_le_mul_of_not_ellipticSolved ha hab hbc h1 h2
      refine Or.inr (Set.mem_biUnion (x := (b, c)) ?_ ⟨ht2, htX, htbc⟩)
      simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      exact Or.inr ⟨⟨by omega, by omega⟩, by omega, hbc, h35⟩
    have hfinU := (largeColTailSet_finite 35 X).union
      ((ellipticSolvedPairs ∪ U).finite_toSet.biUnion fun p _ => pairCollisionSet_finite p.1 p.2 X)
    have h1 := Set.ncard_le_ncard hsub hfinU
    have h2 := Set.ncard_union_le (largeColTailSet 35 X)
      (⋃ p ∈ ((ellipticSolvedPairs ∪ U : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)),
        pairCollisionSet p.1 p.2 X)
    have h3 := ncard_biUnion_finset_le (ellipticSolvedPairs ∪ U)
      fun p => pairCollisionSet p.1 p.2 X
    unfold countMultiplicityGe; omega
  · rcases Finset.mem_union.mp hp with hE | hU
    · exact isBigO_of_finite_pairCollision (by positivity) (hES p hE)
    · obtain ⟨_, ha, hab, h35⟩ := Finset.mem_filter.mp hU
      have hdiv : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤ 1 / 35 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h35)
      exact isBigO_rpow_of_le (by linarith) (hBP p.1 p.2 ha hab ε hε)
theorem countMultiplicityGe_eight_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 8 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 35 + ε)) :=
  isBigO_count_mono (by decide) (countMultiplicityGe_seven_isBigO_of_elliptic hBP
    (ellipticSolvedPairsFinite_of_solvedPairsFinite hSP) ε hε)
theorem countMultiplicityGe_five_isBigO_of_pairwiseFiniteness
    (hPF : PairwiseFiniteness) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 5 X : ℝ)) =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ ε) := by
  set M : ℕ := ⌈(ε / 2)⁻¹⌉₊ + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_le : (1 : ℝ) / M + ε / 2 ≤ ε := by
    have hε2 : 0 < ε / 2 := by linarith
    have hM_ge : (ε / 2)⁻¹ ≤ (M : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (show ⌈(ε / 2)⁻¹⌉₊ ≤ M by dsimp only [M]; omega))
    have hmul := mul_le_mul_of_nonneg_left hM_ge hε2.le; rw [mul_inv_cancel₀ hε2.ne'] at hmul
    have hinv : (1 : ℝ) / M ≤ ε / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hM1)).mpr (by linarith)
    linarith
  refine isBigO_of_le_tail_add_pairs (countMultiplicityGe_five_le_tail_add_pairs M)
    (isBigO_rpow_of_le hM_le (largeColTailSet_isBigO M hM1 (ε / 2) (by linarith))) fun p hp => ?_
  obtain ⟨_, ha, hab⟩ := Finset.mem_filter.mp hp
  exact isBigO_of_finite_pairCollision hε.le (hPF p.1 p.2 ha hab)
theorem countMultiplicityGe_six_isBigO_of_pairwiseFiniteness
    (hPF : PairwiseFiniteness) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 6 X : ℝ)) =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ ε) :=
  isBigO_count_mono (by decide) (countMultiplicityGe_five_isBigO_of_pairwiseFiniteness hPF ε hε)
end SingmastersConjecture
