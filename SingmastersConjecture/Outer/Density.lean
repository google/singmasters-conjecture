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

/-!
# Statistical Singmaster Density Bounds (H6)

This module formalizes Hypothesis H6, counting integers `2 ≤ t ≤ X` with high Pascal-triangle
multiplicity `N(t) ≥ k` (`countMultiplicityGe k X`):

1. **Exact large-column tail bound** (`largeColTailSet_ncard_le`, `largeColTailSet_isBigO`):
   the number of `2 ≤ t ≤ X` admitting any left-half representation with column `m ≥ M` (`M ≥ 1`)
   is at most `(log X / log 2)^2 * X ^ (1 / M)`, hence `O(X ^ (1 / M + ε))` for every `ε > 0`.
2. **Conditional Bombieri–Pila density aggregation**:
   - `countMultiplicityGe_six_isBigO` (and stronger `countMultiplicityGe_five_isBigO`):
     `BombieriPilaPairBound → SolvedPairsFinite → ∀ ε > 0, countMultiplicityGe 6 X =O X^(1/14+ε)`.
   - `countMultiplicityGe_eight_isBigO` (and stronger
     `countMultiplicityGe_seven_isBigO_of_elliptic`):
     `BombieriPilaPairBound → SolvedPairsFinite → ∀ ε > 0, countMultiplicityGe 8 X =O X^(1/35+ε)`
     (in fact depending only on `EllipticSolvedPairsFinite`, independent of `(2, 5)`).
3. **Unconditional reduction from `PairwiseFiniteness`**
   (`countMultiplicityGe_six_isBigO_of_pairwiseFiniteness`, and `k = 5`):
   `PairwiseFiniteness → ∀ ε > 0, countMultiplicityGe 6 X =O[Filter.atTop] X ^ ε`.
-/

@[expose] public section

namespace SingmastersConjecture

/-! ## Core Definitions -/

/-- The set of integers `2 ≤ t ≤ X` with Pascal-triangle multiplicity `N(t) ≥ k`. -/
def multiplicityGeSet (k X : ℕ) : Set ℕ :=
  {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ k ≤ N t}

/-- Count of integers `2 ≤ t ≤ X` with Pascal-triangle multiplicity at least `k`:
`#{2 ≤ t ≤ X : N(t) ≥ k}`. -/
noncomputable def countMultiplicityGe (k X : ℕ) : ℕ :=
  (multiplicityGeSet k X).ncard

/-- Left-half binomial values `2 ≤ t ≤ X` occurring in a single column `m` (`2 * m ≤ n`). -/
def colValSet (m X : ℕ) : Set ℕ :=
  {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ ∃ n : ℕ, 2 * m ≤ n ∧ n.choose m = t}

/-- Large-column tail set: values `2 ≤ t ≤ X` admitting a left-half representation `(n, m)`
with `M ≤ m` and `2 * m ≤ n`. -/
def largeColTailSet (M X : ℕ) : Set ℕ :=
  {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ ∃ n m : ℕ, M ≤ m ∧ 2 * m ≤ n ∧ n.choose m = t}

/-- All left-half collision values between fixed columns `a` and `b`. -/
def pairCollisionAll (a b : ℕ) : Set ℕ :=
  {t : ℕ | ∃ n₁ n₂ : ℕ, 2 * a ≤ n₁ ∧ 2 * b ≤ n₂ ∧ n₁.choose a = t ∧ n₂.choose b = t}

/-- Bounded left-half collision values `2 ≤ t ≤ X` between fixed columns `a` and `b`. -/
def pairCollisionSet (a b X : ℕ) : Set ℕ :=
  {t : ℕ | 2 ≤ t ∧ t ≤ X ∧ t ∈ pairCollisionAll a b}

/-- The nine classical Diophantine column pairs solved unconditionally in the literature
(1963–2008). -/
def solvedPairs : Finset (ℕ × ℕ) :=
  {(2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 4), (3, 6), (4, 6), (4, 8)}

/-- The eight elliptic solved column pairs (1963–1999), omitting the genus-2 pair `(2, 5)`. -/
def ellipticSolvedPairs : Finset (ℕ × ℕ) :=
  {(2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (4, 6), (4, 8)}

/-- Finiteness of collisions for all nine solved Diophantine pairs. -/
def SolvedPairsFinite : Prop :=
  ∀ p ∈ solvedPairs, (pairCollisionAll p.1 p.2).Finite

/-- Finiteness of collisions for the eight elliptic solved pairs. -/
def EllipticSolvedPairsFinite : Prop :=
  ∀ p ∈ ellipticSolvedPairs, (pairCollisionAll p.1 p.2).Finite

/-- `SolvedPairsFinite` implies `EllipticSolvedPairsFinite`. -/
theorem ellipticSolvedPairsFinite_of_solvedPairsFinite (h : SolvedPairsFinite) :
    EllipticSolvedPairsFinite := by
  intro p hp
  apply h p
  simp only [ellipticSolvedPairs, solvedPairs, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Bombieri–Pila / Heath-Brown pair-counting hypothesis: for every pair `2 ≤ a < b` and every
`ε > 0`, the number of left-half `(a, b)`-collisions `2 ≤ t ≤ X` is
`O(X ^ (1 / (a * b) + ε))`. -/
def BombieriPilaPairBound : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → ∀ ε : ℝ, 0 < ε →
    (fun X : ℕ => ((pairCollisionSet a b X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / ((a * b : ℕ) : ℝ) + ε))

/-! ## Finiteness & Monotonicity Helpers -/

private lemma finite_of_le_X {X : ℕ} {S : Set ℕ} (hS : ∀ t ∈ S, t ≤ X) : S.Finite := by
  refine (Finset.range (X + 1)).finite_toSet.subset fun t ht => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  have := hS t ht
  omega

/-- `multiplicityGeSet k X` is finite for all `k, X`. -/
theorem multiplicityGeSet_finite (k X : ℕ) : (multiplicityGeSet k X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1

/-- `colValSet m X` is finite for all `m, X`. -/
theorem colValSet_finite (m X : ℕ) : (colValSet m X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1

/-- `largeColTailSet M X` is finite for all `M, X`. -/
theorem largeColTailSet_finite (M X : ℕ) : (largeColTailSet M X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1

/-- `pairCollisionSet a b X` is finite for all `a, b, X`. -/
theorem pairCollisionSet_finite (a b X : ℕ) : (pairCollisionSet a b X).Finite :=
  finite_of_le_X fun _ ht => ht.2.1

/-- `countMultiplicityGe k X` is antitone in `k`. -/
theorem countMultiplicityGe_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (X : ℕ) :
    countMultiplicityGe k₂ X ≤ countMultiplicityGe k₁ X :=
  Set.ncard_le_ncard (fun _ ht => ⟨ht.1, ht.2.1, le_trans hk ht.2.2⟩)
    (multiplicityGeSet_finite k₁ X)

private lemma ncard_biUnion_finset_le {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ (s : Set ι), f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.biUnion_empty, Set.ncard_empty, Finset.sum_empty, le_refl]
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hsub := ih fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hunion := Set.ncard_union_le (f a) (⋃ i ∈ (s : Set ι), f i)
    omega

/-! ## Exact Large-Column Tail Bound -/

/-- Exact single-column upper bound: for `1 ≤ m`, at most `⌊m * X ^ (1 / m)⌋₊` integers
`2 ≤ t ≤ X` occur in left-half column `m`. -/
theorem colValSet_ncard_le {m X : ℕ} (hm : 1 ≤ m) :
    ((colValSet m X).ncard : ℝ) ≤ (m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : m ≠ 0 := by omega
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  set U : ℕ := ⌊(m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹)⌋₊
  have hsub : colValSet m X ⊆ (fun n : ℕ => n.choose m) '' (Finset.Icc 1 U : Set ℕ) := by
    rintro t ⟨_, htX, n, h2m, hch⟩
    refine ⟨n, ?_, hch⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    have hdiv : ((n : ℝ) / (m : ℝ)) ^ m ≤ (X : ℝ) := by
      calc ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := div_pow_le_choose (by omega)
        _ = (t : ℝ) := by exact_mod_cast hch
        _ ≤ (X : ℝ) := by exact_mod_cast htX
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ) / (m : ℝ)) hm_ne] at hrpow
    have hmul := (div_le_iff₀ hm_pos).mp hrpow
    linarith
  have hfin : ((fun n : ℕ => n.choose m) '' (Finset.Icc 1 U : Set ℕ)).Finite :=
    (Finset.Icc 1 U).finite_toSet.image _
  have hcard : (colValSet m X).ncard ≤ U := by
    calc (colValSet m X).ncard
        ≤ ((fun n : ℕ => n.choose m) '' (Finset.Icc 1 U : Set ℕ)).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (Finset.Icc 1 U : Set ℕ).ncard := Set.ncard_image_le (Finset.Icc 1 U).finite_toSet
      _ = U := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hU_nn : 0 ≤ (m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹) :=
    mul_nonneg hm_pos.le (Real.rpow_nonneg hX_nn _)
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hU_nn)

/-- Exact large-column tail bound: for `1 ≤ M` and `2 ≤ X`, the number of `2 ≤ t ≤ X` with a
left-half representation in some column `m ≥ M` is at most
`(log X / log 2)^2 * X ^ (1 / M)`. -/
theorem largeColTailSet_ncard_le {M X : ℕ} (hM : 1 ≤ M) (hX : 2 ≤ X) :
    ((largeColTailSet M X).ncard : ℝ) ≤
      (Real.log (X : ℝ) / Real.log 2) ^ 2 * (X : ℝ) ^ ((M : ℝ)⁻¹) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  set K : ℕ := ⌊Real.log (X : ℝ) / Real.log 2⌋₊
  have hsub : largeColTailSet M X ⊆ ⋃ m ∈ (Finset.Icc M K : Set ℕ), colValSet m X := by
    rintro t ⟨ht2, htX, n, m, hMm, h2m, hch⟩
    refine Set.mem_biUnion ?_ ⟨ht2, htX, n, h2m, hch⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨hMm, Nat.le_floor ?_⟩
    have hm_le := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog_le : Real.log (t : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast htX)
    exact hm_le.trans (div_le_div_of_nonneg_right hlog_le hlog2_pos.le)
  have hfinU : (⋃ m ∈ (Finset.Icc M K : Set ℕ), colValSet m X).Finite :=
    (Finset.Icc M K).finite_toSet.biUnion fun m _ => colValSet_finite m X
  have hncard : (largeColTailSet M X).ncard ≤ ∑ m ∈ Finset.Icc M K, (colValSet m X).ncard :=
    (Set.ncard_le_ncard hsub hfinU).trans
      (ncard_biUnion_finset_le (Finset.Icc M K) (fun m => colValSet m X)
        fun m _ => colValSet_finite m X)
  have hK_le : (K : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
    Nat.floor_le (div_nonneg hlogX_nn hlog2_pos.le)
  have hcast : ((largeColTailSet M X).ncard : ℝ) ≤
      ∑ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ) := by
    exact_mod_cast hncard
  have hterm : ∀ m ∈ Finset.Icc M K,
      ((colValSet m X).ncard : ℝ) ≤
        (Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := le_trans hM hm.1
    have hcol := colValSet_ncard_le (X := X) hm1
    have hm_le_log : (m : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
      (Nat.cast_le.mpr hm.2).trans hK_le
    have hinv_le : ((m : ℝ)⁻¹) ≤ ((M : ℝ)⁻¹) :=
      inv_anti₀ (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hm.1)
    have hrpow_le : (X : ℝ) ^ ((m : ℝ)⁻¹) ≤ (X : ℝ) ^ ((M : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hinv_le
    calc ((colValSet m X).ncard : ℝ) ≤ (m : ℝ) * (X : ℝ) ^ ((m : ℝ)⁻¹) := hcol
      _ ≤ (Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹) :=
          mul_le_mul hm_le_log hrpow_le (Real.rpow_nonneg (by linarith) _)
            (div_nonneg hlogX_nn hlog2_pos.le)
  have hsum_le : ∑ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ) ≤
      ((Finset.Icc M K).card : ℝ) *
        ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) := by
    calc ∑ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ)
        ≤ ∑ _m ∈ Finset.Icc M K,
            ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc M K).card : ℝ) *
            ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le_K : (Finset.Icc M K).card ≤ K := by
    rw [Nat.card_Icc]
    omega
  have hcard_le_log : ((Finset.Icc M K).card : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
    (Nat.cast_le.mpr hcard_le_K).trans hK_le
  have hrhs_nn : 0 ≤ (Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹) :=
    mul_nonneg (div_nonneg hlogX_nn hlog2_pos.le) (Real.rpow_nonneg (by linarith) _)
  calc ((largeColTailSet M X).ncard : ℝ)
      ≤ ∑ m ∈ Finset.Icc M K, ((colValSet m X).ncard : ℝ) := hcast
    _ ≤ ((Finset.Icc M K).card : ℝ) *
          ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) := hsum_le
    _ ≤ (Real.log (X : ℝ) / Real.log 2) *
          ((Real.log (X : ℝ) / Real.log 2) * (X : ℝ) ^ ((M : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right hcard_le_log hrhs_nn
    _ = (Real.log (X : ℝ) / Real.log 2) ^ 2 * (X : ℝ) ^ ((M : ℝ)⁻¹) := by ring

private lemma log_sq_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 ≤ C * x ^ ε := by
  have hε2 : 0 < ε / 2 := by linarith
  refine ⟨(2 / ε) ^ 2, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log (x ^ (ε / 2)) ≤ x ^ (ε / 2) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (ε / 2)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hx_pos _)] at h
    linarith
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ε)
    have hcancel : (2 / ε) * (ε / 2 * Real.log x) = Real.log x := by field_simp
    rwa [hcancel] at hmul
  have hsq : (Real.log x) ^ 2 ≤ ((2 / ε) * x ^ (ε / 2)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn h2 2
  rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 2)) 2, ← Real.rpow_mul hx_pos.le] at hsq
  have hexp : (ε / 2) * ((2 : ℕ) : ℝ) = ε := by norm_num
  rwa [hexp] at hsq

/-- Asymptotic large-column tail bound: for every `M ≥ 1` and `ε > 0`,
`#(largeColTailSet M X) = O(X ^ (1 / M + ε))`. -/
theorem largeColTailSet_isBigO (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => ((largeColTailSet M X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / (M : ℝ) + ε)) := by
  obtain ⟨C, hC_pos, hC⟩ := log_sq_le_const_mul_rpow hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / (Real.log 2) ^ 2, Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩⟩
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have htail := largeColTailSet_ncard_le hM hX
  have hlog_sq := hC (X : ℝ) hX_ge1
  have hrhs_nn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / (M : ℝ) + ε) := Real.rpow_nonneg hX_pos.le _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  calc ((largeColTailSet M X).ncard : ℝ)
      ≤ (Real.log (X : ℝ) / Real.log 2) ^ 2 * (X : ℝ) ^ ((M : ℝ)⁻¹) := htail
    _ = ((Real.log (X : ℝ)) ^ 2 / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
        rw [div_pow, inv_eq_one_div]
    _ ≤ ((C * (X : ℝ) ^ ε) / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
        gcongr
    _ = (C / (Real.log 2) ^ 2) * ((X : ℝ) ^ ((1 : ℝ) / (M : ℝ)) * (X : ℝ) ^ ε) := by ring
    _ = (C / (Real.log 2) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / (M : ℝ) + ε) := by
        rw [← Real.rpow_add hX_pos]

/-! ## Asymptotic Aggregation Helpers -/

private lemma isBigO_rpow_of_le {f : ℕ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : f =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ α)) :
    f =O[Filter.atTop] (fun X : ℕ => (X : ℝ) ^ β) := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  obtain ⟨C, hC⟩ := hf
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC
  refine ⟨max C 0, Filter.eventually_atTop.mpr ⟨max 1 X₀, fun X hX => ?_⟩⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (le_trans (le_max_left _ _) hX)
  have h1 := hX₀ X (le_trans (le_max_right _ _) hX)
  have hnn_a : 0 ≤ (X : ℝ) ^ α := Real.rpow_nonneg (by linarith) α
  have hnn_b : 0 ≤ (X : ℝ) ^ β := Real.rpow_nonneg (by linarith) β
  rw [Real.norm_of_nonneg hnn_a] at h1
  rw [Real.norm_of_nonneg hnn_b]
  have hrpow : (X : ℝ) ^ α ≤ (X : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hX1 hαβ
  calc ‖f X‖ ≤ C * (X : ℝ) ^ α := h1
    _ ≤ max C 0 * (X : ℝ) ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn_a
    _ ≤ max C 0 * (X : ℝ) ^ β := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)

private lemma isBigO_of_finite_pairCollision {a b : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hfin : (pairCollisionAll a b).Finite) :
    (fun X : ℕ => ((pairCollisionSet a b X).ncard : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ α) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((pairCollisionAll a b).ncard : ℝ), Filter.eventually_atTop.mpr ⟨1, fun X hX => ?_⟩⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ α := Real.one_le_rpow hX1 hα
  have hle : (pairCollisionSet a b X).ncard ≤ (pairCollisionAll a b).ncard :=
    Set.ncard_le_ncard (fun _ ht => ht.2.2) hfin
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc ((pairCollisionSet a b X).ncard : ℝ)
      ≤ ((pairCollisionAll a b).ncard : ℝ) := by exact_mod_cast hle
    _ = ((pairCollisionAll a b).ncard : ℝ) * 1 := (mul_one _).symm
    _ ≤ ((pairCollisionAll a b).ncard : ℝ) * (X : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)

private lemma isBigO_add_nonneg {f₁ f₂ g : ℕ → ℝ}
    (hf₁ : ∀ X, 0 ≤ f₁ X) (hf₂ : ∀ X, 0 ≤ f₂ X) (hg : ∀ X, 0 ≤ g X)
    (h₁ : f₁ =O[Filter.atTop] g) (h₂ : f₂ =O[Filter.atTop] g) :
    (fun X => f₁ X + f₂ X) =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff] at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hC₁
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp hC₂
  refine ⟨C₁ + C₂, Filter.eventually_atTop.mpr ⟨max X₁ X₂, fun X hX => ?_⟩⟩
  have b₁ := hX₁ X (le_trans (le_max_left _ _) hX)
  have b₂ := hX₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.norm_of_nonneg (hf₁ X), Real.norm_of_nonneg (hg X)] at b₁
  rw [Real.norm_of_nonneg (hf₂ X), Real.norm_of_nonneg (hg X)] at b₂
  rw [Real.norm_of_nonneg (add_nonneg (hf₁ X) (hf₂ X)), Real.norm_of_nonneg (hg X)]
  linarith

private lemma isBigO_finset_sum_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ℕ → ℝ)
    (hf : ∀ i ∈ s, ∀ X, 0 ≤ f i X) (hg : ∀ X, 0 ≤ g X)
    (hO : ∀ i ∈ s, f i =O[Filter.atTop] g) :
    (fun X => ∑ i ∈ s, f i X) =O[Filter.atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, Filter.eventually_atTop.mpr ⟨0, fun X _ => ?_⟩⟩
    simp only [Finset.sum_empty, norm_zero, zero_mul, le_refl]
  | @insert a s ha ih =>
    have hsum : (fun X => ∑ i ∈ insert a s, f i X) =
        fun X => f a X + ∑ i ∈ s, f i X := by
      ext X
      exact Finset.sum_insert ha
    rw [hsum]
    exact isBigO_add_nonneg (hf a (Finset.mem_insert_self a s))
      (fun X => Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi) X) hg
      (hO a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hO i (Finset.mem_insert_of_mem hi)))

private lemma isBigO_of_le_nonneg {f h g : ℕ → ℝ}
    (hf : ∀ X, 0 ≤ f X) (hh : ∀ X, 0 ≤ h X) (hg : ∀ X, 0 ≤ g X)
    (hle : ∀ X, f X ≤ h X) (hO : h =O[Filter.atTop] g) :
    f =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hC
  refine ⟨C, Filter.eventually_atTop.mpr ⟨X₀, fun X hX => ?_⟩⟩
  have hb := hX₀ X hX
  rw [Real.norm_of_nonneg (hh X), Real.norm_of_nonneg (hg X)] at hb
  rw [Real.norm_of_nonneg (hf X), Real.norm_of_nonneg (hg X)]
  exact (hle X).trans hb

/-! ## Pigeonhole Column Extraction -/

private lemma exists_two_cols_ge_two_of_five_le {t : ℕ} (ht : 2 ≤ t) (hN : 5 ≤ N t) :
    ∃ a b : ℕ, 2 ≤ a ∧ a < b ∧ t ∈ pairCollisionAll a b := by
  have hL : 3 ≤ (leftHalfSet t).ncard := by
    have := multiplicity_le_two_mul_leftHalf t ht
    omega
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 2 ≤ p.2}
  have hS₂_fin : S₂.Finite := (leftHalfSet_finite ht).subset fun _ hp => hp.1
  have hsub : leftHalfSet t ⊆ {(t, 1)} ∪ S₂ := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    have hm1 : 1 ≤ m := (solution_bounds ht hch).1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · left
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Set.mem_singleton _
    · right
      exact ⟨⟨hch, h2m⟩, hm2⟩
  have hS₂_gt1 : 1 < S₂.ncard := by
    have h1 := Set.ncard_le_ncard hsub ((Set.finite_singleton _).union hS₂_fin)
    have h2 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) S₂
    have h3 : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton _
    omega
  obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, h1, h2, hne⟩ := (Set.one_lt_ncard_iff hS₂_fin).mp hS₂_gt1
  rcases h1 with ⟨⟨hc1, h2m1⟩, hm1⟩
  rcases h2 with ⟨⟨hc2, h2m2⟩, hm2⟩
  dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2
  have hm_ne : m₁ ≠ m₂ := by
    rintro rfl
    exact hne (Prod.ext (choose_eq_imp_left_eq ht hc1 hc2) rfl)
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact ⟨m₁, m₂, hm1, hlt, n₁, n₂, h2m1, h2m2, hc1, hc2⟩
  · exact ⟨m₂, m₁, hm2, hgt, n₂, n₁, h2m2, h2m1, hc2, hc1⟩

private lemma exists_three_cols_ge_two_of_seven_le {t : ℕ} (ht : 2 ≤ t) (hN : 7 ≤ N t) :
    ∃ a b c : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧
      t ∈ pairCollisionAll a b ∧ t ∈ pairCollisionAll a c ∧ t ∈ pairCollisionAll b c := by
  have hL : 4 ≤ (leftHalfSet t).ncard := by
    have := multiplicity_le_two_mul_leftHalf t ht
    omega
  set S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | 2 ≤ p.2}
  have hS₂_fin : S₂.Finite := (leftHalfSet_finite ht).subset fun _ hp => hp.1
  have hsub : leftHalfSet t ⊆ {(t, 1)} ∪ S₂ := by
    rintro ⟨n, m⟩ ⟨hch, h2m⟩
    have hm1 : 1 ≤ m := (solution_bounds ht hch).1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · left
      rw [Nat.choose_one_right] at hch
      subst hch
      exact Set.mem_singleton _
    · right
      exact ⟨⟨hch, h2m⟩, hm2⟩
  have hS₂_gt2 : 2 < S₂.ncard := by
    have h1 := Set.ncard_le_ncard hsub ((Set.finite_singleton _).union hS₂_fin)
    have h2 := Set.ncard_union_le ({(t, 1)} : Set (ℕ × ℕ)) S₂
    have h3 : ({(t, 1)} : Set (ℕ × ℕ)).ncard = 1 := Set.ncard_singleton _
    omega
  obtain ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩, ⟨n₃, m₃⟩, h1, h2, h3, h12, h13, h23⟩ :=
    (Set.two_lt_ncard_iff hS₂_fin).mp hS₂_gt2
  rcases h1 with ⟨⟨hc1, h2m1⟩, hm1⟩
  rcases h2 with ⟨⟨hc2, h2m2⟩, hm2⟩
  rcases h3 with ⟨⟨hc3, h2m3⟩, hm3⟩
  dsimp only at hc1 h2m1 hm1 hc2 h2m2 hm2 hc3 h2m3 hm3
  have hm12 : m₁ ≠ m₂ := by
    rintro rfl; exact h12 (Prod.ext (choose_eq_imp_left_eq ht hc1 hc2) rfl)
  have hm13 : m₁ ≠ m₃ := by
    rintro rfl; exact h13 (Prod.ext (choose_eq_imp_left_eq ht hc1 hc3) rfl)
  have hm23 : m₂ ≠ m₃ := by
    rintro rfl; exact h23 (Prod.ext (choose_eq_imp_left_eq ht hc2 hc3) rfl)
  rcases lt_or_gt_of_ne hm12 with h12' | h21'
  · rcases lt_or_gt_of_ne hm23 with h23' | h32'
    · exact ⟨m₁, m₂, m₃, hm1, h12', h23', ⟨n₁, n₂, h2m1, h2m2, hc1, hc2⟩,
        ⟨n₁, n₃, h2m1, h2m3, hc1, hc3⟩, ⟨n₂, n₃, h2m2, h2m3, hc2, hc3⟩⟩
    · rcases lt_or_gt_of_ne hm13 with h13' | h31'
      · exact ⟨m₁, m₃, m₂, hm1, h13', h32', ⟨n₁, n₃, h2m1, h2m3, hc1, hc3⟩,
          ⟨n₁, n₂, h2m1, h2m2, hc1, hc2⟩, ⟨n₃, n₂, h2m3, h2m2, hc3, hc2⟩⟩
      · exact ⟨m₃, m₁, m₂, hm3, h31', h12', ⟨n₃, n₁, h2m3, h2m1, hc3, hc1⟩,
          ⟨n₃, n₂, h2m3, h2m2, hc3, hc2⟩, ⟨n₁, n₂, h2m1, h2m2, hc1, hc2⟩⟩
  · rcases lt_or_gt_of_ne hm13 with h13' | h31'
    · exact ⟨m₂, m₁, m₃, hm2, h21', h13', ⟨n₂, n₁, h2m2, h2m1, hc2, hc1⟩,
        ⟨n₂, n₃, h2m2, h2m3, hc2, hc3⟩, ⟨n₁, n₃, h2m1, h2m3, hc1, hc3⟩⟩
    · rcases lt_or_gt_of_ne hm23 with h23' | h32'
      · exact ⟨m₂, m₃, m₁, hm2, h23', h31', ⟨n₂, n₃, h2m2, h2m3, hc2, hc3⟩,
          ⟨n₂, n₁, h2m2, h2m1, hc2, hc1⟩, ⟨n₃, n₁, h2m3, h2m1, hc3, hc1⟩⟩
      · exact ⟨m₃, m₂, m₁, hm3, h32', h21', ⟨n₃, n₂, h2m3, h2m2, hc3, hc2⟩,
          ⟨n₃, n₁, h2m3, h2m1, hc3, hc1⟩, ⟨n₂, n₁, h2m2, h2m1, hc2, hc1⟩⟩

/-- Exact finite decomposition of `countMultiplicityGe 5 X` into the large-column tail `m ≥ M`
plus bounded pair collisions with `2 ≤ a < b < M`. -/
theorem countMultiplicityGe_five_le_tail_add_pairs (M X : ℕ) :
    countMultiplicityGe 5 X ≤
      (largeColTailSet M X).ncard +
        ∑ p ∈ ((Finset.range M ×ˢ Finset.range M).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2),
          (pairCollisionSet p.1 p.2 X).ncard := by
  set P : Finset (ℕ × ℕ) :=
    (Finset.range M ×ˢ Finset.range M).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2
  have hsub : multiplicityGeSet 5 X ⊆
      largeColTailSet M X ∪ ⋃ p ∈ (P : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X := by
    rintro t ⟨ht2, htX, hN⟩
    obtain ⟨a, b, ha, hab, n₁, n₂, h2a, h2b, hc1, hc2⟩ :=
      exists_two_cols_ge_two_of_five_le ht2 hN
    by_cases hbM : M ≤ b
    · exact Or.inl ⟨ht2, htX, n₂, b, hbM, h2b, hc2⟩
    · refine Or.inr (Set.mem_biUnion (x := (a, b)) ?_ ⟨ht2, htX, n₁, n₂, h2a, h2b, hc1, hc2⟩)
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, ha, hab⟩
  have hfinU : (largeColTailSet M X ∪
      ⋃ p ∈ (P : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X).Finite :=
    (largeColTailSet_finite M X).union
      (P.finite_toSet.biUnion fun p _ => pairCollisionSet_finite p.1 p.2 X)
  have h1 := Set.ncard_le_ncard hsub hfinU
  have h2 := Set.ncard_union_le (largeColTailSet M X)
    (⋃ p ∈ (P : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X)
  have h3 := ncard_biUnion_finset_le P (fun p => pairCollisionSet p.1 p.2 X)
    fun p _ => pairCollisionSet_finite p.1 p.2 X
  unfold countMultiplicityGe
  omega

/-! ## Conditional H6 Density Theorems (`X^(1/14+ε)`, `X^(1/35+ε)`, and `X^ε`) -/

private lemma fourteen_le_mul_of_not_solved {a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (h : (a, b) ∉ solvedPairs) : 14 ≤ a * b := by
  simp only [solvedPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or,
    not_and] at h
  rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | ha4
  · have hb3 : b ≠ 3 := h.1 rfl
    have hb4 : b ≠ 4 := h.2.1 rfl
    have hb5 : b ≠ 5 := h.2.2.1 rfl
    have hb6 : b ≠ 6 := h.2.2.2.1 rfl
    omega
  · have hb4 : b ≠ 4 := h.2.2.2.2.2.1 rfl
    omega
  · nlinarith

private lemma thirtyfive_le_mul_of_not_ellipticSolved {a b c : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (h1 : (a, b) ∉ ellipticSolvedPairs)
    (h2 : (a, c) ∉ ellipticSolvedPairs) : 35 ≤ b * c := by
  simp only [ellipticSolvedPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or,
    not_and] at h1 h2
  rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | rfl | ha5
  · have hb3 : b ≠ 3 := h1.1 rfl
    have hb4 : b ≠ 4 := h1.2.1 rfl
    have hb6 : b ≠ 6 := h1.2.2.1 rfl
    have hc6 : c ≠ 6 := h2.2.2.1 rfl
    rcases (by omega : b = 5 ∨ 7 ≤ b) with rfl | hb7
    · omega
    · nlinarith
  · have hb4 : b ≠ 4 := h1.2.2.2.2.1 rfl
    have hb6 : b ≠ 6 := h1.2.2.2.2.2.1 rfl
    have hc6 : c ≠ 6 := h2.2.2.2.2.2.1 rfl
    rcases (by omega : b = 5 ∨ 7 ≤ b) with rfl | hb7
    · omega
    · nlinarith
  · have hb6 : b ≠ 6 := h1.2.2.2.2.2.2.1 rfl
    have hc6 : c ≠ 6 := h2.2.2.2.2.2.2.1 rfl
    rcases (by omega : b = 5 ∨ 7 ≤ b) with rfl | hb7
    · omega
    · nlinarith
  · nlinarith

/-- Conditional H6 bound for `N(t) ≥ 5`: Bombieri–Pila pair bounds together with finiteness of
the nine solved pairs imply `countMultiplicityGe 5 X = O(X ^ (1 / 14 + ε))` for every `ε > 0`. -/
theorem countMultiplicityGe_five_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 5 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 14 + ε)) := by
  set P : Finset (ℕ × ℕ) :=
    (Finset.range 14 ×ˢ Finset.range 14).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2
  set g : ℕ → ℝ := fun X => (X : ℝ) ^ ((1 : ℝ) / 14 + ε)
  have hg_nn : ∀ X : ℕ, 0 ≤ g X := fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _
  have htail : (fun X : ℕ => ((largeColTailSet 14 X).ncard : ℝ)) =O[Filter.atTop] g := by
    simpa only [g, Nat.cast_ofNat] using largeColTailSet_isBigO 14 (by decide) ε hε
  have hpairs : (fun X : ℕ => ∑ p ∈ P, ((pairCollisionSet p.1 p.2 X).ncard : ℝ))
      =O[Filter.atTop] g := by
    refine isBigO_finset_sum_nonneg P (fun p X => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) g
      (fun _ _ _ => Nat.cast_nonneg _) hg_nn fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    by_cases hmem : p ∈ solvedPairs
    · exact isBigO_of_finite_pairCollision (by positivity) (hSP p hmem)
    · have hab14 : 14 ≤ p.1 * p.2 := fourteen_le_mul_of_not_solved hp'.1 hp'.2 hmem
      have hle : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + ε ≤ (1 : ℝ) / 14 + ε := by
        have hpos : (0 : ℝ) < (14 : ℝ) := by norm_num
        have hcast : (14 : ℝ) ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hab14
        have hdiv : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤ (1 : ℝ) / 14 :=
          one_div_le_one_div_of_le hpos hcast
        linarith
      exact isBigO_rpow_of_le hle (hBP p.1 p.2 hp'.1 hp'.2 ε hε)
  have hcomb := isBigO_add_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hg_nn htail hpairs
  refine isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    hg_nn (fun X => ?_) hcomb
  have hnat := countMultiplicityGe_five_le_tail_add_pairs 14 X
  exact_mod_cast hnat

/-- Conditional H6 bound for `N(t) ≥ 6`: Bombieri–Pila pair bounds together with finiteness of
the nine solved pairs imply `countMultiplicityGe 6 X = O(X ^ (1 / 14 + ε))` for every `ε > 0`. -/
theorem countMultiplicityGe_six_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 6 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 14 + ε)) :=
  isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _)
    (fun X => by exact_mod_cast countMultiplicityGe_antitone (by decide : 5 ≤ 6) X)
    (countMultiplicityGe_five_isBigO hBP hSP ε hε)

/-- Conditional H6 bound for `N(t) ≥ 7` using only the eight elliptic solved pairs
(independent of the genus-2 pair `(2, 5)`):
`countMultiplicityGe 7 X = O(X ^ (1 / 35 + ε))` for every `ε > 0`. -/
theorem countMultiplicityGe_seven_isBigO_of_elliptic
    (hBP : BombieriPilaPairBound) (hES : EllipticSolvedPairsFinite)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 7 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 35 + ε)) := by
  set U : Finset (ℕ × ℕ) :=
    (Finset.range 35 ×ˢ Finset.range 35).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2 ∧ 35 ≤ p.1 * p.2
  set g : ℕ → ℝ := fun X => (X : ℝ) ^ ((1 : ℝ) / 35 + ε)
  have hg_nn : ∀ X : ℕ, 0 ≤ g X := fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hsub : ∀ X : ℕ, multiplicityGeSet 7 X ⊆
      largeColTailSet 35 X ∪
        (⋃ p ∈ (ellipticSolvedPairs : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X) ∪
        (⋃ p ∈ (U : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X) := by
    intro X t ⟨ht2, htX, hN⟩
    obtain ⟨a, b, c, ha, hab, hbc, htab, htac, htbc⟩ :=
      exists_three_cols_ge_two_of_seven_le ht2 hN
    by_cases hc35 : 35 ≤ c
    · obtain ⟨_, n₃, _, h2c, _, hc3⟩ := htbc
      exact Or.inl (Or.inl ⟨ht2, htX, n₃, c, hc35, h2c, hc3⟩)
    · by_cases h1 : (a, b) ∈ ellipticSolvedPairs
      · exact Or.inl (Or.inr (Set.mem_biUnion h1 ⟨ht2, htX, htab⟩))
      · by_cases h2 : (a, c) ∈ ellipticSolvedPairs
        · exact Or.inl (Or.inr (Set.mem_biUnion h2 ⟨ht2, htX, htac⟩))
        · have h35 : 35 ≤ b * c := thirtyfive_le_mul_of_not_ellipticSolved ha hab hbc h1 h2
          refine Or.inr (Set.mem_biUnion (x := (b, c)) ?_ ⟨ht2, htX, htbc⟩)
          simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, by omega, hbc, h35⟩
  have hle_nat : ∀ X : ℕ, countMultiplicityGe 7 X ≤
      (largeColTailSet 35 X).ncard +
        (∑ p ∈ ellipticSolvedPairs, (pairCollisionSet p.1 p.2 X).ncard) +
        (∑ p ∈ U, (pairCollisionSet p.1 p.2 X).ncard) := by
    intro X
    have hfinE : (⋃ p ∈ (ellipticSolvedPairs : Set (ℕ × ℕ)),
        pairCollisionSet p.1 p.2 X).Finite :=
      ellipticSolvedPairs.finite_toSet.biUnion fun p _ => pairCollisionSet_finite p.1 p.2 X
    have hfinU : (⋃ p ∈ (U : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X).Finite :=
      U.finite_toSet.biUnion fun p _ => pairCollisionSet_finite p.1 p.2 X
    have h1 := Set.ncard_le_ncard (hsub X)
      (((largeColTailSet_finite 35 X).union hfinE).union hfinU)
    have h2 := Set.ncard_union_le
      (largeColTailSet 35 X ∪ ⋃ p ∈ (ellipticSolvedPairs : Set (ℕ × ℕ)),
        pairCollisionSet p.1 p.2 X)
      (⋃ p ∈ (U : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X)
    have h3 := Set.ncard_union_le (largeColTailSet 35 X)
      (⋃ p ∈ (ellipticSolvedPairs : Set (ℕ × ℕ)), pairCollisionSet p.1 p.2 X)
    have h4 := ncard_biUnion_finset_le ellipticSolvedPairs
      (fun p => pairCollisionSet p.1 p.2 X) fun p _ => pairCollisionSet_finite p.1 p.2 X
    have h5 := ncard_biUnion_finset_le U
      (fun p => pairCollisionSet p.1 p.2 X) fun p _ => pairCollisionSet_finite p.1 p.2 X
    unfold countMultiplicityGe
    omega
  have htail : (fun X : ℕ => ((largeColTailSet 35 X).ncard : ℝ)) =O[Filter.atTop] g := by
    simpa only [g, Nat.cast_ofNat] using largeColTailSet_isBigO 35 (by decide) ε hε
  have hE_O : (fun X : ℕ => ∑ p ∈ ellipticSolvedPairs, ((pairCollisionSet p.1 p.2 X).ncard : ℝ))
      =O[Filter.atTop] g :=
    isBigO_finset_sum_nonneg ellipticSolvedPairs
      (fun p X => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) g
      (fun _ _ _ => Nat.cast_nonneg _) hg_nn
      fun p hp => isBigO_of_finite_pairCollision (by positivity) (hES p hp)
  have hU_O : (fun X : ℕ => ∑ p ∈ U, ((pairCollisionSet p.1 p.2 X).ncard : ℝ))
      =O[Filter.atTop] g := by
    refine isBigO_finset_sum_nonneg U (fun p X => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) g
      (fun _ _ _ => Nat.cast_nonneg _) hg_nn fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hle : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + ε ≤ (1 : ℝ) / 35 + ε := by
      have hdiv : (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ≤ (1 : ℝ) / 35 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp'.2.2)
      linarith
    exact isBigO_rpow_of_le hle (hBP p.1 p.2 hp'.1 hp'.2.1 ε hε)
  have hcomb1 := isBigO_add_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hg_nn htail hE_O
  have hcomb2 := isBigO_add_nonneg
    (fun _ => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hg_nn hcomb1 hU_O
  refine isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => add_nonneg
      (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    hg_nn (fun X => ?_) hcomb2
  exact_mod_cast hle_nat X

/-- Conditional H6 bound for `N(t) ≥ 8`: Bombieri–Pila pair bounds together with finiteness of
the nine solved pairs imply `countMultiplicityGe 8 X = O(X ^ (1 / 35 + ε))` for every `ε > 0`. -/
theorem countMultiplicityGe_eight_isBigO
    (hBP : BombieriPilaPairBound) (hSP : SolvedPairsFinite)
    (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 8 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 35 + ε)) :=
  isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _)
    (fun X => by exact_mod_cast countMultiplicityGe_antitone (by decide : 7 ≤ 8) X)
    (countMultiplicityGe_seven_isBigO_of_elliptic hBP
      (ellipticSolvedPairsFinite_of_solvedPairsFinite hSP) ε hε)

/-- Unconditional reduction from `PairwiseFiniteness` for `N(t) ≥ 5`:
`PairwiseFiniteness → ∀ ε > 0, countMultiplicityGe 5 X = O(X ^ ε)`. -/
theorem countMultiplicityGe_five_isBigO_of_pairwiseFiniteness
    (hPF : PairwiseFiniteness) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 5 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ε) := by
  set M : ℕ := ⌈(ε / 2)⁻¹⌉₊ + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_le : (1 : ℝ) / (M : ℝ) + ε / 2 ≤ ε := by
    have hε2 : 0 < ε / 2 := by linarith
    have hM_ge : (ε / 2)⁻¹ ≤ (M : ℝ) := by
      have hceil : ⌈(ε / 2)⁻¹⌉₊ ≤ M := by dsimp only [M]; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hinv : (1 : ℝ) / (M : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM1)]
      have hmul := mul_le_mul_of_nonneg_left hM_ge hε2.le
      rw [mul_inv_cancel₀ hε2.ne'] at hmul
      linarith
    linarith
  set P : Finset (ℕ × ℕ) :=
    (Finset.range M ×ˢ Finset.range M).filter fun p => 2 ≤ p.1 ∧ p.1 < p.2
  set g : ℕ → ℝ := fun X => (X : ℝ) ^ ε
  have hg_nn : ∀ X : ℕ, 0 ≤ g X := fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _
  have htail : (fun X : ℕ => ((largeColTailSet M X).ncard : ℝ)) =O[Filter.atTop] g :=
    isBigO_rpow_of_le hM_le (largeColTailSet_isBigO M hM1 (ε / 2) (by linarith))
  have hpairs : (fun X : ℕ => ∑ p ∈ P, ((pairCollisionSet p.1 p.2 X).ncard : ℝ))
      =O[Filter.atTop] g := by
    refine isBigO_finset_sum_nonneg P (fun p X => ((pairCollisionSet p.1 p.2 X).ncard : ℝ)) g
      (fun _ _ _ => Nat.cast_nonneg _) hg_nn fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    exact isBigO_of_finite_pairCollision hε.le (hPF p.1 p.2 hp'.1 hp'.2)
  have hcomb := isBigO_add_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hg_nn htail hpairs
  refine isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _)
    (fun _ => add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    hg_nn (fun X => ?_) hcomb
  exact_mod_cast countMultiplicityGe_five_le_tail_add_pairs M X

/-- Unconditional reduction from `PairwiseFiniteness` for `N(t) ≥ 6`:
`PairwiseFiniteness → ∀ ε > 0, countMultiplicityGe 6 X = O(X ^ ε)`. -/
theorem countMultiplicityGe_six_isBigO_of_pairwiseFiniteness
    (hPF : PairwiseFiniteness) (ε : ℝ) (hε : 0 < ε) :
    (fun X : ℕ => (countMultiplicityGe 6 X : ℝ)) =O[Filter.atTop]
      (fun X : ℕ => (X : ℝ) ^ ε) :=
  isBigO_of_le_nonneg (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    (fun X => Real.rpow_nonneg (Nat.cast_nonneg X) _)
    (fun X => by exact_mod_cast countMultiplicityGe_antitone (by decide : 5 ≤ 6) X)
    (countMultiplicityGe_five_isBigO_of_pairwiseFiniteness hPF ε hε)

end SingmastersConjecture
