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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Bertrand
public import SingmastersConjecture.Statements

/-!
# Vinogradov's Mean Value Theorem via Linnik–Karatsuba `p`-adic Induction

This module proves an explicit, unconditional form of Vinogradov's Mean Value Theorem
(`vinogradov_mvt`), following the elementary `p`-adic congruence method of Linnik and Karatsuba
(Iwaniec–Kowalski, *Analytic Number Theory*, §8.5, Theorem 8.23).

All Fourier orthogonality identities are carried out over finite cyclic groups `(Fin N)^k`,
avoiding measure-theoretic integration entirely.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace SingmastersConjecture.Prerequisites

/-! ## Section 1: Power-Mean Inequalities and Vinogradov Mean Value Counts -/

/-- Weighted power-mean inequality:
`(∑ i ∈ I, w i * a i)^n ≤ (∑ i ∈ I, w i)^(n - 1) * ∑ i ∈ I, w i * (a i)^n`. -/
lemma pow_sum_mul_le_sum_pow_mul_sum_pow {ι : Type*} (I : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, 0 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ I, w i * a i) ^ n ≤ (∑ i ∈ I, w i) ^ (n - 1) * ∑ i ∈ I, w i * (a i) ^ n := by
  by_cases hW : ∑ i ∈ I, w i = 0
  · have hw0 : ∀ i ∈ I, w i = 0 := fun i hi =>
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW i hi
    have h1 : ∑ i ∈ I, w i * a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
    have h2 : ∑ i ∈ I, w i * (a i) ^ n = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hw0 i hi, zero_mul]
    rw [h1, h2, zero_pow (by omega), mul_zero]
  · have hW_pos : 0 < ∑ i ∈ I, w i := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW)
    set W := ∑ i ∈ I, w i
    have hmean := Real.pow_arith_mean_le_arith_mean_pow I (fun i => w i / W) a
      (fun i hi => div_nonneg (hw i hi) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_pos.ne']) ha n
    have hmul := mul_le_mul_of_nonneg_left hmean (pow_nonneg hW_pos.le n)
    have hlhs : W ^ n * (∑ i ∈ I, w i / W * a i) ^ n = (∑ i ∈ I, w i * a i) ^ n := by
      rw [← mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hW_pos.ne']
    have hrhs : W ^ n * ∑ i ∈ I, w i / W * (a i) ^ n =
        W ^ (n - 1) * ∑ i ∈ I, w i * (a i) ^ n := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : W ^ n = W ^ (n - 1) * W := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]
      field_simp [hW_pos.ne']
    rwa [hlhs, hrhs] at hmul

/-- Uniform power-mean inequality `(∑ i ∈ I, a i)^n ≤ I.card^(n - 1) * ∑ i ∈ I, (a i)^n`. -/
lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ I, a i) ^ n ≤ (I.card : ℝ) ^ (n - 1) * ∑ i ∈ I, (a i) ^ n := by
  have h := pow_sum_mul_le_sum_pow_mul_sum_pow I (fun _ => (1 : ℝ)) a
    (fun _ _ => zero_le_one) ha hn
  simpa using h

lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (I : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ I, a i) ^ 2 ≤ I.card * ∑ i ∈ I, (a i) ^ 2 := by
  have h := pow_sum_le_card_mul_sum_pow I (fun i => (a i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (n := 2) (by omega)
  norm_num at h
  exact_mod_cast h

/-- The tuple of first `k` power sums `(∑ i, x_i^1, ..., ∑ i, x_i^k)` of `x : Fin s → ℤ`. -/
def powTuple (k : ℕ) {s : ℕ} (x : Fin s → ℤ) : Fin k → ℤ :=
  fun j => ∑ i : Fin s, (x i) ^ (j.val + 1)

/-- The integer box `{0, 1, ..., Y - 1}^s ⊆ (Fin s → ℤ)`. -/
def boxSet (s Y : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Ico (0 : ℤ) (Y : ℤ))

/-- Number of `x ∈ A` having power-sum tuple `h`. -/
def repCount {s : ℕ} (A : Finset (Fin s → ℤ)) (k : ℕ) (h : Fin k → ℤ) : ℕ :=
  (A.filter fun x => powTuple k x = h).card

/-- Number of pairs `(x, y) ∈ A × A` with equal first `k` power sums. -/
def JSet {s : ℕ} (A : Finset (Fin s → ℤ)) (k : ℕ) : ℕ :=
  ((A ×ˢ A).filter fun p => powTuple k p.1 = powTuple k p.2).card

/-- Vinogradov's mean value count `J_{s, k}(Y)` on `{0, ..., Y - 1}^s`. -/
def J (s k Y : ℕ) : ℕ := JSet (boxSet s Y) k

lemma mem_boxSet {s Y : ℕ} {x : Fin s → ℤ} :
    x ∈ boxSet s Y ↔ ∀ i : Fin s, 0 ≤ x i ∧ x i < (Y : ℤ) := by
  simp [boxSet]

lemma card_boxSet (s Y : ℕ) : (boxSet s Y).card = Y ^ s := by
  simp [boxSet, Fintype.card_piFinset]

lemma JSet_mono {s k : ℕ} {A B : Finset (Fin s → ℤ)} (hAB : A ⊆ B) :
    JSet A k ≤ JSet B k := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hAB hp.1.1, hAB hp.1.2⟩, hp.2⟩

lemma JSet_le_card_sq {s k : ℕ} (A : Finset (Fin s → ℤ)) :
    JSet A k ≤ A.card ^ 2 := by
  calc
    JSet A k ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
    _ = A.card * A.card := Finset.card_product A A
    _ = A.card ^ 2 := by ring

lemma J_le_pow (s k Y : ℕ) : J s k Y ≤ Y ^ (2 * s) := by
  calc
    J s k Y ≤ (boxSet s Y).card ^ 2 := JSet_le_card_sq _
    _ = (Y ^ s) ^ 2 := by rw [card_boxSet]
    _ = Y ^ (2 * s) := by rw [← pow_mul, mul_comm]

lemma JSet_eq_sum_repCount_sq {s k : ℕ} (A : Finset (Fin s → ℤ))
    {H : Finset (Fin k → ℤ)} (hH : A.image (powTuple k) ⊆ H) :
    JSet A k = ∑ h ∈ H, (repCount A k h) ^ 2 := by
  have heq :
      ((A ×ˢ A).filter fun p => powTuple k p.1 = powTuple k p.2) =
        H.biUnion fun h =>
          (A ×ˢ A).filter fun p => powTuple k p.1 = h ∧ powTuple k p.2 = h := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, h12⟩
      exact ⟨powTuple k p.1, hH (Finset.mem_image_of_mem _ hp1), ⟨hp1, hp2⟩, rfl, h12.symm⟩
    · rintro ⟨h, _, hp, h1, h2⟩
      exact ⟨hp, h1.trans h2.symm⟩
  have hdisj : Set.PairwiseDisjoint (H : Set (Fin k → ℤ))
      (fun h => (A ×ˢ A).filter fun p => powTuple k p.1 = h ∧ powTuple k p.2 = h) := by
    intro h₁ _ h₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.1.symm.trans hp2.2.1)
  unfold JSet
  rw [heq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hprod :
      ((A ×ˢ A).filter fun p => powTuple k p.1 = h ∧ powTuple k p.2 = h) =
        (A.filter fun x => powTuple k x = h) ×ˢ (A.filter fun x => powTuple k x = h) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod, Finset.card_product, sq, repCount]

/-- Shifted power-sum correlation bound via `2ab ≤ a^2 + b^2`: the number of pairs
`(x, y) ∈ A × A` with `powTuple k x - powTuple k y = d` is at most `JSet A k`. -/
lemma diffCount_le_JSet {s k : ℕ} (A : Finset (Fin s → ℤ)) (d : Fin k → ℤ) :
    ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card ≤ JSet A k := by
  let H₀ := A.image (powTuple k)
  let H := H₀ ∪ H₀.image (fun h => h - d)
  have hH₀ : H₀ ⊆ H := Finset.subset_union_left
  have heq :
      ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d) =
        H.biUnion fun h =>
          (A.filter fun x => powTuple k x = h + d) ×ˢ
            (A.filter fun y => powTuple k y = h) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hsub⟩
      refine ⟨powTuple k p.2, hH₀ (Finset.mem_image_of_mem _ hp2), ⟨hp1, ?_⟩, ⟨hp2, rfl⟩⟩
      ext j
      have hj := congr_fun hsub j
      simp only [Pi.sub_apply] at hj
      simp only [Pi.add_apply]
      linarith
    · rintro ⟨h, _, ⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
      refine ⟨⟨hp1, hp2⟩, ?_⟩
      ext j
      have hj1 := congr_fun h1 j
      have hj2 := congr_fun h2 j
      simp only [Pi.add_apply] at hj1
      simp only [Pi.sub_apply]
      linarith
  have hdisj : Set.PairwiseDisjoint (H : Set (Fin k → ℤ))
      (fun h => (A.filter fun x => powTuple k x = h + d) ×ˢ
        (A.filter fun y => powTuple k y = h)) := by
    intro h₁ _ h₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.2.symm.trans hp2.2.2)
  have hcount :
      ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card =
        ∑ h ∈ H, repCount A k (h + d) * repCount A k h := by
    conv_lhs => rw [heq]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.card_product, repCount, repCount]
  have hshift_sum : ∑ h ∈ H, (repCount A k (h + d)) ^ 2 = JSet A k := by
    have hH' : H₀ ⊆ H.image (fun h => h + d) := by
      intro u hu
      refine Finset.mem_image.mpr
        ⟨u - d, Finset.subset_union_right (Finset.mem_image_of_mem _ hu), ?_⟩
      ext j
      simp
    rw [JSet_eq_sum_repCount_sq A hH', Finset.sum_image]
    intro a _ b _ hab
    ext j
    have hj := congr_fun hab j
    simp only [Pi.add_apply] at hj
    linarith
  have h2 :
      2 * ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card ≤
        2 * JSet A k := by
    rw [hcount, Finset.mul_sum]
    calc
      ∑ h ∈ H, 2 * (repCount A k (h + d) * repCount A k h)
          ≤ ∑ h ∈ H, ((repCount A k (h + d)) ^ 2 + (repCount A k h) ^ 2) := by
            refine Finset.sum_le_sum fun h _ => ?_
            zify
            nlinarith [sq_nonneg ((repCount A k (h + d) : ℤ) - (repCount A k h : ℤ))]
      _ = ∑ h ∈ H, (repCount A k (h + d)) ^ 2 + ∑ h ∈ H, (repCount A k h) ^ 2 :=
            Finset.sum_add_distrib
      _ = JSet A k + JSet A k := by rw [hshift_sum, ← JSet_eq_sum_repCount_sq A hH₀]
      _ = 2 * JSet A k := by ring
  omega

/-- Cauchy–Schwarz bound for a finite union of subsets. -/
lemma JSet_biUnion_le {ι : Type*} {s k : ℕ} (I : Finset ι)
    (f : ι → Finset (Fin s → ℤ)) :
    JSet (I.biUnion f) k ≤ I.card * ∑ i ∈ I, JSet (f i) k := by
  let H := (I.biUnion f).image (powTuple k)
  rw [JSet_eq_sum_repCount_sq (I.biUnion f) subset_rfl]
  have hsub : ∀ i ∈ I, (f i).image (powTuple k) ⊆ H := fun i hi =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem f hi)
  have hrep : ∀ h ∈ H, repCount (I.biUnion f) k h ≤ ∑ i ∈ I, repCount (f i) k h := by
    intro h _
    unfold repCount
    calc
      ((I.biUnion f).filter fun x => powTuple k x = h).card
          = (I.biUnion fun i => (f i).filter fun x => powTuple k x = h).card := by
            congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_biUnion]
            exact ⟨fun ⟨⟨a, ha, hfa⟩, hEq⟩ => ⟨a, ha, hfa, hEq⟩,
              fun ⟨a, ha, hfa, hEq⟩ => ⟨⟨a, ha, hfa⟩, hEq⟩⟩
      _ ≤ ∑ i ∈ I, ((f i).filter fun x => powTuple k x = h).card := Finset.card_biUnion_le
  calc
    ∑ h ∈ H, (repCount (I.biUnion f) k h) ^ 2
        ≤ ∑ h ∈ H, (∑ i ∈ I, repCount (f i) k h) ^ 2 :=
          Finset.sum_le_sum fun h hh => Nat.pow_le_pow_left (hrep h hh) 2
    _ ≤ ∑ h ∈ H, I.card * ∑ i ∈ I, (repCount (f i) k h) ^ 2 :=
          Finset.sum_le_sum fun h _ => sq_sum_le_card_mul_sum_sq_nat I (fun i => repCount (f i) k h)
    _ = I.card * ∑ h ∈ H, ∑ i ∈ I, (repCount (f i) k h) ^ 2 := by rw [← Finset.mul_sum]
    _ = I.card * ∑ i ∈ I, ∑ h ∈ H, (repCount (f i) k h) ^ 2 := by rw [Finset.sum_comm]
    _ = I.card * ∑ i ∈ I, JSet (f i) k := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [JSet_eq_sum_repCount_sq (f i) (hsub i hi)]

lemma JSet_union_le {s k : ℕ} (A B : Finset (Fin s → ℤ)) :
    JSet (A ∪ B) k ≤ 2 * JSet A k + 2 * JSet B k := by
  let f : Bool → Finset (Fin s → ℤ) := fun b => if b then A else B
  have hu : A ∪ B = (Finset.univ : Finset Bool).biUnion f := by
    ext x
    simp [f]
  rw [hu]
  have h := JSet_biUnion_le (k := k) (Finset.univ : Finset Bool) f
  have hsum : ∑ b : Bool, JSet (f b) k = JSet A k + JSet B k := by
    rw [Fintype.sum_bool]
    simp [f]
  rw [Finset.card_univ, Fintype.card_bool, hsum] at h
  omega

/-- Translation invariance of power-sum tuples. -/
lemma powTuple_shift_eq {k s : ℕ} {x y : Fin s → ℤ} (c : ℤ)
    (h : powTuple k x = powTuple k y) :
    powTuple k (fun i => x i + c) = powTuple k (fun i => y i + c) := by
  ext j
  simp only [powTuple]
  have hexp : ∀ z : Fin s → ℤ,
      ∑ i : Fin s, (z i + c) ^ (j.val + 1) =
        ∑ m ∈ Finset.range (j.val + 2),
          c ^ (j.val + 1 - m) * ((j.val + 1).choose m : ℤ) * ∑ i : Fin s, (z i) ^ m := by
    intro z
    calc
      ∑ i : Fin s, (z i + c) ^ (j.val + 1)
          = ∑ i : Fin s, ∑ m ∈ Finset.range (j.val + 2),
              (z i) ^ m * c ^ (j.val + 1 - m) * ((j.val + 1).choose m : ℤ) := by
            refine Finset.sum_congr rfl fun i _ => add_pow (z i) c (j.val + 1)
      _ = ∑ m ∈ Finset.range (j.val + 2), ∑ i : Fin s,
              c ^ (j.val + 1 - m) * ((j.val + 1).choose m : ℤ) * (z i) ^ m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ m ∈ Finset.range (j.val + 2),
              c ^ (j.val + 1 - m) * ((j.val + 1).choose m : ℤ) * ∑ i : Fin s, (z i) ^ m := by
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  rw [hexp x, hexp y]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  rcases m with _ | m'
  · simp
  · have hm' : m' < k := by
      have := Finset.mem_range.mp hm
      omega
    exact congr_fun h ⟨m', hm'⟩

lemma powTuple_shift_eq_iff {k s : ℕ} {x y : Fin s → ℤ} (c : ℤ) :
    powTuple k (fun i => x i + c) = powTuple k (fun i => y i + c) ↔
      powTuple k x = powTuple k y := by
  constructor
  · intro h
    have h' := powTuple_shift_eq (-c) h
    simpa [add_neg_cancel_right] using h'
  · exact powTuple_shift_eq c

lemma JSet_image_shift {s k : ℕ} (A : Finset (Fin s → ℤ)) (c : ℤ) :
    JSet (A.image fun x i => x i + c) k = JSet A k := by
  unfold JSet
  refine Finset.card_bij (fun p _ => (fun i => p.1 i - c, fun i => p.2 i - c)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp.1.1 with ⟨x, hx, hx1⟩
    rcases hp.1.2 with ⟨y, hy, hy2⟩
    have hxy : powTuple k x = powTuple k y :=
      (powTuple_shift_eq_iff c).mp (by rw [hx1, hy2]; exact hp.2)
    have h1 : (fun i => p.1 i - c) = x := by ext i; rw [← hx1]; ring
    have h2 : (fun i => p.2 i - c) = y := by ext i; rw [← hy2]; ring
    rw [h1, h2]
    exact ⟨⟨hx, hy⟩, hxy⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext i
    · have := congr_fun heq.1 i; linarith
    · have := congr_fun heq.2 i; linarith
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(fun i => p.1 i + c, fun i => p.2 i + c), ?_, by ext i <;> simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, (powTuple_shift_eq_iff c).mpr hp.2⟩

lemma powTuple_mul_eq_iff {k s : ℕ} {x y : Fin s → ℤ} {p : ℤ} (hp : p ≠ 0) :
    powTuple k (fun i => p * x i) = powTuple k (fun i => p * y i) ↔
      powTuple k x = powTuple k y := by
  constructor
  · intro h
    ext j
    have hj := congr_fun h j
    simp only [powTuple, mul_pow, ← Finset.mul_sum] at hj
    exact mul_left_cancel₀ (pow_ne_zero (j.val + 1) hp) hj
  · intro h
    ext j
    simp only [powTuple, mul_pow, ← Finset.mul_sum]
    congr 1
    exact congr_fun h j

lemma JSet_image_mul {s k : ℕ} (A : Finset (Fin s → ℤ)) {p : ℤ} (hp : p ≠ 0) :
    JSet (A.image fun x i => p * x i) k = JSet A k := by
  unfold JSet
  refine Finset.card_bij (fun p' _ => (fun i => p'.1 i / p, fun i => p'.2 i / p)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    rcases hq.1.1 with ⟨x, hx, hx1⟩
    rcases hq.1.2 with ⟨y, hy, hy2⟩
    have hxy : powTuple k x = powTuple k y :=
      (powTuple_mul_eq_iff hp).mp (by rw [hx1, hy2]; exact hq.2)
    have h1 : (fun i => q.1 i / p) = x := by
      ext i; rw [← hx1]; exact Int.mul_ediv_cancel_left _ hp
    have h2 : (fun i => q.2 i / p) = y := by
      ext i; rw [← hy2]; exact Int.mul_ediv_cancel_left _ hp
    rw [h1, h2]
    exact ⟨⟨hx, hy⟩, hxy⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq₁ hq₂
    rcases hq₁.1.1 with ⟨x₁, _, hx₁⟩
    rcases hq₁.1.2 with ⟨y₁, _, hy₁⟩
    rcases hq₂.1.1 with ⟨x₂, _, hx₂⟩
    rcases hq₂.1.2 with ⟨y₂, _, hy₂⟩
    simp only [Prod.mk.injEq] at heq
    ext i
    · have hi := congr_fun heq.1 i
      rw [← hx₁, ← hx₂] at hi ⊢
      dsimp only at hi ⊢
      rw [Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp] at hi
      rw [hi]
    · have hi := congr_fun heq.2 i
      rw [← hy₁, ← hy₂] at hi ⊢
      dsimp only at hi ⊢
      rw [Int.mul_ediv_cancel_left _ hp, Int.mul_ediv_cancel_left _ hp] at hi
      rw [hi]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(fun i => p * q.1 i, fun i => p * q.2 i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, (powTuple_mul_eq_iff hp).mpr hq.2⟩
    · ext i <;> exact Int.mul_ediv_cancel_left _ hp

lemma powTuple_comp_equiv {k s : ℕ} (σ : Fin s ≃ Fin s) (x : Fin s → ℤ) :
    powTuple k (x ∘ σ) = powTuple k x := by
  ext j
  simp only [powTuple, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => (x i) ^ (j.val + 1))

lemma JSet_image_comp_equiv {s k : ℕ} (A : Finset (Fin s → ℤ)) (σ : Fin s ≃ Fin s) :
    JSet (A.image fun x => x ∘ σ) k = JSet A k := by
  unfold JSet
  refine Finset.card_bij (fun q _ => (q.1 ∘ σ.symm, q.2 ∘ σ.symm)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    rcases hq.1.1 with ⟨x, hx, hx1⟩
    rcases hq.1.2 with ⟨y, hy, hy2⟩
    have hxy : powTuple k x = powTuple k y := by
      have h' := hq.2
      rw [← hx1, ← hy2, powTuple_comp_equiv, powTuple_comp_equiv] at h'
      exact h'
    have h1 : q.1 ∘ σ.symm = x := by ext i; rw [← hx1]; simp
    have h2 : q.2 ∘ σ.symm = y := by ext i; rw [← hy2]; simp
    rw [h1, h2]
    exact ⟨⟨hx, hy⟩, hxy⟩
  · intro q₁ _ q₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext i
    · have := congr_fun heq.1 (σ i); simpa using this
    · have := congr_fun heq.2 (σ i); simpa using this
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.1 ∘ σ, q.2 ∘ σ), ?_, by ext i <;> simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, by simpa [powTuple_comp_equiv] using hq.2⟩

/-! ## Section 2: Finite Discrete Fourier Orthogonality on `(Fin N)^k` -/

lemma eChar_eq_one_iff (x : ℝ) : eChar x = 1 ↔ ∃ m : ℤ, x = m := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
    have hmul : (2 * Real.pi * Complex.I) * (x : ℂ) = (2 * Real.pi * Complex.I) * (m : ℂ) := by
      rw [hm]; ring
    have hcx : (x : ℂ) = (m : ℂ) := mul_left_cancel₀ hpi hmul
    exact Complex.ofReal_inj.mp (by simpa using hcx)
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

lemma sum_eChar_div_nat {N : ℕ} (hN : 0 < N) (a : ℤ) (ha : |a| < N) :
    (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) =
      if a = 0 then (N : ℂ) else 0 := by
  by_cases h0 : a = 0
  · subst h0
    simp
  · rw [if_neg h0]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    have hne : eChar ((a : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      rw [eChar_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hmul : (a : ℝ) = (m : ℝ) * (N : ℝ) := (div_eq_iff hN0).mp hm
      have hint : a = m * (N : ℤ) := by exact_mod_cast hmul
      have hm0 : m ≠ 0 := by
        intro hm0
        subst hm0
        rw [zero_mul] at hint
        exact h0 hint
      have habs : (N : ℤ) ≤ |a| := by
        rw [hint, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        nlinarith
      omega
    have hgeom :
        (eChar ((a : ℝ) / (N : ℝ)) - 1) *
          (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) = 0 := by
      have hterm : ∀ t : Fin N,
          eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ)) = (eChar ((a : ℝ) / (N : ℝ))) ^ t.val := by
        intro t
        induction t.val with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← ih, ← eChar_add]
          congr 1
          push_cast
          ring
      have hsum :
          (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) =
            ∑ n ∈ Finset.range N, (eChar ((a : ℝ) / (N : ℝ))) ^ n := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ => hterm t
      rw [hsum, mul_comm, geom_sum_mul]
      have hpow : (eChar ((a : ℝ) / (N : ℝ))) ^ N = eChar (a : ℝ) := by
        have hstep : ∀ n : ℕ,
            (eChar ((a : ℝ) / (N : ℝ))) ^ n = eChar ((a : ℝ) * n / N) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ih, ← eChar_add]
            congr 1; push_cast; ring
        rw [hstep N, mul_div_cancel_right₀ _ hN0]
      rw [hpow, eChar_int, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

lemma sum_eChar_dot_div_nat {N k : ℕ} (hN : 0 < N) (v : Fin k → ℤ)
    (hv : ∀ j, |v j| < N) :
    (∑ t : Fin k → Fin N,
        eChar (∑ j : Fin k, (v j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
      if v = 0 then ((N ^ k : ℕ) : ℂ) else 0 := by
  have hprod :
      (∑ t : Fin k → Fin N,
          eChar (∑ j : Fin k, (v j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
        ∏ j : Fin k, ∑ u : Fin N, eChar ((v j : ℝ) * (u.val : ℝ) / (N : ℝ)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, eChar_add, ih]
  rw [hprod]
  have heval :
      (∏ j : Fin k, ∑ u : Fin N, eChar ((v j : ℝ) * (u.val : ℝ) / (N : ℝ))) =
        ∏ j : Fin k, if v j = 0 then (N : ℂ) else 0 :=
    Finset.prod_congr rfl fun j _ => sum_eChar_div_nat hN (v j) (hv j)
  rw [heval]
  by_cases hv0 : v = 0
  · subst hv0
    simp
  · rw [if_neg hv0]
    have hex : ∃ j : Fin k, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

/-- Finite Fourier representation of `JSet A k` over `(Fin N)^k`. -/
lemma JSet_eq_fourier_sum {s k N : ℕ} (hN : 0 < N) (A : Finset (Fin s → ℤ))
    (hbound : ∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin k, |powTuple k x j - powTuple k y j| < N) :
    ((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) =
      ∑ t : Fin k → Fin N,
        ‖∑ x ∈ A,
          eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2 := by
  have hC :
      (((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) : ℂ) =
        ∑ t : Fin k → Fin N,
          ((‖∑ x ∈ A, eChar (∑ j : Fin k,
            (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ t : Fin k → Fin N,
        ((‖∑ x ∈ A, eChar (∑ j : Fin k,
            (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ x ∈ A, ∑ y ∈ A,
            eChar (∑ j : Fin k,
              ((powTuple k x j - powTuple k y j : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
      intro t
      set S : ℂ := ∑ x ∈ A,
        eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))
      have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hsq]
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Complex.star_def, ← eChar_neg, ← eChar_add]
      congr 1
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    calc
      (((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) : ℂ)
          = ∑ p ∈ A ×ˢ A,
              if powTuple k p.1 - powTuple k p.2 = 0 then ((N ^ k : ℕ) : ℂ) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
            have hfilt :
                ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = 0) =
                  ((A ×ˢ A).filter fun p => powTuple k p.1 = powTuple k p.2) := by
              ext p; simp [sub_eq_zero]
            rw [hfilt]
            unfold JSet
            push_cast; ring
      _ = ∑ x ∈ A, ∑ y ∈ A,
            if powTuple k x - powTuple k y = 0 then ((N ^ k : ℕ) : ℂ) else 0 :=
            Finset.sum_product ..
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ t : Fin k → Fin N,
            eChar (∑ j : Fin k,
              ((powTuple k x j - powTuple k y j : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            exact (sum_eChar_dot_div_nat hN (powTuple k x - powTuple k y) (hbound x hx y hy)).symm
      _ = ∑ x ∈ A, ∑ t : Fin k → Fin N, ∑ y ∈ A,
            eChar (∑ j : Fin k,
              ((powTuple k x j - powTuple k y j : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  exact_mod_cast hC

lemma boxSet_powTuple_bound {s k Y : ℕ} {x y : Fin s → ℤ}
    (hx : x ∈ boxSet s Y) (hy : y ∈ boxSet s Y) (j : Fin k) :
    |powTuple k x j - powTuple k y j| < (2 * s * Y ^ k + 1 : ℕ) := by
  have hpos : ∀ z ∈ boxSet s Y, 0 ≤ powTuple k z j ∧ powTuple k z j ≤ ((s * Y ^ k : ℕ) : ℤ) := by
    intro z hz
    rw [mem_boxSet] at hz
    constructor
    · exact Finset.sum_nonneg fun i _ => pow_nonneg (hz i).1 _
    · calc
        ∑ i : Fin s, (z i) ^ (j.val + 1)
            ≤ ∑ _i : Fin s, (Y : ℤ) ^ (j.val + 1) := by
              refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hz i).1 (hz i).2.le _
        _ = (s : ℤ) * (Y : ℤ) ^ (j.val + 1) := by simp
        _ ≤ (s : ℤ) * (Y : ℤ) ^ k := by
              by_cases hY : Y = 0
              · subst hY
                have : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
                rw [Nat.cast_zero, zero_pow this]
                positivity
              · gcongr
                · exact_mod_cast Nat.pos_of_ne_zero hY
                · omega
        _ = ((s * Y ^ k : ℕ) : ℤ) := by push_cast; rfl
  have h1 := hpos x hx
  have h2 := hpos y hy
  have hN : ((s * Y ^ k : ℕ) : ℤ) < ((2 * s * Y ^ k + 1 : ℕ) : ℤ) := by
    have hmul : 2 * s * Y ^ k = s * Y ^ k + s * Y ^ k := by ring
    have : s * Y ^ k < 2 * s * Y ^ k + 1 := by omega
    exact_mod_cast this
  rw [abs_lt]
  constructor <;> linarith

/-! ## Section 3: Singular and Well-Spaced Decompositions Modulo `p` -/

/-- The subset of `{0, ..., Y - 1}` congruent to `a (mod p)`. -/
def resSet (Y p : ℕ) (a : ZMod p) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) (Y : ℤ)).filter fun x => (x : ZMod p) = a

/-- Product box of `s` coordinates in prescribed residue classes `r : Fin s → ZMod p`. -/
def resBox {s : ℕ} (Y p : ℕ) (r : Fin s → ZMod p) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun i : Fin s => resSet Y p (r i))

lemma resBox_subset_boxSet {s Y p : ℕ} (r : Fin s → ZMod p) :
    resBox Y p r ⊆ boxSet s Y := by
  intro x hx
  simp only [resBox, Fintype.mem_piFinset, resSet, Finset.mem_filter] at hx
  rw [mem_boxSet]
  intro i
  exact Finset.mem_Ico.mp (hx i).1

/-- A single residue class `a (mod p)` in `{0, ..., Y - 1}` embeds into
`a.val + p * {0, ..., M - 1}` for `M = (Y + p - 1) / p`. -/
lemma singleResBox_JSet_le {s k Y p : ℕ} (hp : 0 < p) (a : ZMod p) :
    JSet (resBox Y p (fun _ : Fin s => a)) k ≤ J s k ((Y + p - 1) / p) := by
  have : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  let M := (Y + p - 1) / p
  let a₀ : ℤ := (a.val : ℤ)
  have hsub : resBox Y p (fun _ : Fin s => a) ⊆
      ((boxSet s M).image fun q i => (p : ℤ) * q i).image (fun z i => z i + a₀) := by
    intro x hx
    simp only [resBox, Fintype.mem_piFinset, resSet, Finset.mem_filter, Finset.mem_Ico] at hx
    let q : Fin s → ℤ := fun i => (x i - a₀) / (p : ℤ)
    have hq_eq : ∀ i : Fin s, (p : ℤ) * q i + a₀ = x i := by
      intro i
      have hmod : ((x i - a₀ : ℤ) : ZMod p) = 0 := by
        simp [a₀, (hx i).2]
      have hdvd : (p : ℤ) ∣ (x i - a₀) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
      have hmul := Int.mul_ediv_cancel' hdvd
      dsimp only [q]
      linarith
    have hq_mem : q ∈ boxSet s M := by
      rw [mem_boxSet]
      intro i
      have ha_lt : a₀ < (p : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt a)
      have ha_nn : 0 ≤ a₀ := Int.natCast_nonneg _
      have hx0 : 0 ≤ x i := (hx i).1.1
      have hxY : x i < (Y : ℤ) := (hx i).1.2
      have hpi : (p : ℤ) * q i = x i - a₀ := by linarith [hq_eq i]
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp
      constructor
      · by_contra hlt
        push Not at hlt
        have : q i ≤ -1 := by omega
        nlinarith
      · have hYM : (Y : ℤ) ≤ (p : ℤ) * (M : ℤ) := by
          have h1 : Y ≤ p * M := by
            dsimp only [M]
            have := Nat.div_add_mod (Y + p - 1) p
            have hrem := Nat.mod_lt (Y + p - 1) hp
            omega
          exact_mod_cast h1
        nlinarith
    refine Finset.mem_image.mpr ⟨fun i => (p : ℤ) * q i,
      Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩, ?_⟩
    ext i
    exact hq_eq i
  calc
    JSet (resBox Y p (fun _ : Fin s => a)) k
        ≤ JSet (((boxSet s M).image fun q i => (p : ℤ) * q i).image (fun z i => z i + a₀)) k :=
          JSet_mono hsub
    _ = JSet ((boxSet s M).image fun q i => (p : ℤ) * q i) k := JSet_image_shift _ a₀
    _ = J s k M := JSet_image_mul (boxSet s M) (by exact_mod_cast Nat.pos_iff_ne_zero.mp hp)

/-- Product of `1`-variable exponential sums equals the `s`-variable sum on a `piFinset`. -/
lemma sum_piFinset_eChar_powTuple {s k N : ℕ} (S : Fin s → Finset ℤ) (t : Fin k → Fin N) :
    (∑ x ∈ Fintype.piFinset S,
        eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
      ∏ i : Fin s, ∑ y ∈ S i,
        eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
  have hprod :
      (∏ i : Fin s, ∑ y ∈ S i,
          eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
        ∑ g : (i : Fin s) → S i,
          ∏ i : Fin s,
            eChar (∑ j : Fin k, (((g i).1 ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
    have h1 : ∀ i : Fin s,
        (∑ y ∈ S i,
            eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
          ∑ y : S i,
            eChar (∑ j : Fin k, ((y.1 ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) :=
      fun i => (Finset.sum_coe_sort (S i) _).symm
    simp_rw [h1]
    exact Fintype.prod_sum _
  rw [hprod, ← Finset.sum_coe_sort (Fintype.piFinset S)]
  refine Finset.sum_bij (fun x _ => fun i => ⟨x.1 i, (Fintype.mem_piFinset.mp x.2) i⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h
    apply Subtype.ext
    ext i
    exact congr_arg Subtype.val (congr_fun h i)
  · intro g _
    refine ⟨⟨fun i => (g i).1, Fintype.mem_piFinset.mpr fun i => (g i).2⟩, Finset.mem_univ _, ?_⟩
    ext i; rfl
  · intro x _
    have heq : ∀ T : Finset (Fin s),
        eChar (∑ j : Fin k,
            ((∑ i ∈ T, (x.1 i) ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) =
          ∏ i ∈ T,
            eChar (∑ j : Fin k, (((x.1 i) ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a T ha ih =>
        rw [Finset.prod_cons, ← ih, ← eChar_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_cons]
        push_cast; ring
    simpa [powTuple] using heq Finset.univ

/-- By AM–GM in the finite Fourier representation, any mixed residue box `resBox Y p r` has
`JSet (resBox Y p r) k ≤ J s k ⌈Y / p⌉`. -/
lemma resBox_JSet_le {s k Y p : ℕ} (hs : 0 < s) (hp : 0 < p) (r : Fin s → ZMod p) :
    JSet (resBox Y p r) k ≤ J s k ((Y + p - 1) / p) := by
  let N := 2 * s * Y ^ k + 1
  have hN : 0 < N := Nat.succ_pos _
  let f : ZMod p → (Fin k → Fin N) → ℂ := fun a t =>
    ∑ x ∈ resSet Y p a,
      eChar (∑ j : Fin k, ((x ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))
  have hJ_formula : ∀ r' : Fin s → ZMod p,
      ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p r') k : ℝ) =
        ∑ t : Fin k → Fin N, ∏ i : Fin s, ‖f (r' i) t‖ ^ 2 := by
    intro r'
    rw [JSet_eq_fourier_sum hN (resBox Y p r') (fun x hx y hy j =>
      boxSet_powTuple_bound (resBox_subset_boxSet r' hx) (resBox_subset_boxSet r' hy) j)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [resBox, sum_piFinset_eChar_powTuple, norm_prod, Finset.prod_pow]
  have hAMGM : ∀ t : Fin k → Fin N,
      (∏ i : Fin s, ‖f (r i) t‖ ^ 2) ≤
        (1 / (s : ℝ)) * ∑ i : Fin s, ‖f (r i) t‖ ^ (2 * s) := by
    intro t
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hsum_w : ∑ _i : Fin s, (1 : ℝ) / (s : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hs_pos.ne']
    have h1 := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin s))
      (fun _ => (1 : ℝ) / (s : ℝ)) (fun i => ‖f (r i) t‖ ^ (2 * s))
      (fun _ _ => by positivity) hsum_w (fun i _ => by positivity)
    calc
      (∏ i : Fin s, ‖f (r i) t‖ ^ 2)
          = ∏ i : Fin s, (‖f (r i) t‖ ^ (2 * s)) ^ ((1 : ℝ) / (s : ℝ)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            have hnn : 0 ≤ ‖f (r i) t‖ := norm_nonneg _
            have h2s : (‖f (r i) t‖ ^ (2 * s)) ^ ((1 : ℝ) / (s : ℝ)) = ‖f (r i) t‖ ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
              have hexp : ((2 * s : ℕ) : ℝ) * (1 / (s : ℝ)) = (2 : ℕ) := by
                push_cast; field_simp [hs_pos.ne']
              rw [hexp, Real.rpow_natCast]
            exact h2s.symm
      _ ≤ ∑ i : Fin s, (1 / (s : ℝ)) * ‖f (r i) t‖ ^ (2 * s) := h1
      _ = (1 / (s : ℝ)) * ∑ i : Fin s, ‖f (r i) t‖ ^ (2 * s) := (Finset.mul_sum _ _ _).symm
  have hreal :
      ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p r) k : ℝ) ≤
        ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) := by
    rw [hJ_formula r]
    calc
      ∑ t : Fin k → Fin N, ∏ i : Fin s, ‖f (r i) t‖ ^ 2
          ≤ ∑ t : Fin k → Fin N, (1 / (s : ℝ)) * ∑ i : Fin s, ‖f (r i) t‖ ^ (2 * s) :=
            Finset.sum_le_sum fun t _ => hAMGM t
      _ = (1 / (s : ℝ)) * ∑ i : Fin s, ∑ t : Fin k → Fin N, ‖f (r i) t‖ ^ (2 * s) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / (s : ℝ)) *
            ∑ i : Fin s, ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p (fun _ => r i)) k : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hJ_formula (fun _ => r i)]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp [← pow_mul, mul_comm]
      _ ≤ (1 / (s : ℝ)) * ∑ _i : Fin s, ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) := by
            gcongr with i
            exact_mod_cast singleResBox_JSet_le hp (r i)
      _ = ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) := by
            have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hs)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  have hNk : (0 : ℝ) < ((N ^ k : ℕ) : ℝ) := by positivity
  exact_mod_cast le_of_mul_le_mul_left hreal hNk

/-- Singular tuples in `boxSet s Y`: entries take at most `k - 1` distinct residues mod `p`. -/
def singularSet (s k Y p : ℕ) : Finset (Fin s → ℤ) :=
  (boxSet s Y).filter fun x =>
    (Finset.univ.image (fun i : Fin s => (x i : ZMod p))).card ≤ k - 1

/-- Well-spaced tuples in `boxSet s Y`: entries take at least `k` distinct residues mod `p`. -/
def wellSpacedSet (s k Y p : ℕ) : Finset (Fin s → ℤ) :=
  (boxSet s Y).filter fun x =>
    k ≤ (Finset.univ.image (fun i : Fin s => (x i : ZMod p))).card

lemma boxSet_eq_wellSpaced_union_singular (s k Y p : ℕ) :
    boxSet s Y = wellSpacedSet s k Y p ∪ singularSet s k Y p := by
  ext x
  simp only [wellSpacedSet, singularSet, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hx
    by_cases h : k ≤ (Finset.univ.image (fun i : Fin s => (x i : ZMod p))).card
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, by omega⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

lemma JSet_singular_le {s k Y p : ℕ} (hs : 0 < s) (hk : 1 ≤ k) (hkp : k ≤ p) :
    JSet (singularSet s k Y p) k ≤ (p ^ (k - 1) * k ^ s) ^ 2 * J s k ((Y + p - 1) / p) := by
  have hp : 0 < p := by omega
  have : NeZero p := ⟨Nat.pos_iff_ne_zero.mp hp⟩
  let Rsing : Finset (Fin s → ZMod p) :=
    Finset.univ.filter fun r => (Finset.univ.image r).card ≤ k - 1
  have hsub : singularSet s k Y p ⊆ Rsing.biUnion (fun r => resBox Y p r) := by
    intro x hx
    simp only [singularSet, Finset.mem_filter] at hx
    refine Finset.mem_biUnion.mpr ⟨fun i => (x i : ZMod p), ?_, ?_⟩
    · simp [Rsing, hx.2]
    · simp only [resBox, Fintype.mem_piFinset, resSet, Finset.mem_filter, Finset.mem_Ico]
      intro i
      exact ⟨(mem_boxSet.mp hx.1) i, trivial⟩
  have hRcard : Rsing.card ≤ p ^ (k - 1) * k ^ s := by
    let P := (Finset.univ : Finset (ZMod p)).powersetCard (k - 1)
    have hcov : Rsing ⊆ P.biUnion fun T => Fintype.piFinset (fun _ : Fin s => T) := by
      intro r hr
      simp only [Rsing, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hk1_le : k - 1 ≤ Fintype.card (ZMod p) := by
        rw [ZMod.card]; omega
      obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq hr hk1_le
      refine Finset.mem_biUnion.mpr
        ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hcardT⟩, ?_⟩
      simp only [Fintype.mem_piFinset]
      intro i
      exact hsubT (Finset.mem_image_of_mem r (Finset.mem_univ i))
    calc
      Rsing.card ≤ (P.biUnion fun T => Fintype.piFinset (fun _ : Fin s => T)).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ T ∈ P, (Fintype.piFinset (fun _ : Fin s => T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ P, k ^ s := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [Fintype.card_piFinset]
        have hTc : T.card = k - 1 := (Finset.mem_powersetCard.mp hT).2
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hTc]
        exact Nat.pow_le_pow_left (Nat.sub_le k 1) s
      _ = P.card * k ^ s := by simp
      _ = p.choose (k - 1) * k ^ s := by simp [P, ZMod.card]
      _ ≤ p ^ (k - 1) * k ^ s := Nat.mul_le_mul_right _ (Nat.choose_le_pow p (k - 1))
  calc
    JSet (singularSet s k Y p) k
        ≤ JSet (Rsing.biUnion fun r => resBox Y p r) k := JSet_mono hsub
    _ ≤ Rsing.card * ∑ r ∈ Rsing, JSet (resBox Y p r) k := JSet_biUnion_le Rsing _
    _ ≤ Rsing.card * ∑ _r ∈ Rsing, J s k ((Y + p - 1) / p) := by
          gcongr with r
          exact resBox_JSet_le hs hp r
    _ = Rsing.card ^ 2 * J s k ((Y + p - 1) / p) := by simp [sq, mul_assoc]
    _ ≤ (p ^ (k - 1) * k ^ s) ^ 2 * J s k ((Y + p - 1) / p) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hRcard 2)

/-! ## Section 4: Newton's Identities and Linnik's `p`-adic Congruence Lemma -/

open Polynomial in
/-- In a field `ZMod p` with `p > k`, the first `k` power sums of `z : Fin k → ZMod p`
uniquely determine the monic polynomial `∏ i, (X - C (z i))`. -/
lemma prod_X_sub_C_eq_of_powSum_eq {p k : ℕ} (hp : p.Prime) (hpk : k < p)
    {z z' : Fin k → ZMod p}
    (hpow : ∀ j : Fin k,
      ∑ i : Fin k, (z i) ^ (j.val + 1) = ∑ i : Fin k, (z' i) ^ (j.val + 1)) :
    (∏ i : Fin k, (X - C (z i))) = ∏ i : Fin k, (X - C (z' i)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrec : ∀ (w : Fin k → ZMod p) (t : ℕ), 1 ≤ t → t ≤ k →
      (-(t : ZMod p)) * (∏ i : Fin k, (X - C (w i))).coeff (k - t) =
        ∑ r ∈ Finset.Icc 1 t,
          (∑ i : Fin k, (w i) ^ r) * (∏ i : Fin k, (X - C (w i))).coeff (k - t + r) := by
    intro w t ht1 htk
    let P : (ZMod p)[X] := ∏ i : Fin k, (X - C (w i))
    have hP_deg : P.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp
    have hpoly :
        X ^ (k + 1) * Polynomial.derivative P -
            ∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l)) =
          P * ∑ r ∈ Finset.range (k + 1), C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r) := by
      have hderiv :
          Polynomial.derivative P =
            ∑ i : Fin k, ∏ l ∈ Finset.univ.erase i, (X - C (w l)) := by
        dsimp only [P]
        rw [Polynomial.derivative_prod_finset]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hderiv, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hrhs :
          P * ∑ r ∈ Finset.range (k + 1), C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r) =
            ∑ i : Fin k, P * ∑ r ∈ Finset.range (k + 1), C ((w i) ^ r) * X ^ (k - r) := by
        rw [Finset.mul_sum]
        calc
          ∑ r ∈ Finset.range (k + 1), P * (C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r))
              = ∑ r ∈ Finset.range (k + 1), ∑ i : Fin k, P * (C ((w i) ^ r) * X ^ (k - r)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          _ = ∑ i : Fin k, ∑ r ∈ Finset.range (k + 1), P * (C ((w i) ^ r) * X ^ (k - r)) :=
                Finset.sum_comm
          _ = ∑ i : Fin k, P * ∑ r ∈ Finset.range (k + 1), C ((w i) ^ r) * X ^ (k - r) := by
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfactor : P = (X - C (w i)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l)) :=
        (Finset.mul_prod_erase Finset.univ (fun l => X - C (w l)) (Finset.mem_univ i)).symm
      rw [hfactor, ← sub_mul, mul_right_comm]
      congr 1
      have hgeom := geom_sum₂_mul (X : (ZMod p)[X]) (C (w i)) (k + 1)
      have hsum_eq :
          (∑ r ∈ Finset.range (k + 1), X ^ r * C (w i) ^ (k + 1 - 1 - r)) =
            ∑ r ∈ Finset.range (k + 1), C ((w i) ^ r) * X ^ (k - r) := by
        rw [← Finset.sum_range_reflect (fun r => C ((w i) ^ r) * X ^ (k - r)) (k + 1)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : k + 1 - 1 - r = k - r := by omega
        have h2 : k - (k - r) = r := Nat.sub_sub_self hr'
        rw [h1, h2, map_pow, mul_comm]
      rw [← hsum_eq, mul_comm, hgeom, map_pow]
    have hcoeff := congr_arg (fun Q : (ZMod p)[X] => Q.coeff (2 * k - t)) hpoly
    have hlow :
        (∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l))).coeff
          (2 * k - t) = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc
        (C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l))).natDegree
            ≤ (C ((w i) ^ (k + 1))).natDegree +
                (∏ l ∈ Finset.univ.erase i, (X - C (w l))).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ 0 + ∑ l ∈ Finset.univ.erase i, (X - C (w l)).natDegree := by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) _
        _ = k - 1 := by simp
        _ < 2 * k - t := by omega
    have hlhs :
        (X ^ (k + 1) * Polynomial.derivative P -
            ∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l))).coeff
          (2 * k - t) = ((k - t : ℕ) : ZMod p) * P.coeff (k - t) := by
      rw [Polynomial.coeff_sub, hlow, sub_zero, Polynomial.coeff_X_pow_mul']
      split_ifs with hge
      · rw [Polynomial.coeff_derivative]
        have hidx : 2 * k - t - (k + 1) + 1 = k - t := by omega
        rw [hidx, mul_comm]
        congr 1
        have hcast : ((2 * k - t - (k + 1) + 1 : ℕ) : ZMod p) = ((k - t : ℕ) : ZMod p) :=
          congr_arg Nat.cast hidx
        simpa [Nat.cast_add] using hcast
      · have htk_eq : t = k := by omega
        subst htk_eq
        simp
    have hrhs_c :
        (P * ∑ r ∈ Finset.range (k + 1), C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r)).coeff
          (2 * k - t) =
          (k : ZMod p) * P.coeff (k - t) +
            ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (w i) ^ r) * P.coeff (k - t + r) := by
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (P * (C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r))).coeff (2 * k - t) =
            if r ≤ t then (∑ i : Fin k, (w i) ^ r) * P.coeff (k - t + r) else 0 := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← mul_assoc, mul_comm P (C _), mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_mul_X_pow']
        have hle : k - r ≤ 2 * k - t := by omega
        rw [if_pos hle]
        split_ifs with hrt
        · have hidx : 2 * k - t - (k - r) = k - t + r := by omega
          rw [hidx]
        · have hgt : k < 2 * k - t - (k - r) := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hgt), mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range (k + 1)).filter (fun r => r ≤ t) =
          insert 0 (Finset.Icc 1 t) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hfilt, Finset.sum_insert (by simp)]
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, add_zero]
    rw [hlhs, hrhs_c] at hcoeff
    have hsub_cast : ((k - t : ℕ) : ZMod p) = (k : ZMod p) - (t : ZMod p) := Nat.cast_sub htk
    rw [hsub_cast] at hcoeff
    linear_combination hcoeff
  let f : (ZMod p)[X] := ∏ i : Fin k, (X - C (z i))
  let g : (ZMod p)[X] := ∏ i : Fin k, (X - C (z' i))
  have hf_monic : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hf_deg : f.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]; simp
  have hg_deg : g.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]; simp
  have hcoeff_eq : ∀ t : ℕ, t ≤ k → f.coeff (k - t) = g.coeff (k - t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro htk
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp only [Nat.sub_zero]
        have h1 : f.coeff k = 1 := hf_deg ▸ hf_monic.leadingCoeff
        have h2 : g.coeff k = 1 := hg_deg ▸ hg_monic.leadingCoeff
        rw [h1, h2]
      · have hrf := hrec z t ht_pos htk
        have hrg := hrec z' t ht_pos htk
        have hsum_eq :
            ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (z i) ^ r) * f.coeff (k - t + r) =
              ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (z' i) ^ r) * g.coeff (k - t + r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hrt : r ≤ t := (Finset.mem_Icc.mp hr).2
          have hpow_r : ∑ i : Fin k, (z i) ^ r = ∑ i : Fin k, (z' i) ^ r := by
            have := hpow ⟨r - 1, by omega⟩
            have hsub : r - 1 + 1 = r := by omega
            simpa [hsub] using this
          have htr : k - t + r = k - (t - r) := by omega
          have hih := ih (t - r) (by omega) (by omega)
          rw [hpow_r, htr, hih]
        have heq_mul : (-(t : ZMod p)) * f.coeff (k - t) = (-(t : ZMod p)) * g.coeff (k - t) :=
          hrf.trans (hsum_eq.trans hrg.symm)
        have ht_ne : (t : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt ht_pos (lt_of_le_of_lt htk hpk)
        exact mul_left_cancel₀ (neg_ne_zero.mpr ht_ne) heq_mul
  ext d
  by_cases hdk : d ≤ k
  · have h := hcoeff_eq (k - d) (Nat.sub_le k d)
    have hkd : k - (k - d) = d := Nat.sub_sub_self hdk
    rwa [hkd] at h
  · push Not at hdk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hdk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg.symm ▸ hdk)]

/-- Solutions `z : Fin k → Fin (p ^ m)` to Linnik's `p`-adic power-sum congruence system
modulo `p ^ min (j + 1) m` with pairwise distinct residues mod `p`. -/
def linnikSols (p k m : ℕ) (c : Fin k → ℤ) : Finset (Fin k → Fin (p ^ m)) :=
  Finset.univ.filter fun z =>
    Function.Injective (fun i : Fin k => ((z i).val : ZMod p)) ∧
    ∀ j : Fin k,
      ((p : ℤ) ^ (min (j.val + 1) m)) ∣
        ((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) - c j)

/-- Base case `m = 1` of Linnik's congruence lemma: at most `k!` solutions mod `p`. -/
lemma card_linnikSols_one {p k : ℕ} (hp : p.Prime) (hpk : k < p) (c : Fin k → ℤ) :
    (linnikSols p k 1 c).card ≤ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hne : (linnikSols p k 1 c).Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_mem := (Finset.mem_filter.mp hz₀).2
    let f₀ : Fin k → ZMod p := fun i => ((z₀ i).val : ZMod p)
    have hf₀_inj : Function.Injective f₀ := hz₀_mem.1
    have hex_perm : ∀ z ∈ linnikSols p k 1 c, ∃ σ : Equiv.Perm (Fin k), z = z₀ ∘ σ := by
      intro z hz
      have hz_mem := (Finset.mem_filter.mp hz).2
      let f : Fin k → ZMod p := fun i => ((z i).val : ZMod p)
      have hpow : ∀ j : Fin k,
          ∑ i : Fin k, (f i) ^ (j.val + 1) = ∑ i : Fin k, (f₀ i) ^ (j.val + 1) := by
        intro j
        have hd1 := hz_mem.2 j
        have hd0 := hz₀_mem.2 j
        have hmin : min (j.val + 1) 1 = 1 := by omega
        rw [hmin, pow_one] at hd1 hd0
        have hm1 : (((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) - c j : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1
        have hm0 : (((∑ i : Fin k, ((z₀ i).val : ℤ) ^ (j.val + 1)) - c j : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd0
        simp only [Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
          sub_eq_zero] at hm1 hm0
        exact hm1.trans hm0.symm
      have hpoly := prod_X_sub_C_eq_of_powSum_eq hp hpk hpow
      have himg : Finset.univ.image f = Finset.univ.image f₀ := by
        have h1 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (f i))) =
            ∏ a ∈ Finset.univ.image f, (Polynomial.X - Polynomial.C a) := by
          rw [Finset.prod_image (fun i _ j _ h => hz_mem.1 h)]
        have h2 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (f₀ i))) =
            ∏ a ∈ Finset.univ.image f₀, (Polynomial.X - Polynomial.C a) := by
          rw [Finset.prod_image (fun i _ j _ h => hf₀_inj h)]
        rw [h1, h2] at hpoly
        have hroots := congr_arg Polynomial.roots hpoly
        rw [Polynomial.roots_prod_X_sub_C, Polynomial.roots_prod_X_sub_C] at hroots
        exact Finset.val_injective hroots
      have hsurj : ∀ i : Fin k, ∃ j : Fin k, f₀ j = f i := by
        intro i
        have hmem : f i ∈ Finset.univ.image f₀ :=
          himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      let σfun : Fin k → Fin k := fun i => Classical.choose (hsurj i)
      have hσ_spec : ∀ i : Fin k, f₀ (σfun i) = f i := fun i => Classical.choose_spec (hsurj i)
      have hσ_inj : Function.Injective σfun := by
        intro i₁ i₂ heq
        have : f i₁ = f i₂ := by rw [← hσ_spec i₁, ← hσ_spec i₂, heq]
        exact hz_mem.1 this
      let σ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
      refine ⟨σ, funext fun i => ?_⟩
      have hval_eq : ((z i).val : ZMod p) = ((z₀ (σ i)).val : ZMod p) := (hσ_spec i).symm
      have hlt1 : (z i).val < p := by simpa using (z i).isLt
      have hlt2 : (z₀ (σ i)).val < p := by simpa using (z₀ (σ i)).isLt
      have hnat : (z i).val = (z₀ (σ i)).val := by
        have h1 := congr_arg ZMod.val hval_eq
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at h1
        exact h1
      exact Fin.ext hnat
    have hsub : linnikSols p k 1 c ⊆
        (Finset.univ : Finset (Equiv.Perm (Fin k))).image
          (fun σ : Equiv.Perm (Fin k) => z₀ ∘ σ) := by
      intro z hz
      rcases hex_perm z hz with ⟨σ, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    calc
      (linnikSols p k 1 c).card
          ≤ ((Finset.univ : Finset (Equiv.Perm (Fin k))).image
              (fun σ : Equiv.Perm (Fin k) => z₀ ∘ σ)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Binomial expansion modulo `p ^ (m + 1)` for `m ≥ 1`:
`(a + p^m * w)^j ≡ a^j + j * p^m * a^(j - 1) * w (mod p^(m + 1))`. -/
lemma add_pow_mod_prime_pow {p m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (a w : ℤ) :
    ((p : ℤ) ^ (m + 1)) ∣
      ((a + (p : ℤ) ^ m * w) ^ j - (a ^ j + (j : ℤ) * (p : ℤ) ^ m * a ^ (j - 1) * w)) := by
  rw [add_comm a ((p : ℤ) ^ m * w), add_pow]
  have hsplit : ∀ f : ℕ → ℤ,
      ∑ t ∈ Finset.range (j + 1), f t = f 0 + f 1 + ∑ t ∈ Finset.Icc 2 j, f t := by
    intro f
    have h01 : Finset.range (j + 1) = insert 0 (insert 1 (Finset.Icc 2 j)) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  rw [hsplit]
  have ht0 : ((p : ℤ) ^ m * w) ^ 0 * a ^ (j - 0) * (j.choose 0 : ℤ) = a ^ j := by simp
  have ht1 : ((p : ℤ) ^ m * w) ^ 1 * a ^ (j - 1) * (j.choose 1 : ℤ) =
      (j : ℤ) * (p : ℤ) ^ m * a ^ (j - 1) * w := by
    simp only [pow_one, Nat.choose_one_right]; ring
  rw [ht0, ht1, add_sub_cancel_left]
  refine Finset.dvd_sum fun t ht => ?_
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  have hpow_dvd : ((p : ℤ) ^ (m + 1)) ∣ ((p : ℤ) ^ m) ^ t := by
    rw [← pow_mul]
    exact pow_dvd_pow (p : ℤ) (by nlinarith)
  rw [mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow_dvd _) _) _

/-- Inductive lifting step `m → m + 1` (`1 ≤ m < k`) of Linnik's congruence lemma:
each solution mod `p^m` lifts to at most `p^m` solutions mod `p^(m + 1)`. -/
lemma card_linnikSols_succ {p k m : ℕ} (hp : p.Prime) (hpk : k < p)
    (hm1 : 1 ≤ m) (hmk : m < k) (c : Fin k → ℤ) :
    (linnikSols p k (m + 1) c).card ≤ p ^ m * (linnikSols p k m c).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  let proj : (Fin k → Fin (p ^ (m + 1))) → (Fin k → Fin (p ^ m)) :=
    fun z i => ⟨(z i).val % p ^ m, Nat.mod_lt _ hpm_pos⟩
  have hmaps : ∀ z ∈ linnikSols p k (m + 1) c, proj z ∈ linnikSols p k m c := by
    intro z hz
    have hz_mem := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i₁ i₂ heq
      have hmod : ∀ i : Fin k, (((proj z i).val : ℕ) : ZMod p) = ((z i).val : ZMod p) := by
        intro i
        dsimp only [proj]
        have hd : p ∣ p ^ m := dvd_pow_self p (by omega)
        have h1 : (z i).val % p ^ m ≡ (z i).val [MOD p] :=
          (Nat.mod_modEq (z i).val (p ^ m)).of_dvd hd
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
      dsimp only at heq
      rw [hmod i₁, hmod i₂] at heq
      exact hz_mem.1 heq
    · intro j
      have hd_z := hz_mem.2 j
      have hmin_le : min (j.val + 1) m ≤ min (j.val + 1) (m + 1) := by omega
      have hd_z' : ((p : ℤ) ^ (min (j.val + 1) m)) ∣
          ((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) - c j) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hmin_le) hd_z
      have hd_diff : ((p : ℤ) ^ (min (j.val + 1) m)) ∣
          ((∑ i : Fin k, ((proj z i).val : ℤ) ^ (j.val + 1)) -
            ∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        have hbase :
            ((p : ℤ) ^ (min (j.val + 1) m)) ∣ (((proj z i).val : ℤ) - ((z i).val : ℤ)) := by
          have hd_pm : ((p : ℤ) ^ m) ∣ (((proj z i).val : ℤ) - ((z i).val : ℤ)) := by
            dsimp only [proj]
            have hdiv := Nat.mod_add_div (z i).val (p ^ m)
            refine ⟨-(((z i).val / p ^ m : ℕ) : ℤ), ?_⟩
            have hdiv_z :
                (((z i).val % p ^ m : ℕ) : ℤ) + (p : ℤ) ^ m * (((z i).val / p ^ m : ℕ) : ℤ) =
                  ((z i).val : ℤ) := by exact_mod_cast hdiv
            linarith
          exact dvd_trans (pow_dvd_pow (p : ℤ) (min_le_right _ _)) hd_pm
        exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
      have hsum := dvd_add hd_diff hd_z'
      have heq_sub :
          ((∑ i : Fin k, ((proj z i).val : ℤ) ^ (j.val + 1)) -
              ∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) +
            ((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) - c j) =
          (∑ i : Fin k, ((proj z i).val : ℤ) ^ (j.val + 1)) - c j := by ring
      rwa [heq_sub] at hsum
  have hfiber : ∀ a ∈ linnikSols p k m c,
      ((linnikSols p k (m + 1) c).filter fun z => proj z = a).card ≤ p ^ m := by
    intro a ha
    have ha_inj : Function.Injective (fun i : Fin k => ((a i).val : ZMod p)) :=
      (Finset.mem_filter.mp ha).2.1
    let NZ : Finset (Fin k) := Finset.univ.filter fun i => ((a i).val : ZMod p) ≠ 0
    have hNZ_card : k - m ≤ NZ.card := by
      have hZ : (Finset.univ.filter fun i : Fin k => ((a i).val : ZMod p) = 0).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ => ?_
        have e1 : ((a i₁).val : ZMod p) = 0 := (Finset.mem_filter.mp h₁).2
        have e2 : ((a i₂).val : ZMod p) = 0 := (Finset.mem_filter.mp h₂).2
        exact ha_inj (e1.trans e2.symm)
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun i => ((a i).val : ZMod p) = 0)
      have hNZ_eq :
          (Finset.univ.filter fun i : Fin k => ¬((a i).val : ZMod p) = 0) = NZ := rfl
      rw [hNZ_eq, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hNZ_card
    have hS_nz : ∀ i ∈ S, ((a i).val : ZMod p) ≠ 0 :=
      fun i hi => (Finset.mem_filter.mp (hS_sub hi)).2
    let fiber := (linnikSols p k (m + 1) c).filter fun z => proj z = a
    let restMap : (Fin k → Fin (p ^ (m + 1))) → ({i : Fin k // i ∉ S} → Fin p) :=
      fun z i => ⟨(z i.1).val / p ^ m, by
        have hlt : (z i.1).val < p ^ m * p := by rw [← pow_succ]; exact (z i.1).isLt
        exact Nat.div_lt_of_lt_mul hlt⟩
    have hinj : Set.InjOn restMap (fiber : Set (Fin k → Fin (p ^ (m + 1)))) := by
      intro z₁ hz₁ z₂ hz₂ hrest
      have hz₁' := Finset.mem_filter.mp hz₁
      have hz₂' := Finset.mem_filter.mp hz₂
      have hmem₁ := (Finset.mem_filter.mp hz₁'.1).2
      have hmem₂ := (Finset.mem_filter.mp hz₂'.1).2
      let w₁ : Fin k → ℕ := fun i => (z₁ i).val / p ^ m
      let w₂ : Fin k → ℕ := fun i => (z₂ i).val / p ^ m
      have hdecomp₁ : ∀ i : Fin k,
          ((z₁ i).val : ℤ) = ((a i).val : ℤ) + (p : ℤ) ^ m * (w₁ i : ℤ) := by
        intro i
        have h1 : (z₁ i).val % p ^ m = (a i).val := congr_arg Fin.val (congr_fun hz₁'.2 i)
        have h2 := Nat.mod_add_div (z₁ i).val (p ^ m)
        rw [h1] at h2
        exact_mod_cast h2.symm
      have hdecomp₂ : ∀ i : Fin k,
          ((z₂ i).val : ℤ) = ((a i).val : ℤ) + (p : ℤ) ^ m * (w₂ i : ℤ) := by
        intro i
        have h1 : (z₂ i).val % p ^ m = (a i).val := congr_arg Fin.val (congr_fun hz₂'.2 i)
        have h2 := Nat.mod_add_div (z₂ i).val (p ^ m)
        rw [h1] at h2
        exact_mod_cast h2.symm
      let d : Fin k → ZMod p := fun i => ((w₁ i : ZMod p) - (w₂ i : ZMod p))
      have hd_zero_notS : ∀ i : Fin k, i ∉ S → d i = 0 := by
        intro i hi
        have heq := congr_arg Fin.val (congr_fun hrest ⟨i, hi⟩)
        dsimp only [restMap] at heq
        simp only [d, w₁, w₂, heq, sub_self]
      have hlin : ∀ t : Fin (k - m),
          ∑ i ∈ S, ((a i).val : ZMod p) ^ (m + t.val) * d i = 0 := by
        intro t
        let j : Fin k := ⟨m + t.val, by omega⟩
        have hmin : min (j.val + 1) (m + 1) = m + 1 := by simp [j]
        have hd1 := hmem₁.2 j
        have hd2 := hmem₂.2 j
        rw [hmin] at hd1 hd2
        have hsub_dvd : ((p : ℤ) ^ (m + 1)) ∣
            ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
              ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) := by
          have h12 := dvd_sub hd1 hd2
          have heq12 :
              ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) - c j) -
                ((∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) - c j) =
              (∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
                ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1) := by ring
          rwa [heq12] at h12
        have hexp : ((p : ℤ) ^ (m + 1)) ∣
            (((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
              ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) -
              ((j.val + 1 : ℤ) * (p : ℤ) ^ m *
                ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ)))) := by
          have hterm :
              ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
                ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) -
                ((j.val + 1 : ℤ) * (p : ℤ) ^ m *
                  ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ))) =
                ∑ i : Fin k,
                  ((((z₁ i).val : ℤ) ^ (j.val + 1) -
                      (((a i).val : ℤ) ^ (j.val + 1) +
                        ((j.val + 1 : ℕ) : ℤ) * (p : ℤ) ^ m *
                          ((a i).val : ℤ) ^ (j.val + 1 - 1) * (w₁ i : ℤ))) -
                    (((z₂ i).val : ℤ) ^ (j.val + 1) -
                      (((a i).val : ℤ) ^ (j.val + 1) +
                        ((j.val + 1 : ℕ) : ℤ) * (p : ℤ) ^ m *
                          ((a i).val : ℤ) ^ (j.val + 1 - 1) * (w₂ i : ℤ)))) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            ring
          rw [hterm]
          refine Finset.dvd_sum fun i _ => dvd_sub ?_ ?_
          · rw [hdecomp₁ i]; exact add_pow_mod_prime_pow hm1 (Nat.succ_pos _) _ _
          · rw [hdecomp₂ i]; exact add_pow_mod_prime_pow hm1 (Nat.succ_pos _) _ _
        have hlin_dvd : ((p : ℤ) ^ (m + 1)) ∣
            ((j.val + 1 : ℤ) * (p : ℤ) ^ m *
              ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ))) := by
          have hsub' := dvd_sub hsub_dvd hexp
          have heq' :
              ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
                  ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) -
                (((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
                    ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) -
                  ((j.val + 1 : ℤ) * (p : ℤ) ^ m *
                    ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ)))) =
              (j.val + 1 : ℤ) * (p : ℤ) ^ m *
                ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ)) := by ring
          rwa [heq'] at hsub'
        have hp_dvd : (p : ℤ) ∣
            ((j.val + 1 : ℤ) *
              ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ))) := by
          rw [pow_succ] at hlin_dvd
          have hrew : (j.val + 1 : ℤ) * (p : ℤ) ^ m *
              ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ)) =
              (p : ℤ) ^ m * ((j.val + 1 : ℤ) *
                ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - (w₂ i : ℤ))) := by ring
          rw [hrew] at hlin_dvd
          exact (mul_dvd_mul_iff_left
            (pow_ne_zero m (by exact_mod_cast hp.ne_zero))).mp hlin_dvd
        have hzmod : (((j.val + 1 : ℤ) *
            ∑ i : Fin k, ((a i).val : ℤ) ^ j.val *
              ((w₁ i : ℤ) - (w₂ i : ℤ)) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sum,
          Int.cast_pow, Int.cast_sub] at hzmod
        have hj_ne : ((j.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (lt_of_le_of_lt (by omega) hpk)
        have hj_ne' : ((j.val : ZMod p) + 1) ≠ 0 := by simpa using hj_ne
        have hsum_zero : ∑ i : Fin k, ((a i).val : ZMod p) ^ j.val * d i = 0 :=
          (mul_eq_zero.mp hzmod).resolve_left hj_ne'
        rw [← hsum_zero]
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        rw [hd_zero_notS i hi, mul_zero]
      let eS : Fin (k - m) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      let fS : Fin (k - m) → ZMod p := fun u => ((a (eS u).1).val : ZMod p)
      let vS : Fin (k - m) → ZMod p := fun u => fS u ^ m * d (eS u).1
      have hfS_inj : Function.Injective fS := by
        intro u₁ u₂ heq
        exact eS.injective (Subtype.ext (ha_inj heq))
      have hmulVec : (Matrix.vandermonde fS).transpose.mulVec vS = 0 := by
        ext t
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Pi.zero_apply]
        have hrew : ∑ u : Fin (k - m), fS u ^ t.val * vS u =
            ∑ i ∈ S, ((a i).val : ZMod p) ^ (m + t.val) * d i := by
          calc
            ∑ u : Fin (k - m), fS u ^ t.val * vS u
                = ∑ u : Fin (k - m),
                    ((a (eS u).1).val : ZMod p) ^ (m + t.val) * d (eS u).1 := by
                  refine Finset.sum_congr rfl fun u _ => ?_
                  simp only [vS, fS, pow_add]; ring
            _ = ∑ x : S, ((a x.1).val : ZMod p) ^ (m + t.val) * d x.1 :=
                  Equiv.sum_comp eS (fun x : S => ((a x.1).val : ZMod p) ^ (m + t.val) * d x.1)
            _ = ∑ i ∈ S, ((a i).val : ZMod p) ^ (m + t.val) * d i :=
                  Finset.sum_coe_sort S (fun i => ((a i).val : ZMod p) ^ (m + t.val) * d i)
        rw [hrew, hlin t]
      have hdet : (Matrix.vandermonde fS).transpose.det ≠ 0 := by
        rw [Matrix.det_transpose]
        exact Matrix.det_vandermonde_ne_zero_iff.mpr hfS_inj
      have hvS_zero : vS = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
      have hd_all : ∀ i : Fin k, d i = 0 := by
        intro i
        by_cases hi : i ∈ S
        · let u := eS.symm ⟨i, hi⟩
          have hu : (eS u).1 = i := by simp [u]
          have h0 : fS u ^ m * d (eS u).1 = 0 := congr_fun hvS_zero u
          rw [hu] at h0
          have hnz : fS u ^ m ≠ 0 := pow_ne_zero m (by simp only [fS, hu]; exact hS_nz i hi)
          exact (mul_eq_zero.mp h0).resolve_left hnz
        · exact hd_zero_notS i hi
      ext i
      have hdi : (w₁ i : ZMod p) = (w₂ i : ZMod p) := sub_eq_zero.mp (hd_all i)
      have hw1_lt : w₁ i < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (z₁ i).isLt)
      have hw2_lt : w₂ i < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (z₂ i).isLt)
      have hw_eq : w₁ i = w₂ i := by
        have h1 := congr_arg ZMod.val hdi
        rw [ZMod.val_natCast_of_lt hw1_lt, ZMod.val_natCast_of_lt hw2_lt] at h1
        exact h1
      have hz_eq_int : ((z₁ i).val : ℤ) = ((z₂ i).val : ℤ) := by
        rw [hdecomp₁ i, hdecomp₂ i, hw_eq]
      exact_mod_cast hz_eq_int
    calc
      fiber.card = (fiber.image restMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ({i : Fin k // i ∉ S} → Fin p)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = p ^ (Finset.univ.filter fun i : Fin k => i ∉ S).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
      _ = p ^ m := by
            congr 1
            have hcomp : (Finset.univ.filter fun i : Fin k => i ∉ S).card = k - S.card := by
              have h1 := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin k))) (p := fun i => i ∈ S)
              have h2 : (Finset.univ.filter fun i : Fin k => i ∈ S) = S := by ext x; simp
              rw [h2, Finset.card_univ, Fintype.card_fin] at h1
              omega
            rw [hcomp, hS_card]
            omega
  have hpart :
      (linnikSols p k (m + 1) c).card =
        ∑ a ∈ linnikSols p k m c,
          ((linnikSols p k (m + 1) c).filter fun z => proj z = a).card := by
    have heq :
        linnikSols p k (m + 1) c =
          (linnikSols p k m c).biUnion fun a =>
            (linnikSols p k (m + 1) c).filter fun z => proj z = a := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hz => ⟨proj z, hmaps z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
    have hdisj : Set.PairwiseDisjoint (linnikSols p k m c : Set (Fin k → Fin (p ^ m)))
        (fun a => (linnikSols p k (m + 1) c).filter fun z => proj z = a) := by
      intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_filter] at hz₁ hz₂
      exact hne (hz₁.2.symm.trans hz₂.2)
    conv_lhs => rw [heq]
    rw [Finset.card_biUnion hdisj]
  rw [hpart]
  calc
    ∑ a ∈ linnikSols p k m c,
        ((linnikSols p k (m + 1) c).filter fun z => proj z = a).card
        ≤ ∑ _a ∈ linnikSols p k m c, p ^ m := Finset.sum_le_sum hfiber
    _ = p ^ m * (linnikSols p k m c).card := by simp [mul_comm]

lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (n - 1), by rw [ht]; ring⟩
  · refine ⟨n * t, ?_⟩
    have hsub : n - 1 = 2 * t := by omega
    rw [hsub]; ring

/-- **Linnik's Congruence Lemma**: for prime `p > k ≥ 1` and any `c : Fin k → ℤ`, the number of
tuples `z : Fin k → Fin (p ^ m)` (`1 ≤ m ≤ k`) with pairwise distinct residues mod `p` and
`∑ i, z_i^j ≡ c_j (mod p ^ min j m)` is at most `k! * p ^ (m * (m - 1) / 2)`. -/
lemma card_linnikSols {p k m : ℕ} (hp : p.Prime) (hpk : k < p)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (c : Fin k → ℤ) :
    (linnikSols p k m c).card ≤ k.factorial * p ^ (m * (m - 1) / 2) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
    · simpa using card_linnikSols_one hp hpk c
    · have hstep := card_linnikSols_succ hp hpk hm'_pos (by omega) c
      have hih := ih hm'_pos (by omega)
      calc
        (linnikSols p k (m' + 1) c).card
            ≤ p ^ m' * (linnikSols p k m' c).card := hstep
        _ ≤ p ^ m' * (k.factorial * p ^ (m' * (m' - 1) / 2)) := Nat.mul_le_mul_left _ hih
        _ = k.factorial * (p ^ m' * p ^ (m' * (m' - 1) / 2)) := by ring
        _ = k.factorial * p ^ (m' + m' * (m' - 1) / 2) := by rw [← pow_add]
        _ = k.factorial * p ^ ((m' + 1) * m' / 2) := by
              congr 2
              rcases two_dvd_mul_pred m' with ⟨q, hq⟩
              have h1 : m' * (m' - 1) / 2 = q := by omega
              have h3 : (m' + 1) * m' = 2 * m' + m' * (m' - 1) := by
                rcases m' with _ | n
                · omega
                · simp only [Nat.add_sub_cancel]; ring
              have h2 : (m' + 1) * m' = 2 * (m' + q) := by omega
              omega

/-! ## Section 5: Well-Spaced Reduction and Karatsuba–Vinogradov Step -/

/-- Splitting equivalence `Fin k ⊕ Fin (s - k) ≃ Fin s` when `k ≤ s`. -/
def splitFin {k s : ℕ} (hks : k ≤ s) : Fin k ⊕ Fin (s - k) ≃ Fin s :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hks))

/-- Tuples in `boxSet k Y` whose `k` entries are pairwise distinct modulo `p`. -/
def distinctBox (k Y p : ℕ) : Finset (Fin k → ℤ) :=
  (boxSet k Y).filter fun u => Function.Injective (fun i : Fin k => (u i : ZMod p))

/-- Tuples in `boxSet s Y` whose first `k` coordinates (under `splitFin`) are distinct mod `p`. -/
def wellSpacedHead {s k : ℕ} (hks : k ≤ s) (Y p : ℕ) : Finset (Fin s → ℤ) :=
  (boxSet s Y).filter fun x =>
    Function.Injective (fun i : Fin k => (x (splitFin hks (Sum.inl i)) : ZMod p))

/-- Tuples in `wellSpacedHead` whose remaining `s - k` coordinates all lie in residue class `a`. -/
def wellSpacedHeadRes {s k : ℕ} (hks : k ≤ s) (Y p : ℕ) (a : ZMod p) : Finset (Fin s → ℤ) :=
  (wellSpacedHead hks Y p).filter fun x =>
    ∀ i : Fin (s - k), (x (splitFin hks (Sum.inr i)) : ZMod p) = a

lemma powTuple_splitFin {k s : ℕ} (hks : k ≤ s) (x : Fin s → ℤ) :
    powTuple k x =
      powTuple k (fun i : Fin k => x (splitFin hks (Sum.inl i))) +
        powTuple k (fun i : Fin (s - k) => x (splitFin hks (Sum.inr i))) := by
  ext j
  simp only [powTuple, Pi.add_apply]
  rw [← Equiv.sum_comp (splitFin hks), Fintype.sum_sum_type]

lemma JSet_wellSpaced_le_head {s k Y p : ℕ} (hks : k < s) :
    JSet (wellSpacedSet s k Y p) k ≤ (s.choose k) ^ 2 * JSet (wellSpacedHead hks.le Y p) k := by
  have hks_le : k ≤ s := hks.le
  let e := splitFin hks_le
  let W₀ := wellSpacedHead hks_le Y p
  let W_of : Finset (Fin s) → Finset (Fin s → ℤ) := fun I =>
    (boxSet s Y).filter fun x => Set.InjOn (fun i : Fin s => (x i : ZMod p)) (I : Set (Fin s))
  let P := (Finset.univ : Finset (Fin s)).powersetCard k
  have hcov : wellSpacedSet s k Y p ⊆ P.biUnion W_of := by
    intro x hx
    simp only [wellSpacedSet, Finset.mem_filter] at hx
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hx.2
    have hex : ∀ a ∈ T, ∃ i : Fin s, (x i : ZMod p) = a := fun a ha => by
      rcases Finset.mem_image.mp (hT_sub ha) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    let pick : ZMod p → Fin s := fun a =>
      if h : a ∈ T then Classical.choose (hex a h) else ⟨0, by omega⟩
    have hpick_spec : ∀ a ∈ T, (x (pick a) : ZMod p) = a := fun a ha => by
      simp only [pick, dif_pos ha]
      exact Classical.choose_spec (hex a ha)
    let I := T.image pick
    have hpick_inj : Set.InjOn pick (T : Set (ZMod p)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [← hpick_spec a₁ ha₁, ← hpick_spec a₂ ha₂, heq]
    have hI_card : I.card = k := by
      rw [Finset.card_image_of_injOn hpick_inj, hT_card]
    refine Finset.mem_biUnion.mpr
      ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
    intro i₁ hi₁ i₂ hi₂ heq
    rcases Finset.mem_image.mp hi₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨a₂, ha₂, rfl⟩
    dsimp only at heq
    rw [hpick_spec a₁ ha₁, hpick_spec a₂ ha₂] at heq
    rw [heq]
  have hW_eq : ∀ I ∈ P, JSet (W_of I) k = JSet W₀ k := by
    intro I hI
    have hI_card : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIc_card : (Iᶜ : Finset (Fin s)).card = s - k := by
      rw [Finset.card_compl, Fintype.card_fin, hI_card]
    let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI_card])).symm
    let eIc : Fin (s - k) ≃ (Iᶜ : Finset (Fin s)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc_card])).symm
    let σ_sum : Fin k ⊕ Fin (s - k) ≃ Fin s :=
      (Equiv.sumCongr eI eIc).trans
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by simp))).trans
          (Equiv.Set.sumCompl (I : Set (Fin s))))
    let σ : Fin s ≃ Fin s := e.symm.trans σ_sum
    have hσ_inl : ∀ i : Fin k, σ (e (Sum.inl i)) = (eI i).1 := by
      intro i
      dsimp only [σ, σ_sum]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply]
      rfl
    have himg : W₀ = (W_of I).image (fun x => x ∘ σ) := by
      ext x
      simp only [Finset.mem_image, W₀, wellSpacedHead, W_of, Finset.mem_filter]
      constructor
      · intro hx
        refine ⟨x ∘ σ.symm, ⟨?_, ?_⟩, by ext i; simp⟩
        · rw [mem_boxSet]
          intro i
          exact (mem_boxSet.mp hx.1) (σ.symm i)
        · intro i₁ hi₁ i₂ hi₂ heq
          let j₁ := eI.symm ⟨i₁, hi₁⟩
          let j₂ := eI.symm ⟨i₂, hi₂⟩
          have h1 : σ (e (Sum.inl j₁)) = i₁ := by rw [hσ_inl]; simp [j₁]
          have h2 : σ (e (Sum.inl j₂)) = i₂ := by rw [hσ_inl]; simp [j₂]
          have heq' :
              ((x (e (Sum.inl j₁)) : ℤ) : ZMod p) = ((x (e (Sum.inl j₂)) : ℤ) : ZMod p) := by
            have h1' : σ.symm i₁ = e (Sum.inl j₁) := by rw [← h1, Equiv.symm_apply_apply]
            have h2' : σ.symm i₂ = e (Sum.inl j₂) := by rw [← h2, Equiv.symm_apply_apply]
            simpa [Function.comp_apply, h1', h2'] using heq
          have hj : j₁ = j₂ := hx.2 heq'
          rw [← h1, ← h2, hj]
      · rintro ⟨y, ⟨hy_box, hy_inj⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [mem_boxSet]; intro i; exact (mem_boxSet.mp hy_box) (σ i)
        · intro j₁ j₂ heq
          have h1 : σ (e (Sum.inl j₁)) ∈ I := by rw [hσ_inl]; exact (eI j₁).2
          have h2 : σ (e (Sum.inl j₂)) ∈ I := by rw [hσ_inl]; exact (eI j₂).2
          have hσeq := hy_inj h1 h2 heq
          have : e (Sum.inl j₁) = e (Sum.inl j₂) := σ.injective hσeq
          have : Sum.inl j₁ = (Sum.inl j₂ : Fin k ⊕ Fin (s - k)) := e.injective this
          exact Sum.inl.inj this
    rw [himg, JSet_image_comp_equiv]
  calc
    JSet (wellSpacedSet s k Y p) k
        ≤ JSet (P.biUnion W_of) k := JSet_mono hcov
    _ ≤ P.card * ∑ I ∈ P, JSet (W_of I) k := JSet_biUnion_le P W_of
    _ = P.card * ∑ _I ∈ P, JSet W₀ k := by
          congr 1; exact Finset.sum_congr rfl hW_eq
    _ = P.card ^ 2 * JSet W₀ k := by simp [sq, mul_assoc]
    _ = (s.choose k) ^ 2 * JSet W₀ k := by simp [P]

lemma JSet_wellSpacedHead_le_sum {s k Y p : ℕ} [NeZero p] (hks : k < s) :
    JSet (wellSpacedHead hks.le Y p) k ≤
      p ^ (2 * (s - k) - 1) * ∑ a : ZMod p, JSet (wellSpacedHeadRes hks.le Y p a) k := by
  have hks_le : k ≤ s := hks.le
  let e := splitFin hks_le
  let W₀ := wellSpacedHead hks_le Y p
  let N := 2 * s * Y ^ k + 1
  have hN : 0 < N := Nat.succ_pos _
  let U : (Fin k → Fin N) → ℂ := fun t =>
    ∑ u ∈ distinctBox k Y p,
      eChar (∑ j : Fin k, (powTuple k u j : ℝ) * ((t j).val : ℝ) / (N : ℝ))
  let f : ZMod p → (Fin k → Fin N) → ℂ := fun a t =>
    ∑ y ∈ resSet Y p a,
      eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))
  have hW_fourier : ∀ t : Fin k → Fin N,
      (∑ x ∈ W₀, eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
        U t * (∑ a : ZMod p, f a t) ^ (s - k) := by
    intro t
    have hF_eq : (∑ a : ZMod p, f a t) =
        ∑ y ∈ Finset.Ico (0 : ℤ) (Y : ℤ),
          eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
      dsimp only [f]
      have hdisj :
          Set.PairwiseDisjoint ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)) (resSet Y p) := by
        intro a₁ _ a₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro y hy₁ hy₂
        simp only [resSet, Finset.mem_filter] at hy₁ hy₂
        exact hne (hy₁.2.symm.trans hy₂.2)
      rw [← Finset.sum_biUnion hdisj]
      congr 1
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, resSet, Finset.mem_filter]
      exact ⟨fun ⟨_, hy, _⟩ => hy, fun hy => ⟨(y : ZMod p), hy, rfl⟩⟩
    have hV_eq :
        (∑ y ∈ Finset.Ico (0 : ℤ) (Y : ℤ),
            eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))) ^
              (s - k) =
          ∑ v ∈ boxSet (s - k) Y,
            eChar (∑ j : Fin k, (powTuple k v j : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
      have hconst :
          (∑ y ∈ Finset.Ico (0 : ℤ) (Y : ℤ),
              eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ))) ^
                (s - k) =
            ∏ _i : Fin (s - k), ∑ y ∈ Finset.Ico (0 : ℤ) (Y : ℤ),
              eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
        simp
      rw [hconst]
      exact (sum_piFinset_eChar_powTuple
        (fun _ : Fin (s - k) => Finset.Ico (0 : ℤ) (Y : ℤ)) t).symm
    rw [hF_eq, hV_eq]
    dsimp only [U]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun x _ => (fun i => x (e (Sum.inl i)), fun i => x (e (Sum.inr i)))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [W₀, wellSpacedHead, Finset.mem_filter] at hx
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i =>
        (mem_boxSet.mp hx.1) _, hx.2⟩, mem_boxSet.mpr fun i => (mem_boxSet.mp hx.1) _⟩
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i
      obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congr_fun heq.1 j
      · exact congr_fun heq.2 j
    · intro p' hp'
      rcases Finset.mem_product.mp hp' with ⟨hu, hv⟩
      have hu' := Finset.mem_filter.mp hu
      let x : Fin s → ℤ := fun i => Sum.elim p'.1 p'.2 (e.symm i)
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i => ?_, ?_⟩
        · dsimp only [x]
          rcases e.symm i with j | j
          · exact (mem_boxSet.mp hu'.1) j
          · exact (mem_boxSet.mp hv) j
        · intro j₁ j₂ heq
          simp only [x, e, Equiv.symm_apply_apply, Sum.elim_inl] at heq
          exact hu'.2 heq
      · simp [x]
    · intro x _
      rw [← eChar_add, powTuple_splitFin hks_le x]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; push_cast; ring
  have hWres_fourier : ∀ (a : ZMod p) (t : Fin k → Fin N),
      (∑ x ∈ wellSpacedHeadRes hks_le Y p a,
          eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
        U t * (f a t) ^ (s - k) := by
    intro a t
    have hV_eq :
        (f a t) ^ (s - k) =
          ∑ v ∈ resBox Y p (fun _ : Fin (s - k) => a),
            eChar (∑ j : Fin k, (powTuple k v j : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
      have hconst : (f a t) ^ (s - k) = ∏ _i : Fin (s - k), f a t := by simp
      rw [hconst]
      exact (sum_piFinset_eChar_powTuple (fun _ : Fin (s - k) => resSet Y p a) t).symm
    rw [hV_eq]
    dsimp only [U]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun x _ => (fun i => x (e (Sum.inl i)), fun i => x (e (Sum.inr i)))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [wellSpacedHeadRes, wellSpacedHead, Finset.mem_filter] at hx
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i =>
        (mem_boxSet.mp hx.1.1) _, hx.1.2⟩, Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ((mem_boxSet.mp hx.1.1) _), hx.2 i⟩⟩
    · intro x₁ _ x₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i
      obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congr_fun heq.1 j
      · exact congr_fun heq.2 j
    · intro p' hp'
      rcases Finset.mem_product.mp hp' with ⟨hu, hv⟩
      have hu' := Finset.mem_filter.mp hu
      let x : Fin s → ℤ := fun i => Sum.elim p'.1 p'.2 (e.symm i)
      refine ⟨x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i => ?_, ?_⟩, ?_⟩
        · dsimp only [x]
          rcases e.symm i with j | j
          · exact (mem_boxSet.mp hu'.1) j
          · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv) j)).1
        · intro j₁ j₂ heq
          simp only [x, e, Equiv.symm_apply_apply, Sum.elim_inl] at heq
          exact hu'.2 heq
        · intro j
          simp only [x, e, Equiv.symm_apply_apply, Sum.elim_inr]
          exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv) j)).2
      · simp [x]
    · intro x _
      rw [← eChar_add, powTuple_splitFin hks_le x]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; push_cast; ring
  have hreal :
      ((N ^ k : ℕ) : ℝ) * (JSet W₀ k : ℝ) ≤
        ((N ^ k : ℕ) : ℝ) * ((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
          ∑ a : ZMod p, (JSet (wellSpacedHeadRes hks_le Y p a) k : ℝ) := by
    rw [JSet_eq_fourier_sum hN W₀ (fun x hx y hy j =>
      boxSet_powTuple_bound (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 j)]
    calc
      ∑ t : Fin k → Fin N,
          ‖∑ x ∈ W₀,
            eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2
          = ∑ t : Fin k → Fin N, ‖U t‖ ^ 2 * ‖∑ a : ZMod p, f a t‖ ^ (2 * (s - k)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hW_fourier t, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (s - k) 2]
      _ ≤ ∑ t : Fin k → Fin N,
            ‖U t‖ ^ 2 *
              (((p : ℝ) ^ (2 * (s - k) - 1)) * ∑ a : ZMod p, ‖f a t‖ ^ (2 * (s - k))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            gcongr
            calc
              ‖∑ a : ZMod p, f a t‖ ^ (2 * (s - k))
                  ≤ (∑ a : ZMod p, ‖f a t‖) ^ (2 * (s - k)) :=
                    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
              _ ≤ ((Finset.univ : Finset (ZMod p)).card : ℝ) ^ (2 * (s - k) - 1) *
                    ∑ a : ZMod p, ‖f a t‖ ^ (2 * (s - k)) :=
                    pow_sum_le_card_mul_sum_pow Finset.univ (fun a => ‖f a t‖)
                      (fun _ _ => norm_nonneg _) (by omega)
              _ = (p : ℝ) ^ (2 * (s - k) - 1) * ∑ a : ZMod p, ‖f a t‖ ^ (2 * (s - k)) := by
                    simp [ZMod.card]
      _ = ((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
            ∑ a : ZMod p, ∑ t : Fin k → Fin N, ‖U t‖ ^ 2 * ‖f a t‖ ^ (2 * (s - k)) := by
            have h1 :
                ∑ t : Fin k → Fin N,
                    ‖U t‖ ^ 2 *
                      (((p : ℝ) ^ (2 * (s - k) - 1)) * ∑ a : ZMod p, ‖f a t‖ ^ (2 * (s - k))) =
                  ∑ t : Fin k → Fin N, ∑ a : ZMod p,
                    (p : ℝ) ^ (2 * (s - k) - 1) * (‖U t‖ ^ 2 * ‖f a t‖ ^ (2 * (s - k))) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_comm, Nat.cast_pow, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ((N ^ k : ℕ) : ℝ) * ((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
            ∑ a : ZMod p, (JSet (wellSpacedHeadRes hks_le Y p a) k : ℝ) := by
            rw [mul_comm ((N ^ k : ℕ) : ℝ), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hja := JSet_eq_fourier_sum hN (wellSpacedHeadRes hks_le Y p a) (fun x hx y hy j =>
              boxSet_powTuple_bound
                (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 j)
            rw [hja]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hWres_fourier a t, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (s - k) 2]
  have hNk : (0 : ℝ) < ((N ^ k : ℕ) : ℝ) := by positivity
  rw [mul_assoc] at hreal
  have hle := le_of_mul_le_mul_left hreal hNk
  exact_mod_cast hle

lemma JSet_wellSpacedHeadRes_le {s k Y p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk : k < p)
    (hks : k < s) (hYp : Y ≤ p ^ k) (a : ZMod p) :
    JSet (wellSpacedHeadRes hks.le Y p a) k ≤
      Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k ((Y + p - 1) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hks_le : k ≤ s := hks.le
  let e := splitFin hks_le
  let M := (Y + p - 1) / p
  let a₀ : ℤ := (a.val : ℤ)
  let W_a := wellSpacedHeadRes hks_le Y p a
  let pairSet := (W_a ×ˢ W_a).filter fun q => powTuple k q.1 = powTuple k q.2
  let uPairs : Finset ((Fin k → ℤ) × (Fin k → ℤ)) :=
    (distinctBox k Y p ×ˢ distinctBox k Y p).filter fun uu =>
      ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣
        (powTuple k (fun i => uu.2 i - a₀) j - powTuple k (fun i => uu.1 i - a₀) j)
  let diffOf : (Fin k → ℤ) × (Fin k → ℤ) → (Fin k → ℤ) := fun uu j =>
    (powTuple k (fun i => uu.2 i - a₀) j - powTuple k (fun i => uu.1 i - a₀) j) /
      ((p : ℤ) ^ (j.val + 1))
  let wPairsOf : (Fin k → ℤ) × (Fin k → ℤ) →
      Finset ((Fin (s - k) → ℤ) × (Fin (s - k) → ℤ)) :=
    fun uu => ((boxSet (s - k) M) ×ˢ (boxSet (s - k) M)).filter fun ww =>
      powTuple k ww.1 - powTuple k ww.2 = diffOf uu
  let toSigma : (Fin s → ℤ) × (Fin s → ℤ) →
      Σ _ : (Fin k → ℤ) × (Fin k → ℤ), (Fin (s - k) → ℤ) × (Fin (s - k) → ℤ) :=
    fun q =>
      ⟨(fun i => q.1 (e (Sum.inl i)), fun i => q.2 (e (Sum.inl i))),
       (fun i => (q.1 (e (Sum.inr i)) - a₀) / (p : ℤ),
        fun i => (q.2 (e (Sum.inr i)) - a₀) / (p : ℤ))⟩
  have hdiv_w : ∀ x ∈ W_a, ∀ i : Fin (s - k),
      (p : ℤ) * ((x (e (Sum.inr i)) - a₀) / (p : ℤ)) + a₀ = x (e (Sum.inr i)) ∧
      0 ≤ (x (e (Sum.inr i)) - a₀) / (p : ℤ) ∧
      (x (e (Sum.inr i)) - a₀) / (p : ℤ) < (M : ℤ) := by
    intro x hx i
    have hx_res : (x (e (Sum.inr i)) : ZMod p) = a := (Finset.mem_filter.mp hx).2 i
    have hx_box :=
      (mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (e (Sum.inr i))
    have hdvd : (p : ℤ) ∣ (x (e (Sum.inr i)) - a₀) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simp [a₀, hx_res])
    have hmul := Int.mul_ediv_cancel' hdvd
    have ha_lt : a₀ < (p : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt a)
    have ha_nn : 0 ≤ a₀ := Int.natCast_nonneg _
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hYM : (Y : ℤ) ≤ (p : ℤ) * (M : ℤ) := by
      have h1 : Y ≤ p * M := by
        dsimp only [M]
        have := Nat.div_add_mod (Y + p - 1) p
        have := Nat.mod_lt (Y + p - 1) hp.pos
        omega
      exact_mod_cast h1
    refine ⟨by linarith, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have : (x (e (Sum.inr i)) - a₀) / (p : ℤ) ≤ -1 := by omega
      nlinarith
    · nlinarith
  have hmaps_sigma : ∀ q ∈ pairSet, toSigma q ∈ uPairs.sigma wPairsOf := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq1 := (Finset.mem_product.mp hq'.1).1
    have hq2 := (Finset.mem_product.mp hq'.1).2
    have hshift := (powTuple_shift_eq_iff (-a₀)).mpr hq'.2
    have hsp1 := powTuple_splitFin hks_le (fun i => q.1 i + (-a₀))
    have hsp2 := powTuple_splitFin hks_le (fun i => q.2 i + (-a₀))
    rw [hsp1, hsp2] at hshift
    have hw1_eq : (fun i : Fin (s - k) => q.1 (e (Sum.inr i)) + (-a₀)) =
        fun i => (p : ℤ) * ((q.1 (e (Sum.inr i)) - a₀) / (p : ℤ)) := by
      ext i; linarith [(hdiv_w q.1 hq1 i).1]
    have hw2_eq : (fun i : Fin (s - k) => q.2 (e (Sum.inr i)) + (-a₀)) =
        fun i => (p : ℤ) * ((q.2 (e (Sum.inr i)) - a₀) / (p : ℤ)) := by
      ext i; linarith [(hdiv_w q.2 hq2 i).1]
    have hcoord : ∀ j : Fin k,
        ((p : ℤ) ^ (j.val + 1)) *
          (powTuple k (fun i => (q.1 (e (Sum.inr i)) - a₀) / (p : ℤ)) j -
            powTuple k (fun i => (q.2 (e (Sum.inr i)) - a₀) / (p : ℤ)) j) =
          powTuple k (fun i => q.2 (e (Sum.inl i)) - a₀) j -
            powTuple k (fun i => q.1 (e (Sum.inl i)) - a₀) j := by
      intro j
      have hj := congr_fun hshift j
      simp only [Pi.add_apply] at hj
      rw [hw1_eq, hw2_eq] at hj
      have hmul_p : ∀ z : Fin (s - k) → ℤ,
          powTuple k (fun i => (p : ℤ) * z i) j =
            ((p : ℤ) ^ (j.val + 1)) * powTuple k z j := by
        intro z; simp only [powTuple, mul_pow, ← Finset.mul_sum]
      rw [hmul_p, hmul_p] at hj
      have hsub1 : (fun i : Fin k => q.1 (e (Sum.inl i)) + -a₀) =
          fun i => q.1 (e (Sum.inl i)) - a₀ := by ext i; ring
      have hsub2 : (fun i : Fin k => q.2 (e (Sum.inl i)) + -a₀) =
          fun i => q.2 (e (Sum.inl i)) - a₀ := by ext i; ring
      rw [hsub1, hsub2] at hj
      linarith
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i =>
          (mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1) _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2⟩
      · refine Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i =>
          (mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1) _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2⟩
      · intro j
        exact ⟨_, (hcoord j).symm⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_boxSet.mpr fun i =>
        (hdiv_w q.1 hq1 i).2, mem_boxSet.mpr fun i => (hdiv_w q.2 hq2 i).2⟩, ?_⟩
      ext j
      simp only [Pi.sub_apply, diffOf, toSigma]
      rw [← hcoord j,
        Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  have hinj_sigma : Set.InjOn toSigma (pairSet : Set ((Fin s → ℤ) × (Fin s → ℤ))) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1
    have hq₁2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).2
    have hq₂1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1
    have hq₂2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).2
    have h1 : (toSigma q₁).1 = (toSigma q₂).1 := congr_arg Sigma.fst heq
    have h2 : (toSigma q₁).2 = (toSigma q₂).2 := by
      simpa using congr_arg Sigma.snd heq
    simp only [toSigma, Prod.mk.injEq] at h1 h2
    ext i
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congr_fun h1.1 j
      · have hw := congr_fun h2.1 j
        have hd1 := (hdiv_w q₁.1 hq₁1 j).1
        have hd2 := (hdiv_w q₂.1 hq₂1 j).1
        rw [hw] at hd1
        linarith
    · obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congr_fun h1.2 j
      · have hw := congr_fun h2.2 j
        have hd1 := (hdiv_w q₁.2 hq₁2 j).1
        have hd2 := (hdiv_w q₂.2 hq₂2 j).1
        rw [hw] at hd1
        linarith
  have huPairs_card : uPairs.card ≤ Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
    let uFiber : (Fin k → ℤ) → Finset (Fin k → ℤ) := fun u =>
      (distinctBox k Y p).filter fun u' =>
        ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣
          (powTuple k (fun i => u' i - a₀) j - powTuple k (fun i => u i - a₀) j)
    have hcard_u : uPairs.card = ∑ u ∈ distinctBox k Y p, (uFiber u).card := by
      have heq : uPairs =
          (distinctBox k Y p).biUnion fun u => (uFiber u).image (fun u' => (u, u')) := by
        ext uu
        simp only [uPairs, uFiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hu1, hu2⟩, hd⟩
          exact ⟨uu.1, hu1, uu.2, ⟨hu2, hd⟩, rfl⟩
        · rintro ⟨u, hu, u', ⟨hu', hd⟩, rfl⟩
          exact ⟨⟨hu, hu'⟩, hd⟩
      have hdisj : Set.PairwiseDisjoint (distinctBox k Y p : Set (Fin k → ℤ))
          (fun u => (uFiber u).image (fun u' => (u, u'))) := by
        intro u₁ _ u₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro uu h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
      conv_lhs => rw [heq]
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun u _ =>
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hfiber_le : ∀ u ∈ distinctBox k Y p,
        (uFiber u).card ≤ k.factorial * p ^ (k * (k - 1) / 2) := by
      intro u _
      let c : Fin k → ℤ := powTuple k (fun i => u i - a₀)
      let toLinnik : (Fin k → ℤ) → (Fin k → Fin (p ^ k)) := fun u' i =>
        ⟨((u' i - a₀) % ((p : ℤ) ^ k)).toNat, by
          have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
          have hnn : 0 ≤ (u' i - a₀) % ((p : ℤ) ^ k) := Int.emod_nonneg _ hpk_pos.ne'
          have hlt : (u' i - a₀) % ((p : ℤ) ^ k) < (p : ℤ) ^ k := Int.emod_lt_of_pos _ hpk_pos
          have hto : (((u' i - a₀) % ((p : ℤ) ^ k)).toNat : ℤ) = (u' i - a₀) % ((p : ℤ) ^ k) :=
            Int.toNat_of_nonneg hnn
          have hlt' : (((u' i - a₀) % ((p : ℤ) ^ k)).toNat : ℤ) < ((p ^ k : ℕ) : ℤ) := by
            push_cast; linarith
          exact Int.ofNat_lt.mp hlt'⟩
      have hmaps_L : ∀ u' ∈ uFiber u, toLinnik u' ∈ linnikSols p k k c := by
        intro u' hu'
        have hu'_f := Finset.mem_filter.mp hu'
        have hu'_d := Finset.mem_filter.mp hu'_f.1
        have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
        have hmod_int : ∀ i : Fin k,
            ((toLinnik u' i).val : ℤ) = (u' i - a₀) % ((p : ℤ) ^ k) := fun i =>
          Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')
        have hdvd_pk : ∀ i : Fin k,
            ((p : ℤ) ^ k) ∣ (((toLinnik u' i).val : ℤ) - (u' i - a₀)) := by
          intro i
          rw [hmod_int i]
          have hdiv := Int.emod_add_mul_ediv (u' i - a₀) ((p : ℤ) ^ k)
          refine ⟨-((u' i - a₀) / (p : ℤ) ^ k), ?_⟩
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i₁ i₂ heq
          have hmod_p : ∀ i : Fin k,
              (((toLinnik u' i).val : ℕ) : ZMod p) = (u' i : ZMod p) - a := by
            intro i
            have hd : (p : ℤ) ∣ (((toLinnik u' i).val : ℤ) - (u' i - a₀)) :=
              dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hdvd_pk i)
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
            simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at h0
            simpa [a₀] using h0
          dsimp only at heq
          rw [hmod_p i₁, hmod_p i₂] at heq
          exact hu'_d.2 (sub_left_inj.mp heq)
        · intro j
          have hmin : min (j.val + 1) k = j.val + 1 := by omega
          rw [hmin]
          have hd_diff : ((p : ℤ) ^ (j.val + 1)) ∣
              ((∑ i : Fin k, ((toLinnik u' i).val : ℤ) ^ (j.val + 1)) -
                powTuple k (fun i => u' i - a₀) j) := by
            simp only [powTuple, ← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun i _ => ?_
            have hbase : ((p : ℤ) ^ (j.val + 1)) ∣ (((toLinnik u' i).val : ℤ) - (u' i - a₀)) :=
              dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hdvd_pk i)
            exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ _)
          have hsum := dvd_add hd_diff (hu'_f.2 j)
          have heq_sub :
              ((∑ i : Fin k, ((toLinnik u' i).val : ℤ) ^ (j.val + 1)) -
                  powTuple k (fun i => u' i - a₀) j) +
                (powTuple k (fun i => u' i - a₀) j - powTuple k (fun i => u i - a₀) j) =
              (∑ i : Fin k, ((toLinnik u' i).val : ℤ) ^ (j.val + 1)) - c j := by
            dsimp only [c]; ring
          rwa [heq_sub] at hsum
      have hinj_L : Set.InjOn toLinnik (uFiber u : Set (Fin k → ℤ)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hb₁ := mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
        have hb₂ := mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
        have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
        ext i
        have hv : (toLinnik u₁ i).val = (toLinnik u₂ i).val :=
          congr_arg Fin.val (congr_fun heq i)
        have hm : (u₁ i - a₀) % ((p : ℤ) ^ k) = (u₂ i - a₀) % ((p : ℤ) ^ k) := by
          have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (u₁ i - a₀) hpk_pos.ne')
          have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (u₂ i - a₀) hpk_pos.ne')
          have h3 : (((u₁ i - a₀) % ((p : ℤ) ^ k)).toNat : ℤ) =
              (((u₂ i - a₀) % ((p : ℤ) ^ k)).toNat : ℤ) := by exact_mod_cast hv
          linarith
        have hdvd : ((p : ℤ) ^ k) ∣ (u₁ i - u₂ i) := by
          have h1 := Int.emod_add_mul_ediv (u₁ i - a₀) ((p : ℤ) ^ k)
          have h2 := Int.emod_add_mul_ediv (u₂ i - a₀) ((p : ℤ) ^ k)
          refine ⟨(u₁ i - a₀) / (p : ℤ) ^ k - (u₂ i - a₀) / (p : ℤ) ^ k, ?_⟩
          linarith
        rcases hdvd with ⟨q, hq⟩
        have hlt1 : u₁ i < (p : ℤ) ^ k := lt_of_lt_of_le (hb₁ i).2 (by exact_mod_cast hYp)
        have hlt2 : u₂ i < (p : ℤ) ^ k := lt_of_lt_of_le (hb₂ i).2 (by exact_mod_cast hYp)
        have hnn1 := (hb₁ i).1
        have hnn2 := (hb₂ i).1
        have hq0 : q = 0 := by
          by_contra hqne
          rcases lt_or_gt_of_ne hqne with hql | hqg
          · have : q ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ q := by omega
            nlinarith
        subst hq0; linarith
      calc
        (uFiber u).card = ((uFiber u).image toLinnik).card :=
          (Finset.card_image_of_injOn hinj_L).symm
        _ ≤ (linnikSols p k k c).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_L)
        _ ≤ k.factorial * p ^ (k * (k - 1) / 2) := card_linnikSols hp hpk hk le_rfl c
    rw [hcard_u]
    calc
      ∑ u ∈ distinctBox k Y p, (uFiber u).card
          ≤ ∑ _u ∈ distinctBox k Y p, k.factorial * p ^ (k * (k - 1) / 2) :=
            Finset.sum_le_sum hfiber_le
      _ = (distinctBox k Y p).card * (k.factorial * p ^ (k * (k - 1) / 2)) := by simp
      _ ≤ (boxSet k Y).card * (k.factorial * p ^ (k * (k - 1) / 2)) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by rw [card_boxSet]
  calc
    JSet W_a k = pairSet.card := rfl
    _ = (pairSet.image toSigma).card := (Finset.card_image_of_injOn hinj_sigma).symm
    _ ≤ (uPairs.sigma wPairsOf).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_sigma)
    _ = ∑ uu ∈ uPairs, (wPairsOf uu).card := Finset.card_sigma uPairs wPairsOf
    _ ≤ ∑ _uu ∈ uPairs, J (s - k) k M :=
          Finset.sum_le_sum fun uu _ => diffCount_le_JSet (boxSet (s - k) M) (diffOf uu)
    _ = uPairs.card * J (s - k) k M := by simp
    _ ≤ Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k M :=
          Nat.mul_le_mul_right _ huPairs_card

/-- Well-spaced reduction bound: for prime `p > k`, `k < s`, `Y ≤ p ^ k`:
`JSet (wellSpacedSet s k Y p) k ≤
  (s.choose k)^2 * k! * p^(2*(s-k) + k*(k-1)/2) * Y^k * J (s - k) k ⌈Y / p⌉`. -/
lemma JSet_wellSpaced_le {s k Y p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk : k < p)
    (hks : k < s) (hYp : Y ≤ p ^ k) :
    JSet (wellSpacedSet s k Y p) k ≤
      (s.choose k) ^ 2 * k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) *
        Y ^ k * J (s - k) k ((Y + p - 1) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let M := (Y + p - 1) / p
  have hW0_final :
      JSet (wellSpacedHead hks.le Y p) k ≤
        k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) * Y ^ k * J (s - k) k M := by
    calc
      JSet (wellSpacedHead hks.le Y p) k
          ≤ p ^ (2 * (s - k) - 1) *
              ∑ a : ZMod p, JSet (wellSpacedHeadRes hks.le Y p a) k :=
            JSet_wellSpacedHead_le_sum hks
      _ ≤ p ^ (2 * (s - k) - 1) *
            ∑ _a : ZMod p, (Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k M) :=
          Nat.mul_le_mul_left _
            (Finset.sum_le_sum fun a _ => JSet_wellSpacedHeadRes_le hp hk hpk hks hYp a)
      _ = p ^ (2 * (s - k) - 1) * p *
            (Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k M) := by
          simp [ZMod.card, mul_assoc]
      _ = k.factorial * (p ^ (2 * (s - k)) * p ^ (k * (k - 1) / 2)) * Y ^ k * J (s - k) k M := by
          have hpow : p ^ (2 * (s - k) - 1) * p = p ^ (2 * (s - k)) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hpow]; ring
      _ = k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) * Y ^ k * J (s - k) k M := by
          rw [← pow_add]
  calc
    JSet (wellSpacedSet s k Y p) k
        ≤ (s.choose k) ^ 2 * JSet (wellSpacedHead hks.le Y p) k := JSet_wellSpaced_le_head hks
    _ ≤ (s.choose k) ^ 2 *
          (k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) * Y ^ k * J (s - k) k M) :=
        Nat.mul_le_mul_left _ hW0_final
    _ = (s.choose k) ^ 2 * k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) *
          Y ^ k * J (s - k) k M := by ring

/-! ## Section 6: Main Theorem — Vinogradov's Mean Value Theorem -/

/-- Auxiliary Vinogradov exponent `Δ(k, l) = (k(k + 1)/2) * (1 - (1 - 1/k)^l)`. -/
def vmvDelta (k l : ℕ) : ℝ :=
  ((k * (k + 1) : ℝ) / 2) * (1 - (1 - 1 / (k : ℝ)) ^ l)

/-- Auxiliary Vinogradov step constant `B(s, k) = 4 * (128 * k)^(2s) * s^(2k)`. -/
def vmvConst (s k : ℕ) : ℝ :=
  4 * (128 * (k : ℝ)) ^ (2 * s) * (s : ℝ) ^ (2 * k)

lemma vmvDelta_nonneg {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : 0 ≤ vmvDelta k l := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk_pos]; linarith
  have h1_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
  have h2 : (1 - 1 / (k : ℝ)) ^ l ≤ 1 := pow_le_one₀ h1 h1_le
  unfold vmvDelta
  have : 0 ≤ ((k * (k + 1) : ℝ) / 2) := by positivity
  nlinarith

lemma vmvDelta_le_sq {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : vmvDelta k l ≤ (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk_pos]; linarith
  have hpow : 0 ≤ (1 - 1 / (k : ℝ)) ^ l := pow_nonneg h1 l
  unfold vmvDelta
  nlinarith

lemma vmvDelta_succ {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    vmvDelta k (l + 1) = ((k : ℝ) + 1) / 2 + (1 - 1 / (k : ℝ)) * vmvDelta k l := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold vmvDelta
  rw [pow_succ]
  field_simp [hk_pos.ne']
  ring

lemma vmvConst_ge_one {s k : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) : 1 ≤ vmvConst s k := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ (128 * (k : ℝ)) ^ (2 * s) := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) := one_le_pow₀ hs_ge1
  unfold vmvConst
  nlinarith

lemma vmvConst_mono_s {s₁ s₂ k : ℕ} (hk : 2 ≤ k) (hs : s₁ ≤ s₂) :
    vmvConst s₁ k ≤ vmvConst s₂ k := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold vmvConst
  have h1 : (128 * (k : ℝ)) ^ (2 * s₁) ≤ (128 * (k : ℝ)) ^ (2 * s₂) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (s₁ : ℝ) ^ (2 * k) ≤ (s₂ : ℝ) ^ (2 * k) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _
  gcongr

lemma vinogradov_mvt_wellSpaced_step {k l s Y p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : k < p) (hs : k * (l + 1) + k ^ 2 ≤ s) (hY : 1 ≤ Y) (hYp : Y ≤ p ^ k)
    (hp_upper : (p : ℝ) ≤ 4 * (Y : ℝ) ^ (1 / (k : ℝ)))
    (hM_upper : (((Y + p - 1) / p : ℕ) : ℝ) ≤ 2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ)))
    (hih : (J (s - k) k ((Y + p - 1) / p) : ℝ) ≤
      (vmvConst (s - k) k) ^ l * (k : ℝ) ^ (k ^ 3) *
        (((Y + p - 1) / p : ℕ) : ℝ) ^ ((2 * ((s - k : ℕ) : ℝ)) - vmvDelta k l)) :
    2 * (JSet (wellSpacedSet s k Y p) k : ℝ) ≤
      (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
        (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hs_ge_k2 : k ^ 2 ≤ s := by nlinarith
  have hks_lt : k < s := by nlinarith
  have hks_le : k ≤ s := hks_lt.le
  set M := (Y + p - 1) / p
  have hM_ge1 : 1 ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_ge1
  set e_p : ℕ := 2 * (s - k) + k * (k - 1) / 2
  have hws_nat := JSet_wellSpaced_le hp (by omega) hpk hks_lt hYp
  have hchoose_fact : ((s.choose k) ^ 2 * k.factorial : ℝ) ≤ (s : ℝ) ^ (2 * k) := by
    have h1 : s.choose k * k.factorial ≤ s ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow s k
    have h2 : s.choose k ≤ s ^ k := Nat.choose_le_pow s k
    have h3 : (s.choose k) ^ 2 * k.factorial ≤ s ^ (2 * k) := by
      calc
        (s.choose k) ^ 2 * k.factorial = s.choose k * (s.choose k * k.factorial) := by ring
        _ ≤ s ^ k * s ^ k := Nat.mul_le_mul h2 h1
        _ = s ^ (2 * k) := by rw [← pow_add, two_mul]
    exact_mod_cast h3
  have h2ep : 2 * e_p ≤ 5 * s := by
    have h1 : 2 * (k * (k - 1) / 2) ≤ k ^ 2 := by
      have h2 := Nat.div_mul_le_self (k * (k - 1)) 2
      have h3 : k * (k - 1) ≤ k ^ 2 := by nlinarith [Nat.sub_le k 1]
      omega
    dsimp only [e_p]
    omega
  have hep_eq : (e_p : ℝ) = 2 * ((s : ℝ) - (k : ℝ)) + ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
    rcases two_dvd_mul_pred k with ⟨q, hq⟩
    have hdiv : k * (k - 1) / 2 = q := by omega
    have hq_nat : 2 * q = k * (k - 1) := hq.symm
    have hqr : (2 : ℝ) * (q : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h1 : ((2 * q : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hq_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one] at h1
      exact h1
    dsimp only [e_p]
    rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hks_le]
    linarith
  have hp_pow : (p : ℝ) ^ e_p ≤ (4 : ℝ) ^ e_p * (Y : ℝ) ^ ((e_p : ℝ) / (k : ℝ)) := by
    calc
      (p : ℝ) ^ e_p ≤ (4 * (Y : ℝ) ^ (1 / (k : ℝ))) ^ e_p :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hp_upper e_p
      _ = (4 : ℝ) ^ e_p * ((Y : ℝ) ^ (1 / (k : ℝ))) ^ e_p := mul_pow _ _ _
      _ = (4 : ℝ) ^ e_p * (Y : ℝ) ^ ((e_p : ℝ) / (k : ℝ)) := by
        congr 1
        rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / (k : ℝ))) e_p, ← Real.rpow_mul hY_pos.le,
          one_div_mul_eq_div]
  set e_M : ℝ := 2 * ((s - k : ℕ) : ℝ) - vmvDelta k l
  have heM_nn : 0 ≤ e_M := by
    have h1 := vmvDelta_le_sq hk l
    have h2 : k ^ 2 ≤ s - k := by
      have hmul : k * (l + 1) = k * l + k := by ring
      omega
    have h2r : (k : ℝ) ^ 2 ≤ ((s - k : ℕ) : ℝ) := by exact_mod_cast h2
    dsimp only [e_M]; linarith
  have heM_le : e_M ≤ (2 * s : ℕ) := by
    have hΔ := vmvDelta_nonneg hk l
    have hsub : ((s - k : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s k
    dsimp only [e_M]; push_cast; linarith
  have hM_pow : (M : ℝ) ^ e_M ≤ (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M) := by
    calc
      (M : ℝ) ^ e_M ≤ (2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_M :=
        Real.rpow_le_rpow hM_pos.le hM_upper heM_nn
      _ = (2 : ℝ) ^ e_M * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_M :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_M := by
        gcongr
        norm_num
      _ = (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M) := by
        rw [Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
  have hY_exp :
      (e_p : ℝ) / (k : ℝ) + (k : ℝ) + (1 - 1 / (k : ℝ)) * e_M =
        (2 * s : ℝ) - vmvDelta k (l + 1) := by
    rw [vmvDelta_succ hk l, hep_eq]
    dsimp only [e_M]
    rw [Nat.cast_sub hks_le]
    field_simp [hk_pos.ne']
    ring
  have hconst_ws :
      2 * (s : ℝ) ^ (2 * k) * (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s) ≤ vmvConst s k / 2 := by
    have h4_le : (4 : ℝ) ^ e_p ≤ (2 : ℝ) ^ (5 * s) := by
      have h1 : (4 : ℝ) ^ e_p = (2 : ℝ) ^ (2 * e_p) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) h2ep
    have h42 : (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s) ≤ (128 * (k : ℝ)) ^ (2 * s) := by
      calc
        (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s)
            ≤ (2 : ℝ) ^ (5 * s) * (2 : ℝ) ^ (2 * s) :=
              mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = (2 : ℝ) ^ (7 * s) := by rw [← pow_add]; ring_nf
        _ = (128 : ℝ) ^ s := by
              rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_mul]
        _ ≤ (128 * (k : ℝ)) ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) s
        _ ≤ (128 * (k : ℝ)) ^ (2 * s) := pow_le_pow_right₀ (by linarith) (by omega)
    unfold vmvConst
    have hs2k_nn : 0 ≤ (s : ℝ) ^ (2 * k) := by positivity
    nlinarith
  have hB_nn : 0 ≤ vmvConst s k := le_trans zero_le_one (vmvConst_ge_one hk (by omega))
  have hB_pow : (vmvConst (s - k) k) ^ l ≤ (vmvConst s k) ^ l :=
    pow_le_pow_left₀ (by unfold vmvConst; positivity) (vmvConst_mono_s hk (Nat.sub_le s k)) l
  have hJ_bound : (J (s - k) k M : ℝ) ≤
      (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
        ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)) := by
    calc
      (J (s - k) k M : ℝ)
          ≤ (vmvConst (s - k) k) ^ l * (k : ℝ) ^ (k ^ 3) * (M : ℝ) ^ e_M := hih
      _ ≤ (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)) := by
          gcongr
  have hws_real : (JSet (wellSpacedSet s k Y p) k : ℝ) ≤
      ((s.choose k) ^ 2 * k.factorial : ℝ) * (p : ℝ) ^ e_p * (Y : ℝ) ^ k *
        (J (s - k) k M : ℝ) := by exact_mod_cast hws_nat
  calc
    2 * (JSet (wellSpacedSet s k Y p) k : ℝ)
        ≤ 2 * (((s.choose k) ^ 2 * k.factorial : ℝ) * (p : ℝ) ^ e_p * (Y : ℝ) ^ k *
            (J (s - k) k M : ℝ)) := by linarith
    _ ≤ 2 * ((s : ℝ) ^ (2 * k) * ((4 : ℝ) ^ e_p * (Y : ℝ) ^ ((e_p : ℝ) / (k : ℝ))) *
          (Y : ℝ) ^ (k : ℝ) *
          ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)))) := by
          rw [Real.rpow_natCast]
          gcongr
    _ = (2 * (s : ℝ) ^ (2 * k) * (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          ((Y : ℝ) ^ ((e_p : ℝ) / (k : ℝ)) * (Y : ℝ) ^ (k : ℝ) *
            (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)) := by ring
    _ = (2 * (s : ℝ) ^ (2 * k) * (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
          rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos, hY_exp]
    _ ≤ (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
          gcongr

lemma vinogradov_mvt_singular_step {k l s Y p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : k < p) (hs : k * (l + 1) + k ^ 2 ≤ s) (hY : 1 ≤ Y)
    (hp_upper : (p : ℝ) ≤ 4 * (Y : ℝ) ^ (1 / (k : ℝ)))
    (hM_upper : (((Y + p - 1) / p : ℕ) : ℝ) ≤ 2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ)))
    (hih : (J s k ((Y + p - 1) / p) : ℝ) ≤
      (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
        (((Y + p - 1) / p : ℕ) : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) :
    2 * (JSet (singularSet s k Y p) k : ℝ) ≤
      (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
        (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
  have hY_ge1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hs_ge_k2 : k ^ 2 ≤ s := by nlinarith
  have hs_pos : 0 < s := by nlinarith
  have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_pos
  set M := (Y + p - 1) / p
  have hM_ge1 : 1 ≤ M := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_ge1
  have hsing_nat := JSet_singular_le (Y := Y) hs_pos (by omega) hpk.le
  have hB_nn : 0 ≤ vmvConst s k := le_trans zero_le_one (vmvConst_ge_one hk hs_pos)
  set e_Ms : ℝ := (2 * s : ℝ) - vmvDelta k l
  have heMs_nn : 0 ≤ e_Ms := by
    have h1 := vmvDelta_le_sq hk l
    have h2 : (k : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hs_ge_k2
    dsimp only [e_Ms]; linarith
  have heMs_le : e_Ms ≤ (2 * s : ℕ) := by
    have hΔ := vmvDelta_nonneg hk l
    dsimp only [e_Ms]; push_cast; linarith
  have hp_sing :
      (p : ℝ) ^ (2 * (k - 1)) ≤
        (4 : ℝ) ^ (2 * (k - 1)) * (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / (k : ℝ)) := by
    calc
      (p : ℝ) ^ (2 * (k - 1))
          ≤ (4 * (Y : ℝ) ^ (1 / (k : ℝ))) ^ (2 * (k - 1)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg p) hp_upper _
      _ = (4 : ℝ) ^ (2 * (k - 1)) * ((Y : ℝ) ^ (1 / (k : ℝ))) ^ (2 * (k - 1)) := mul_pow _ _ _
      _ = (4 : ℝ) ^ (2 * (k - 1)) * (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / (k : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / (k : ℝ))) (2 * (k - 1)),
              ← Real.rpow_mul hY_pos.le, one_div_mul_eq_div]
            congr 2
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hM_sing :
      (M : ℝ) ^ e_Ms ≤ (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms) := by
    calc
      (M : ℝ) ^ e_Ms ≤ (2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_Ms :=
        Real.rpow_le_rpow hM_pos.le hM_upper heMs_nn
      _ = (2 : ℝ) ^ e_Ms * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_Ms :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e_Ms := by
        gcongr
        norm_num
      _ = (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms) := by
        rw [Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]
  have hY_exp_sing :
      (2 * ((k : ℝ) - 1)) / (k : ℝ) + (1 - 1 / (k : ℝ)) * e_Ms ≤
        (2 * s : ℝ) - vmvDelta k (l + 1) := by
    rw [vmvDelta_succ hk l]
    dsimp only [e_Ms]
    have h4s : (k : ℝ) ^ 2 + 5 * (k : ℝ) - 4 ≤ 4 * (s : ℝ) := by
      have : (k : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hs_ge_k2
      nlinarith
    have hdiff :
        ((2 * s : ℝ) - (((k : ℝ) + 1) / 2 + (1 - 1 / (k : ℝ)) * vmvDelta k l)) -
          ((2 * ((k : ℝ) - 1)) / (k : ℝ) + (1 - 1 / (k : ℝ)) * ((2 * s : ℝ) - vmvDelta k l)) =
          (4 * (s : ℝ) - ((k : ℝ) ^ 2 + 5 * (k : ℝ) - 4)) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    have hnn : 0 ≤ (4 * (s : ℝ) - ((k : ℝ) ^ 2 + 5 * (k : ℝ) - 4)) / (2 * (k : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hconst_sing :
      2 * (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) ≤ vmvConst s k / 2 := by
    have hk_le_s : 2 * (k - 1) ≤ 2 * s := by
      have : k ≤ s := by nlinarith
      omega
    have h4_le : (4 : ℝ) ^ (2 * (k - 1)) ≤ (4 : ℝ) ^ (2 * s) :=
      pow_le_pow_right₀ (by norm_num) hk_le_s
    have hs2k_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) := one_le_pow₀ hs_ge1
    have hprod : (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) ≤
        (128 * (k : ℝ)) ^ (2 * s) := by
      calc
        (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)
            ≤ (4 : ℝ) ^ (2 * s) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) := by gcongr
        _ = (8 * (k : ℝ)) ^ (2 * s) := by
              have h42 : (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) = (8 : ℝ) ^ (2 * s) := by
                rw [← mul_pow]; norm_num
              rw [mul_pow, ← h42]; ring
        _ ≤ (128 * (k : ℝ)) ^ (2 * s) := pow_le_pow_left₀ (by positivity) (by linarith) _
    unfold vmvConst
    have hnn : 0 ≤ (128 * (k : ℝ)) ^ (2 * s) := by positivity
    nlinarith
  have hsing_real : (JSet (singularSet s k Y p) k : ℝ) ≤
      (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (J s k M : ℝ) := by
    have hcast : (JSet (singularSet s k Y p) k : ℝ) ≤
        ((p ^ (k - 1) * k ^ s) ^ 2 : ℝ) * (J s k M : ℝ) := by exact_mod_cast hsing_nat
    have hrew : ((p ^ (k - 1) * k ^ s) ^ 2 : ℝ) =
        (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) 2, mul_comm s 2]
    rwa [hrew] at hcast
  have hJ_bound : (J s k M : ℝ) ≤
      (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
        ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)) := by
    calc
      (J s k M : ℝ) ≤ (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) * (M : ℝ) ^ e_Ms := hih
      _ ≤ (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)) := by gcongr
  calc
    2 * (JSet (singularSet s k Y p) k : ℝ)
        ≤ 2 * ((p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (J s k M : ℝ)) := by linarith
    _ ≤ 2 * (((4 : ℝ) ^ (2 * (k - 1)) * (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / (k : ℝ))) *
          (k : ℝ) ^ (2 * s) *
          ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)))) := by gcongr
    _ = (2 * (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          ((Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / (k : ℝ)) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)) := by
          ring
    _ ≤ (2 * (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
          rw [← Real.rpow_add hY_pos]
          gcongr
    _ ≤ (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by gcongr

/-- **Vinogradov's Mean Value Theorem** (Iwaniec–Kowalski, Theorem 8.23):
for `k ≥ 2`, `l ≥ 0`, `s ≥ k * l + k^2`, and `Y ≥ 1`,
$$J_{s, k}(Y) \le (4 (128 k)^{2s} s^{2k})^l \, k^{k^3} \,
  Y^{2s - \frac{k(k+1)}{2}(1 - (1 - 1/k)^l)}.$$ -/
theorem vinogradov_mvt (k l s Y : ℕ) (hk : 2 ≤ k) (hs : k * l + k ^ 2 ≤ s) (hY : 1 ≤ Y) :
    (J s k Y : ℝ) ≤
      (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l) := by
  induction l generalizing s Y with
  | zero =>
    have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (k ^ 3) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    have hJ : (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := by exact_mod_cast J_le_pow s k Y
    simp only [vmvDelta, pow_zero, sub_self, mul_zero, sub_zero, one_mul]
    rw [show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    calc
      (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := hJ
      _ = 1 * (Y : ℝ) ^ (2 * s) := (one_mul _).symm
      _ ≤ (k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ (2 * s) :=
            mul_le_mul_of_nonneg_right hk_ge1 (pow_nonneg hY_pos.le _)
  | succ l ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
    have hY_ge1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hs_pos : 1 ≤ s := by nlinarith
    by_cases hY_small : Y < k ^ k
    · have hJ : (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := by exact_mod_cast J_le_pow s k Y
      have hY_le_kk : (Y : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast hY_small.le
      have hY_Δ : (Y : ℝ) ^ vmvDelta k (l + 1) ≤ (k : ℝ) ^ (k ^ 3) := by
        calc
          (Y : ℝ) ^ vmvDelta k (l + 1) ≤ (Y : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hY_ge1 ?_
            push_cast; exact vmvDelta_le_sq hk (l + 1)
          _ = (Y : ℝ) ^ (k ^ 2) := Real.rpow_natCast _ _
          _ ≤ ((k : ℝ) ^ k) ^ (k ^ 2) := pow_le_pow_left₀ hY_pos.le hY_le_kk _
          _ = (k : ℝ) ^ (k ^ 3) := by rw [← pow_mul]; ring
      have hsplit : (Y : ℝ) ^ (2 * s) =
          (Y : ℝ) ^ vmvDelta k (l + 1) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
        rw [← Real.rpow_add hY_pos, add_sub_cancel,
          show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      have hBl_ge1 : (1 : ℝ) ≤ (vmvConst s k) ^ (l + 1) := one_le_pow₀ (vmvConst_ge_one hk hs_pos)
      calc
        (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := hJ
        _ = (Y : ℝ) ^ vmvDelta k (l + 1) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := hsplit
        _ ≤ (k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) :=
              mul_le_mul_of_nonneg_right hY_Δ (Real.rpow_nonneg hY_pos.le _)
        _ = 1 * ((k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1))) :=
              (one_mul _).symm
        _ ≤ (vmvConst s k) ^ (l + 1) *
              ((k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1))) :=
              mul_le_mul_of_nonneg_right hBl_ge1 (by positivity)
        _ = (vmvConst s k) ^ (l + 1) * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by ring
    · push Not at hY_small
      let n : ℕ := ⌈(Y : ℝ) ^ (1 / (k : ℝ))⌉₊
      have hY_root_ge_k : (k : ℝ) ≤ (Y : ℝ) ^ (1 / (k : ℝ)) := by
        have h1 : ((k : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (Y : ℝ) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY_small) (by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
          mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
        exact h1
      have hn_ge_k : k ≤ n := by
        have : (k : ℝ) ≤ (n : ℝ) := le_trans hY_root_ge_k (Nat.le_ceil _)
        exact_mod_cast this
      have hn_ne0 : n ≠ 0 := by omega
      obtain ⟨p, hp_prime, hn_lt_p, hp_le_2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn_ne0
      have hpk : k < p := lt_of_le_of_lt hn_ge_k hn_lt_p
      have hY_root_lt_p : (Y : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn_lt_p)
      have hYp : Y ≤ p ^ k := by
        have h1 : ((Y : ℝ) ^ (1 / (k : ℝ))) ^ k ≤ (p : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hY_root_lt_p.le k
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le,
          one_div_mul_cancel hk_pos.ne', Real.rpow_one] at h1
        exact_mod_cast h1
      have hp_upper : (p : ℝ) ≤ 4 * (Y : ℝ) ^ (1 / (k : ℝ)) := by
        have hn_lt : (n : ℝ) < (Y : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hroot_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ (1 / (k : ℝ)) :=
          le_trans (by exact_mod_cast (by omega : 1 ≤ k)) hY_root_ge_k
        have hp2n : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp_le_2n
        linarith
      let M := (Y + p - 1) / p
      have hM_ge1 : 1 ≤ M := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by omega)
      have hM_upper : (M : ℝ) ≤ 2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        have hdiv_le : (M : ℝ) ≤ ((Y + p - 1 : ℕ) : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hp_prime.pos)]
          exact_mod_cast Nat.div_mul_le_self (Y + p - 1) p
        have hY_div_p : (Y : ℝ) / (p : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          rw [Real.rpow_sub hY_pos, Real.rpow_one]
          exact div_le_div_of_nonneg_left hY_pos.le (by positivity) hY_root_lt_p.le
        have h1_le : (1 : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / (k : ℝ)) :=
          Real.one_le_rpow hY_ge1
            (by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k))
        have hnum : ((Y + p - 1 : ℕ) : ℝ) ≤ (Y : ℝ) + (p : ℝ) := by
          have : Y + p - 1 ≤ Y + p := Nat.sub_le _ _
          exact_mod_cast this
        have h2 : ((Y + p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ (Y : ℝ) / (p : ℝ) + 1 := by
          have hp_pos' : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
          rw [← div_self hp_pos'.ne', ← add_div]
          exact div_le_div_of_nonneg_right hnum hp_pos'.le
        linarith
      have hsplit_J : (J s k Y : ℝ) ≤
          2 * (JSet (wellSpacedSet s k Y p) k : ℝ) + 2 * (JSet (singularSet s k Y p) k : ℝ) := by
        unfold J
        rw [boxSet_eq_wellSpaced_union_singular s k Y p]
        exact_mod_cast JSet_union_le (wellSpacedSet s k Y p) (singularSet s k Y p)
      have hWS := vinogradov_mvt_wellSpaced_step hk hp_prime hpk hs hY hYp hp_upper hM_upper
        (ih (s - k) M (by
          have hmul : k * (l + 1) = k * l + k := by ring
          have hadd : k * l + k ^ 2 + k ≤ s := by linarith
          exact Nat.le_sub_of_add_le hadd) hM_ge1)
      have hSing := vinogradov_mvt_singular_step hk hp_prime hpk hs hY hp_upper hM_upper
        (ih s M (by have : k * l ≤ k * (l + 1) := Nat.mul_le_mul_left k (Nat.le_succ l); omega)
          hM_ge1)
      calc
        (J s k Y : ℝ)
            ≤ 2 * (JSet (wellSpacedSet s k Y p) k : ℝ) + 2 * (JSet (singularSet s k Y p) k : ℝ) :=
              hsplit_J
        _ ≤ (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) +
            (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := add_le_add hWS hSing
        _ = (vmvConst s k) ^ (l + 1) * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
              rw [pow_succ]; ring

end SingmastersConjecture.Prerequisites
