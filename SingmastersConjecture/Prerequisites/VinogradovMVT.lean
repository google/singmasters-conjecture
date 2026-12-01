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

Proves `vinogradov_mvt` unconditionally via finite Fourier orthogonality and Linnik congruences.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace SingmastersConjecture.Prerequisites

/-- Weighted power-mean inequality on finite sums. -/
lemma pow_sum_mul_le_sum_pow_mul_sum_pow {ι : Type*} (I : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∀ i ∈ I, 0 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ I, w i * a i) ^ n ≤ (∑ i ∈ I, w i) ^ (n - 1) * ∑ i ∈ I, w i * (a i) ^ n := by
  by_cases hW : ∑ i ∈ I, w i = 0
  · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW
    have h1 : ∑ i ∈ I, w i * a i = 0 := Finset.sum_eq_zero fun i hi => by simp [hw0 i hi]
    have h2 : ∑ i ∈ I, w i * (a i) ^ n = 0 := Finset.sum_eq_zero fun i hi => by simp [hw0 i hi]
    rw [hW, h1, h2, zero_pow (by omega), mul_zero]
  · set W := ∑ i ∈ I, w i
    have hWp : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hW)
    have hm := mul_le_mul_of_nonneg_left
      (Real.pow_arith_mean_le_arith_mean_pow I (fun i => w i / W) a
        (fun i hi => div_nonneg (hw i hi) hWp.le)
        (by rw [← Finset.sum_div, div_self hWp.ne']) ha n)
      (pow_nonneg hWp.le n)
    have hpow : W ^ n = W ^ (n - 1) * W := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    have hl : W ^ n * (∑ i ∈ I, w i / W * a i) ^ n = (∑ i ∈ I, w i * a i) ^ n := by
      rw [← mul_pow, Finset.mul_sum]
      exact congrArg (· ^ n) (Finset.sum_congr rfl fun i _ => by field_simp [hWp.ne'])
    have hr : W ^ n * ∑ i ∈ I, w i / W * (a i) ^ n = W ^ (n - 1) * ∑ i ∈ I, w i * (a i) ^ n := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hpow]; field_simp [hWp.ne']
    rwa [hl, hr] at hm

/-- Uniform power-mean inequality `(∑ i ∈ I, a i)^n ≤ I.card^(n - 1) * ∑ i ∈ I, (a i)^n`. -/
lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ I, a i) ^ n ≤ (I.card : ℝ) ^ (n - 1) * ∑ i ∈ I, (a i) ^ n := by
  simpa using pow_sum_mul_le_sum_pow_mul_sum_pow I (fun _ => 1) a (fun _ _ => zero_le_one) ha hn

lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (I : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ I, a i) ^ 2 ≤ I.card * ∑ i ∈ I, (a i) ^ 2 := by
  have h := pow_sum_le_card_mul_sum_pow I (fun i => (a i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (n := 2) (by omega)
  norm_num at h; exact_mod_cast h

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
    x ∈ boxSet s Y ↔ ∀ i : Fin s, 0 ≤ x i ∧ x i < (Y : ℤ) := by simp [boxSet]

lemma card_boxSet (s Y : ℕ) : (boxSet s Y).card = Y ^ s := by simp [boxSet, Fintype.card_piFinset]

lemma JSet_mono {s k : ℕ} {A B : Finset (Fin s → ℤ)} (hAB : A ⊆ B) : JSet A k ≤ JSet B k :=
  Finset.card_le_card fun _ hp => by
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hAB hp.1.1, hAB hp.1.2⟩, hp.2⟩

lemma JSet_le_card_sq {s k : ℕ} (A : Finset (Fin s → ℤ)) : JSet A k ≤ A.card ^ 2 := by
  simpa [JSet, sq, Finset.card_product] using Finset.card_filter_le (A ×ˢ A) _

lemma J_le_pow (s k Y : ℕ) : J s k Y ≤ Y ^ (2 * s) := by
  simpa [J, card_boxSet, ← pow_mul, mul_comm] using JSet_le_card_sq (boxSet s Y)

private lemma card_eq_sum_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    S.card = ∑ b ∈ T, (S.filter fun x => f x = b).card := by
  classical
  have heq : S = T.biUnion fun b => S.filter fun x => f x = b := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx => ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  conv_lhs => rw [heq]
  exact Finset.card_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma JSet_eq_sum_repCount_sq {s k : ℕ} (A : Finset (Fin s → ℤ))
    {H : Finset (Fin k → ℤ)} (hH : A.image (powTuple k) ⊆ H) :
    JSet A k = ∑ h ∈ H, (repCount A k h) ^ 2 := by
  rw [JSet, card_eq_sum_fiber _ H (fun p => powTuple k p.1) fun p hp =>
    hH (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hprod : (((A ×ˢ A).filter fun p => powTuple k p.1 = powTuple k p.2).filter
      fun p => powTuple k p.1 = h) =
      (A.filter fun x => powTuple k x = h) ×ˢ (A.filter fun x => powTuple k x = h) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h12⟩, hh⟩ => ⟨⟨h1, hh⟩, ⟨h2, h12.symm.trans hh⟩⟩,
      fun ⟨⟨h1, hh1⟩, ⟨h2, hh2⟩⟩ => ⟨⟨⟨h1, h2⟩, hh1.trans hh2.symm⟩, hh1⟩⟩
  rw [hprod, Finset.card_product, sq, repCount]

/-- Shifted power-sum correlation bound via `2ab ≤ a^2 + b^2`. -/
lemma diffCount_le_JSet {s k : ℕ} (A : Finset (Fin s → ℤ)) (d : Fin k → ℤ) :
    ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card ≤ JSet A k := by
  let H₀ := A.image (powTuple k)
  let H := H₀ ∪ H₀.image (· - d)
  have hcount : ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card =
      ∑ h ∈ H, repCount A k (h + d) * repCount A k h := by
    rw [card_eq_sum_fiber _ H (fun p => powTuple k p.2) fun p hp => Finset.subset_union_left
      (Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hp : (((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).filter
        fun p => powTuple k p.2 = h) =
        (A.filter fun x => powTuple k x = h + d) ×ˢ (A.filter fun y => powTuple k y = h) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨h1, h2⟩, hs⟩, hh⟩ =>
          ⟨⟨h1, by rw [← hs, hh, add_comm h, sub_add_cancel]⟩, ⟨h2, hh⟩⟩,
        fun ⟨⟨h1, hh1⟩, ⟨h2, hh2⟩⟩ => ⟨⟨⟨h1, h2⟩, by rw [hh1, hh2, add_sub_cancel_left]⟩, hh2⟩⟩
    rw [hp, Finset.card_product, repCount, repCount]
  have hshift : ∑ h ∈ H, (repCount A k (h + d)) ^ 2 = JSet A k := by
    have hH' : H₀ ⊆ H.image (· + d) := fun u hu => Finset.mem_image.mpr
      ⟨u - d, Finset.subset_union_right (Finset.mem_image_of_mem _ hu), sub_add_cancel u d⟩
    rw [JSet_eq_sum_repCount_sq A hH', Finset.sum_image fun a _ b _ hab => add_right_cancel hab]
  suffices 2 * ((A ×ˢ A).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card ≤
      2 * JSet A k by omega
  rw [hcount, Finset.mul_sum]
  calc ∑ h ∈ H, 2 * (repCount A k (h + d) * repCount A k h)
    _ ≤ ∑ h ∈ H, ((repCount A k (h + d)) ^ 2 + (repCount A k h) ^ 2) :=
        Finset.sum_le_sum fun h _ => by
          zify; nlinarith [sq_nonneg ((repCount A k (h + d) : ℤ) - repCount A k h)]
    _ = 2 * JSet A k := by
        rw [Finset.sum_add_distrib, hshift, ← JSet_eq_sum_repCount_sq A Finset.subset_union_left,
          two_mul]

/-- Cauchy–Schwarz bound for a finite union of subsets. -/
lemma JSet_biUnion_le {ι : Type*} {s k : ℕ} (I : Finset ι) (f : ι → Finset (Fin s → ℤ)) :
    JSet (I.biUnion f) k ≤ I.card * ∑ i ∈ I, JSet (f i) k := by
  let H := (I.biUnion f).image (powTuple k)
  rw [JSet_eq_sum_repCount_sq (I.biUnion f) subset_rfl]
  have hrep (h : Fin k → ℤ) : repCount (I.biUnion f) k h ≤ ∑ i ∈ I, repCount (f i) k h := by
    have heq : ((I.biUnion f).filter fun x => powTuple k x = h) =
        I.biUnion fun i => (f i).filter fun x => powTuple k x = h := by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨a, ha, hx⟩, hh⟩ => ⟨a, ha, hx, hh⟩, fun ⟨a, ha, hx, hh⟩ => ⟨⟨a, ha, hx⟩, hh⟩⟩
    simpa [repCount, heq] using Finset.card_biUnion_le
  calc ∑ h ∈ H, (repCount (I.biUnion f) k h) ^ 2
    _ ≤ ∑ h ∈ H, I.card * ∑ i ∈ I, (repCount (f i) k h) ^ 2 :=
        Finset.sum_le_sum fun h _ => (Nat.pow_le_pow_left (hrep h) 2).trans
          (sq_sum_le_card_mul_sum_sq_nat I fun i => repCount (f i) k h)
    _ = I.card * ∑ i ∈ I, ∑ h ∈ H, (repCount (f i) k h) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = I.card * ∑ i ∈ I, JSet (f i) k := congrArg (I.card * ·) <| Finset.sum_congr rfl fun i hi =>
        (JSet_eq_sum_repCount_sq (f i)
          (Finset.image_subset_image (Finset.subset_biUnion_of_mem f hi))).symm

lemma JSet_union_le {s k : ℕ} (A B : Finset (Fin s → ℤ)) :
    JSet (A ∪ B) k ≤ 2 * JSet A k + 2 * JSet B k := by
  let f : Bool → Finset (Fin s → ℤ) := fun b => if b then A else B
  have hu : A ∪ B = (Finset.univ : Finset Bool).biUnion f := by ext; simp [f]
  have h := JSet_biUnion_le (k := k) Finset.univ f
  rw [← hu, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool] at h
  simp only [f, Bool.false_eq_true, ↓reduceIte] at h; omega

/-- Translation invariance of power-sum tuples. -/
lemma powTuple_shift_eq {k s : ℕ} {x y : Fin s → ℤ} (c : ℤ)
    (h : powTuple k x = powTuple k y) :
    powTuple k (fun i => x i + c) = powTuple k (fun i => y i + c) := by
  ext j; simp only [powTuple]
  have hexp (z : Fin s → ℤ) : ∑ i : Fin s, (z i + c) ^ (j.val + 1) =
      ∑ m ∈ Finset.range (j.val + 2),
        c ^ (j.val + 1 - m) * ((j.val + 1).choose m : ℤ) * ∑ i : Fin s, (z i) ^ m := by
    simp_rw [add_pow, Finset.sum_comm (t := Finset.range (j.val + 2)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp x, hexp y]
  refine Finset.sum_congr rfl fun m hm => congrArg _ ?_
  rcases m with _ | m'
  · simp
  · exact congr_fun h ⟨m', by have := Finset.mem_range.mp hm; omega⟩

lemma powTuple_shift_eq_iff {k s : ℕ} {x y : Fin s → ℤ} (c : ℤ) :
    powTuple k (fun i => x i + c) = powTuple k (fun i => y i + c) ↔
      powTuple k x = powTuple k y :=
  ⟨fun h => by simpa [add_neg_cancel_right] using powTuple_shift_eq (-c) h, powTuple_shift_eq c⟩

private lemma JSet_image_eq {s k : ℕ} (A : Finset (Fin s → ℤ)) (f : (Fin s → ℤ) → (Fin s → ℤ))
    (hinj : Set.InjOn f A)
    (hpow : ∀ x ∈ A, ∀ y ∈ A, powTuple k (f x) = powTuple k (f y) ↔ powTuple k x = powTuple k y) :
    JSet (A.image f) k = JSet A k := by
  symm; unfold JSet
  refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.mem_image_of_mem f hp.1.1, Finset.mem_image_of_mem f hp.1.2⟩,
      (hpow _ hp.1.1 _ hp.1.2).mpr hp.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq; simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact Prod.ext (hinj hp₁.1.1 hp₂.1.1 (Prod.mk.inj heq).1)
      (hinj hp₁.1.2 hp₂.1.2 (Prod.mk.inj heq).2)
  · rintro ⟨q₁, q₂⟩ hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq
    rcases hq with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
      (hpow x hx y hy).mp hxy⟩, rfl⟩

lemma JSet_image_shift {s k : ℕ} (A : Finset (Fin s → ℤ)) (c : ℤ) :
    JSet (A.image fun x i => x i + c) k = JSet A k :=
  JSet_image_eq A _ (fun _ _ _ _ h => funext fun i => add_right_cancel (congr_fun h i))
    fun _ _ _ _ => powTuple_shift_eq_iff c

lemma powTuple_mul_eq_iff {k s : ℕ} {x y : Fin s → ℤ} {p : ℤ} (hp : p ≠ 0) :
    powTuple k (fun i => p * x i) = powTuple k (fun i => p * y i) ↔
      powTuple k x = powTuple k y := by
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  · have hj := congr_fun h j
    simp only [powTuple, mul_pow, ← Finset.mul_sum] at hj
    exact mul_left_cancel₀ (pow_ne_zero _ hp) hj
  · simp only [powTuple, mul_pow, ← Finset.mul_sum]
    exact congrArg _ (congr_fun h j)

lemma JSet_image_mul {s k : ℕ} (A : Finset (Fin s → ℤ)) {p : ℤ} (hp : p ≠ 0) :
    JSet (A.image fun x i => p * x i) k = JSet A k :=
  JSet_image_eq A _ (fun _ _ _ _ h => funext fun i => mul_left_cancel₀ hp (congr_fun h i))
    fun _ _ _ _ => powTuple_mul_eq_iff hp

lemma powTuple_comp_equiv {k s : ℕ} (σ : Fin s ≃ Fin s) (x : Fin s → ℤ) :
    powTuple k (x ∘ σ) = powTuple k x :=
  funext fun j => Equiv.sum_comp σ fun i => (x i) ^ (j.val + 1)

lemma JSet_image_comp_equiv {s k : ℕ} (A : Finset (Fin s → ℤ)) (σ : Fin s ≃ Fin s) :
    JSet (A.image fun x => x ∘ σ) k = JSet A k :=
  JSet_image_eq A _ (fun _ _ _ _ h => funext fun i => by simpa using congr_fun h (σ.symm i))
    fun _ _ _ _ => by simp [powTuple_comp_equiv]

private lemma eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.prod_cons, eChar_add, ih]

private lemma eChar_mul_nat (x : ℝ) (n : ℕ) : eChar (x * n) = (eChar x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih, ← eChar_add]; congr 1; push_cast; ring

lemma eChar_eq_one_iff (x : ℝ) : eChar x = 1 ↔ ∃ m : ℤ, x = m := by
  rw [eChar, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    refine ⟨m, Complex.ofReal_inj.mp (mul_left_cancel₀ hpi ?_)⟩
    push_cast; linear_combination hm
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

lemma sum_eChar_div_nat {N : ℕ} (hN : 0 < N) (a : ℤ) (ha : |a| < N) :
    (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) =
      if a = 0 then (N : ℂ) else 0 := by
  by_cases h0 : a = 0
  · simp [h0]
  · rw [if_neg h0]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hne : eChar ((a : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      rcases (eChar_eq_one_iff _).mp h1 with ⟨m, hm⟩
      have hint : a = m * (N : ℤ) := by exact_mod_cast (div_eq_iff hN0).mp hm
      have hm0 : m ≠ 0 := fun hm0 => h0 (by rw [hint, hm0, zero_mul])
      have : (N : ℤ) ≤ |a| := by
        rw [hint, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
        nlinarith [Int.one_le_abs hm0]
      omega
    have hgeom : (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) *
        (eChar ((a : ℝ) / (N : ℝ)) - 1) = 0 := by
      have hsum : (∑ t : Fin N, eChar ((a : ℝ) * (t.val : ℝ) / (N : ℝ))) =
          ∑ n ∈ Finset.range N, (eChar ((a : ℝ) / (N : ℝ))) ^ n := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ => by rw [← eChar_mul_nat]; congr 1; ring
      rw [hsum, geom_sum_mul, ← eChar_mul_nat, div_mul_cancel₀ _ hN0, eChar_int, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

lemma sum_eChar_dot_div_nat {N k : ℕ} (hN : 0 < N) (v : Fin k → ℤ)
    (hv : ∀ j, |v j| < N) :
    (∑ t : Fin k → Fin N,
        eChar (∑ j : Fin k, (v j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
      if v = 0 then ((N ^ k : ℕ) : ℂ) else 0 := by
  simp_rw [eChar_sum]
  rw [← Fintype.prod_sum (fun j (u : Fin N) => eChar ((v j : ℝ) * (u.val : ℝ) / (N : ℝ)))]
  simp_rw [sum_eChar_div_nat hN _ (hv _)]
  by_cases hv0 : v = 0
  · simp [hv0]
  · rw [if_neg hv0]
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by by_contra! h; exact hv0 (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

/-- Finite Fourier representation of `JSet A k` over `(Fin N)^k`. -/
lemma JSet_eq_fourier_sum {s k N : ℕ} (hN : 0 < N) (A : Finset (Fin s → ℤ))
    (hbound : ∀ x ∈ A, ∀ y ∈ A, ∀ j : Fin k, |powTuple k x j - powTuple k y j| < N) :
    ((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) =
      ∑ t : Fin k → Fin N,
        ‖∑ x ∈ A,
          eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2 := by
  suffices hC : (((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) : ℂ) =
      ∑ t : Fin k → Fin N, ((‖∑ x ∈ A,
        eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ) from
    by exact_mod_cast hC
  have hnorm (t : Fin k → Fin N) :
      ((‖∑ x ∈ A, eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / N)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ A, ∑ y ∈ A, eChar (∑ j : Fin k,
          ((powTuple k x j - powTuple k y j : ℤ) : ℝ) * ((t j).val : ℝ) / N) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.star_def, ← eChar_neg, ← eChar_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact congrArg eChar (Finset.sum_congr rfl fun j _ => by push_cast; ring)
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  trans ∑ x ∈ A, ∑ y ∈ A, ∑ t : Fin k → Fin N,
      eChar (∑ j : Fin k, ((powTuple k x j - powTuple k y j : ℤ) : ℝ) * ((t j).val : ℝ) / N)
  · calc (((N ^ k : ℕ) : ℝ) * (JSet A k : ℝ) : ℂ)
      _ = ∑ p ∈ A ×ˢ A, if powTuple k p.1 - powTuple k p.2 = 0 then ((N ^ k : ℕ) : ℂ) else 0 := by
          simp [JSet, Finset.sum_ite, sub_eq_zero, mul_comm]
      _ = ∑ x ∈ A, ∑ y ∈ A, if powTuple k x - powTuple k y = 0 then ((N ^ k : ℕ) : ℂ) else 0 :=
          Finset.sum_product ..
      _ = _ := Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
          (sum_eChar_dot_div_nat hN _ (hbound x hx y hy)).symm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma boxSet_powTuple_bound {s k Y : ℕ} {x y : Fin s → ℤ}
    (hx : x ∈ boxSet s Y) (hy : y ∈ boxSet s Y) (j : Fin k) :
    |powTuple k x j - powTuple k y j| < (2 * s * Y ^ k + 1 : ℕ) := by
  have hpos {z : Fin s → ℤ} (hz : z ∈ boxSet s Y) :
      0 ≤ powTuple k z j ∧ powTuple k z j ≤ ((s * Y ^ k : ℕ) : ℤ) := by
    rw [mem_boxSet] at hz
    refine ⟨Finset.sum_nonneg fun i _ => pow_nonneg (hz i).1 _, ?_⟩
    calc ∑ i : Fin s, (z i) ^ (j.val + 1)
      _ ≤ ∑ _i : Fin s, (Y : ℤ) ^ (j.val + 1) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hz i).1 (hz i).2.le _
      _ ≤ (s : ℤ) * (Y : ℤ) ^ k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases eq_or_ne Y 0 with rfl | hY
          · rw [Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), mul_zero]; positivity
          · gcongr
            · exact_mod_cast Nat.pos_of_ne_zero hY
            · omega
      _ = ((s * Y ^ k : ℕ) : ℤ) := by push_cast; rfl
  have ⟨_, _⟩ := hpos hx; have ⟨_, _⟩ := hpos hy
  have hlt : s * Y ^ k < 2 * s * Y ^ k + 1 := by rw [two_mul, add_mul]; omega
  have hN : ((s * Y ^ k : ℕ) : ℤ) < ((2 * s * Y ^ k + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
  rw [abs_lt]; constructor <;> linarith

/-- The subset of `{0, ..., Y - 1}` congruent to `a (mod p)`. -/
def resSet (Y p : ℕ) (a : ZMod p) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) (Y : ℤ)).filter fun x => (x : ZMod p) = a

/-- Product box of `s` coordinates in prescribed residue classes `r : Fin s → ZMod p`. -/
def resBox {s : ℕ} (Y p : ℕ) (r : Fin s → ZMod p) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun i : Fin s => resSet Y p (r i))

lemma resBox_subset_boxSet {s Y p : ℕ} (r : Fin s → ZMod p) :
    resBox Y p r ⊆ boxSet s Y := fun _ hx =>
  mem_boxSet.mpr fun i => Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1

private lemma res_ediv_spec {Y p : ℕ} (hp : 0 < p) {x : ℤ} (hx0 : 0 ≤ x) (hxY : x < Y)
    {a : ZMod p} (hxa : (x : ZMod p) = a) :
    (p : ℤ) * ((x - a.val) / p) + a.val = x ∧
      0 ≤ (x - a.val) / (p : ℤ) ∧ (x - a.val) / (p : ℤ) < ((Y + p - 1) / p : ℕ) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hdvd : (p : ℤ) ∣ (x - a.val) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hxa])
  have hmul := Int.mul_ediv_cancel' hdvd
  have ha_lt : (a.val : ℤ) < p := Int.ofNat_lt.mpr (ZMod.val_lt a)
  have hYM : (Y : ℤ) ≤ (p : ℤ) * ((Y + p - 1) / p : ℕ) := by
    exact_mod_cast (show Y ≤ p * ((Y + p - 1) / p) by
      have := Nat.div_add_mod (Y + p - 1) p; have := Nat.mod_lt (Y + p - 1) hp; omega)
  refine ⟨by linarith, ?_, by nlinarith⟩
  by_contra! hlt
  have : (x - a.val) / (p : ℤ) ≤ -1 := by omega
  nlinarith [Int.natCast_nonneg a.val]

/-- Single-residue box embeds into `{0, ..., ⌈Y / p⌉ - 1}^s`. -/
lemma singleResBox_JSet_le {s k Y p : ℕ} (hp : 0 < p) (a : ZMod p) :
    JSet (resBox Y p (fun _ : Fin s => a)) k ≤ J s k ((Y + p - 1) / p) := by
  let M := (Y + p - 1) / p
  have hsub : resBox Y p (fun _ : Fin s => a) ⊆
      ((boxSet s M).image fun q i => (p : ℤ) * q i).image (fun z i => z i + a.val) := by
    intro x hx
    simp only [resBox, Fintype.mem_piFinset, resSet, Finset.mem_filter, Finset.mem_Ico] at hx
    have hsp := fun i => res_ediv_spec hp (hx i).1.1 (hx i).1.2 (hx i).2
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨fun i => (x i - a.val) / p,
      mem_boxSet.mpr fun i => (hsp i).2, rfl⟩, funext fun i => (hsp i).1⟩
  calc JSet (resBox Y p (fun _ : Fin s => a)) k
    _ ≤ JSet (((boxSet s M).image fun q i => (p : ℤ) * q i).image fun z i => z i + a.val) k :=
        JSet_mono hsub
    _ = J s k M := by rw [JSet_image_shift, JSet_image_mul _ (by exact_mod_cast hp.ne'), J]

/-- Product of `1`-variable exponential sums equals the `s`-variable sum on a `piFinset`. -/
lemma sum_piFinset_eChar_powTuple {s k N : ℕ} (S : Fin s → Finset ℤ) (t : Fin k → Fin N) :
    (∑ x ∈ Fintype.piFinset S,
        eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / (N : ℝ))) =
      ∏ i : Fin s, ∑ y ∈ S i,
        eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / (N : ℝ)) := by
  simp_rw [← Finset.sum_coe_sort (S _)]
  rw [Fintype.prod_sum, ← Finset.sum_coe_sort (Fintype.piFinset S)]
  refine Finset.sum_bij (fun x _ i => ⟨x.1 i, (Fintype.mem_piFinset.mp x.2) i⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext <| funext fun i => congrArg Subtype.val (congr_fun h i))
    (fun g _ => ⟨⟨fun i => (g i).1, Fintype.mem_piFinset.mpr fun i => (g i).2⟩,
      Finset.mem_univ _, rfl⟩) fun x _ => ?_
  have hrew : (∑ j : Fin k, (powTuple k x.1 j : ℝ) * ((t j).val : ℝ) / N) =
      ∑ i : Fin s, ∑ j : Fin k, (((x.1 i) ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [powTuple, Finset.sum_mul, Finset.sum_div]
  rw [hrew, eChar_sum]

/-- AM–GM in finite Fourier space bounds any mixed residue box by `J s k ⌈Y / p⌉`. -/
lemma resBox_JSet_le {s k Y p : ℕ} (hs : 0 < s) (hp : 0 < p) (r : Fin s → ZMod p) :
    JSet (resBox Y p r) k ≤ J s k ((Y + p - 1) / p) := by
  let N := 2 * s * Y ^ k + 1
  have hN : 0 < N := Nat.succ_pos _
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  let f (a : ZMod p) (t : Fin k → Fin N) : ℂ :=
    ∑ x ∈ resSet Y p a, eChar (∑ j : Fin k, ((x ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N)
  have hJf (r' : Fin s → ZMod p) : ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p r') k : ℝ) =
      ∑ t : Fin k → Fin N, ∏ i : Fin s, ‖f (r' i) t‖ ^ 2 := by
    rw [JSet_eq_fourier_sum hN _ fun _ hx _ hy j =>
      boxSet_powTuple_bound (resBox_subset_boxSet r' hx) (resBox_subset_boxSet r' hy) j]
    exact Finset.sum_congr rfl fun t _ => by
      rw [resBox, sum_piFinset_eChar_powTuple, norm_prod, Finset.prod_pow]
  have hAMGM (t : Fin k → Fin N) :
      (∏ i : Fin s, ‖f (r i) t‖ ^ 2) ≤ (1 / (s : ℝ)) * ∑ i : Fin s, ‖f (r i) t‖ ^ (2 * s) := by
    calc (∏ i : Fin s, ‖f (r i) t‖ ^ 2)
      _ = ∏ i : Fin s, (‖f (r i) t‖ ^ (2 * s)) ^ ((1 : ℝ) / s) :=
          Finset.prod_congr rfl fun i _ => by
          symm
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            show ((2 * s : ℕ) : ℝ) * (1 / s) = (2 : ℕ) by push_cast; field_simp [hs_pos.ne'],
            Real.rpow_natCast]
      _ ≤ ∑ i : Fin s, (1 / (s : ℝ)) * ‖f (r i) t‖ ^ (2 * s) :=
          Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (s : ℝ)) _
            (fun _ _ => by positivity) (by simp [hs_pos.ne']) fun _ _ => by positivity
      _ = (1 / (s : ℝ)) * ∑ i : Fin s, ‖f (r i) t‖ ^ (2 * s) := (Finset.mul_sum _ _ _).symm
  suffices hreal : ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p r) k : ℝ) ≤
      ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) from
    by exact_mod_cast le_of_mul_le_mul_left hreal (by positivity)
  rw [hJf r]
  calc ∑ t : Fin k → Fin N, ∏ i : Fin s, ‖f (r i) t‖ ^ 2
    _ ≤ (1 / (s : ℝ)) * ∑ i : Fin s, ∑ t : Fin k → Fin N, ‖f (r i) t‖ ^ (2 * s) := by
        refine (Finset.sum_le_sum fun t _ => hAMGM t).trans ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (1 / (s : ℝ)) * ∑ i : Fin s, ((N ^ k : ℕ) : ℝ) * (JSet (resBox Y p fun _ => r i) k : ℝ) :=
        congrArg _ <| Finset.sum_congr rfl fun i _ => by
          rw [hJf (fun _ => r i)]
          exact Finset.sum_congr rfl fun _ _ => by simp [← pow_mul, mul_comm]
    _ ≤ (1 / (s : ℝ)) * ∑ _i : Fin s, ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) := by
        gcongr with i; exact_mod_cast singleResBox_JSet_le hp (r i)
    _ = ((N ^ k : ℕ) : ℝ) * (J s k ((Y + p - 1) / p) : ℝ) := by simp [hs_pos.ne']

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
  ext x; simp only [wellSpacedSet, singularSet, Finset.mem_union, Finset.mem_filter]
  exact ⟨fun hx => if h : k ≤ _ then .inl ⟨hx, h⟩ else .inr ⟨hx, by omega⟩,
    fun h => h.elim And.left And.left⟩

lemma JSet_singular_le {s k Y p : ℕ} (hs : 0 < s) (hk : 1 ≤ k) (hkp : k ≤ p) :
    JSet (singularSet s k Y p) k ≤ (p ^ (k - 1) * k ^ s) ^ 2 * J s k ((Y + p - 1) / p) := by
  have hp : 0 < p := by omega
  have : NeZero p := ⟨hp.ne'⟩
  let Rsing : Finset (Fin s → ZMod p) :=
    Finset.univ.filter fun r => (Finset.univ.image r).card ≤ k - 1
  have hsub : singularSet s k Y p ⊆ Rsing.biUnion (resBox Y p) := fun x hx => by
    simp only [singularSet, Finset.mem_filter] at hx
    exact Finset.mem_biUnion.mpr ⟨fun i => (x i : ZMod p), by simp [Rsing, hx.2],
      Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ((mem_boxSet.mp hx.1) i), rfl⟩⟩
  have hRcard : Rsing.card ≤ p ^ (k - 1) * k ^ s := by
    let P := (Finset.univ : Finset (ZMod p)).powersetCard (k - 1)
    have hcov : Rsing ⊆ P.biUnion fun T => Fintype.piFinset fun _ : Fin s => T := fun r hr => by
      obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq (Finset.mem_filter.mp hr).2
        (by rw [ZMod.card]; omega)
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardT⟩,
        Fintype.mem_piFinset.mpr fun i => hsubT (Finset.mem_image_of_mem r (Finset.mem_univ i))⟩
    calc Rsing.card ≤ ∑ T ∈ P, (Fintype.piFinset fun _ : Fin s => T).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ P, k ^ s := Finset.sum_le_sum fun T hT => by
          simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp hT).2]
          exact Nat.pow_le_pow_left (Nat.sub_le k 1) s
      _ ≤ p ^ (k - 1) * k ^ s := by
          simp only [P, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ZMod.card,
            smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_pow p (k - 1))
  calc JSet (singularSet s k Y p) k
    _ ≤ Rsing.card * ∑ r ∈ Rsing, JSet (resBox Y p r) k :=
        (JSet_mono hsub).trans (JSet_biUnion_le Rsing _)
    _ ≤ Rsing.card * ∑ _r ∈ Rsing, J s k ((Y + p - 1) / p) := by
        gcongr with r; exact resBox_JSet_le hs hp r
    _ ≤ (p ^ (k - 1) * k ^ s) ^ 2 * J s k ((Y + p - 1) / p) := by
        simp only [Finset.sum_const, smul_eq_mul, ← mul_assoc, ← sq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hRcard 2)

open Polynomial in
/-- Newton's identities: first `k` power sums in `ZMod p` (`p > k`) fix `∏ i, (X - C (z i))`. -/
lemma prod_X_sub_C_eq_of_powSum_eq {p k : ℕ} (hp : p.Prime) (hpk : k < p)
    {z z' : Fin k → ZMod p}
    (hpow : ∀ j : Fin k,
      ∑ i : Fin k, (z i) ^ (j.val + 1) = ∑ i : Fin k, (z' i) ^ (j.val + 1)) :
    (∏ i : Fin k, (X - C (z i))) = ∏ i : Fin k, (X - C (z' i)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrec (w : Fin k → ZMod p) {t : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) :
      (-(t : ZMod p)) * (∏ i : Fin k, (X - C (w i))).coeff (k - t) =
        ∑ r ∈ Finset.Icc 1 t,
          (∑ i : Fin k, (w i) ^ r) * (∏ i : Fin k, (X - C (w i))).coeff (k - t + r) := by
    let P : (ZMod p)[X] := ∏ i : Fin k, (X - C (w i))
    have hP_deg : P.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
    have hpoly : X ^ (k + 1) * Polynomial.derivative P -
        ∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l)) =
        P * ∑ r ∈ Finset.range (k + 1), C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r) := by
      have hderiv : Polynomial.derivative P =
          ∑ i : Fin k, ∏ l ∈ Finset.univ.erase i, (X - C (w l)) := by
        simp [P, Polynomial.derivative_prod_finset]
      rw [hderiv, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [P]
      rw [← Finset.mul_sum, ← Finset.mul_prod_erase Finset.univ (fun l => X - C (w l))
        (Finset.mem_univ i), ← sub_mul, mul_right_comm]
      congr 1
      have hsum_eq : (∑ r ∈ Finset.range (k + 1), X ^ r * C (w i) ^ (k + 1 - 1 - r)) =
          ∑ r ∈ Finset.range (k + 1), C ((w i) ^ r) * X ^ (k - r) := by
        rw [← Finset.sum_range_reflect (fun r => C ((w i) ^ r) * X ^ (k - r)) (k + 1)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [show k + 1 - 1 - r = k - r by omega, Nat.sub_sub_self hr', map_pow, mul_comm]
      rw [← hsum_eq, mul_comm (X - C (w i)), geom_sum₂_mul, map_pow]
    have hcoeff := congrArg (fun Q : (ZMod p)[X] => Q.coeff (2 * k - t)) hpoly
    have hlow : (∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i,
        (X - C (w l))).coeff (2 * k - t) = 0 := by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      calc (C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l))).natDegree
        _ ≤ 0 + ∑ l ∈ Finset.univ.erase i, (X - C (w l)).natDegree :=
            Polynomial.natDegree_mul_le.trans (by
              rw [Polynomial.natDegree_C]
              exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) _)
        _ < 2 * k - t := by simp; omega
    have hlhs : (X ^ (k + 1) * Polynomial.derivative P -
        ∑ i : Fin k, C ((w i) ^ (k + 1)) * ∏ l ∈ Finset.univ.erase i, (X - C (w l))).coeff
        (2 * k - t) = ((k - t : ℕ) : ZMod p) * P.coeff (k - t) := by
      rw [Polynomial.coeff_sub, hlow, sub_zero, Polynomial.coeff_X_pow_mul']
      split_ifs with hge
      · rw [Polynomial.coeff_derivative, show 2 * k - t - (k + 1) + 1 = k - t by omega, mul_comm]
        exact congrArg (· * _) (by
          simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p))
            (show 2 * k - t - (k + 1) + 1 = k - t by omega))
      · obtain rfl : t = k := by omega
        simp
    have hrhs_c : (P * ∑ r ∈ Finset.range (k + 1), C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r)).coeff
        (2 * k - t) = (k : ZMod p) * P.coeff (k - t) +
          ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (w i) ^ r) * P.coeff (k - t + r) := by
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (P * (C (∑ i : Fin k, (w i) ^ r) * X ^ (k - r))).coeff (2 * k - t) =
            if r ≤ t then (∑ i : Fin k, (w i) ^ r) * P.coeff (k - t + r) else 0 := fun r hr => by
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← mul_assoc, mul_comm P (C _), mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_mul_X_pow', if_pos (by omega)]
        split_ifs with hrt
        · rw [show 2 * k - t - (k - r) = k - t + r by omega]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ (by omega)), mul_zero]
      have hfilt : (Finset.range (k + 1)).filter (· ≤ t) = insert 0 (Finset.Icc 1 t) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_insert (by simp)]
      simp
    rw [hlhs, hrhs_c, Nat.cast_sub htk] at hcoeff
    linear_combination hcoeff
  let f : (ZMod p)[X] := ∏ i : Fin k, (X - C (z i))
  let g : (ZMod p)[X] := ∏ i : Fin k, (X - C (z' i))
  have hf_mon : f.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hg_mon : g.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hf_deg : f.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
  have hg_deg : g.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp
  have hcoeff_eq : ∀ t ≤ k, f.coeff (k - t) = g.coeff (k - t) := fun t => by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro htk
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [Nat.sub_zero]
        have h1 : f.coeff k = 1 := by rw [← hf_deg, Polynomial.coeff_natDegree, hf_mon.leadingCoeff]
        have h2 : g.coeff k = 1 := by rw [← hg_deg, Polynomial.coeff_natDegree, hg_mon.leadingCoeff]
        rw [h1, h2]
      · have hsum_eq : ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (z i) ^ r) * f.coeff (k - t + r) =
            ∑ r ∈ Finset.Icc 1 t, (∑ i : Fin k, (z' i) ^ r) * g.coeff (k - t + r) :=
          Finset.sum_congr rfl fun r hr => by
            have ⟨hr1, hrt⟩ := Finset.mem_Icc.mp hr
            have hp_r : ∑ i : Fin k, (z i) ^ r = ∑ i : Fin k, (z' i) ^ r := by
              simpa [show r - 1 + 1 = r by omega] using hpow ⟨r - 1, by omega⟩
            rw [hp_r, show k - t + r = k - (t - r) by omega, ih (t - r) (by omega) (by omega)]
        have ht_ne : (t : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff t p).not.mpr
          (Nat.not_dvd_of_pos_of_lt ht_pos (htk.trans_lt hpk))
        exact mul_left_cancel₀ (neg_ne_zero.mpr ht_ne)
          ((hrec z ht_pos htk).trans (hsum_eq.trans (hrec z' ht_pos htk).symm))
  ext d
  by_cases hdk : d ≤ k
  · simpa [Nat.sub_sub_self hdk] using hcoeff_eq (k - d) (Nat.sub_le k d)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ not_le.mp hdk),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hg_deg.symm ▸ not_le.mp hdk)]

/-- Solutions `z : Fin k → Fin (p ^ m)` to Linnik's `p`-adic power-sum congruence system. -/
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
  rcases (linnikSols p k 1 c).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · simp [h0]
  have hz₀_mem := (Finset.mem_filter.mp hz₀).2
  let f₀ : Fin k → ZMod p := fun i => ((z₀ i).val : ZMod p)
  have hsub : linnikSols p k 1 c ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin k))).image
        (fun σ : Equiv.Perm (Fin k) => z₀ ∘ σ) := fun z hz => by
    have hz_mem := (Finset.mem_filter.mp hz).2
    let f : Fin k → ZMod p := fun i => ((z i).val : ZMod p)
    have hpow (j : Fin k) :
        ∑ i : Fin k, (f i) ^ (j.val + 1) = ∑ i : Fin k, (f₀ i) ^ (j.val + 1) := by
      have hd1 := hz_mem.2 j; have hd0 := hz₀_mem.2 j
      rw [show min (j.val + 1) 1 = 1 by omega, pow_one] at hd1 hd0
      have hm1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd1
      have hm0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd0
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_pow, Int.cast_natCast, sub_eq_zero] at hm1 hm0
      exact hm1.trans hm0.symm
    have hpoly := prod_X_sub_C_eq_of_powSum_eq hp hpk hpow
    have himg : Finset.univ.image f = Finset.univ.image f₀ := by
      rw [← Finset.prod_image (f := fun a => Polynomial.X - Polynomial.C a)
            (fun _ _ _ _ h => hz_mem.1 h),
          ← Finset.prod_image (f := fun a => Polynomial.X - Polynomial.C a)
            (fun _ _ _ _ h => hz₀_mem.1 h)] at hpoly
      have hr := congrArg Polynomial.roots hpoly
      rw [Polynomial.roots_prod_X_sub_C, Polynomial.roots_prod_X_sub_C] at hr
      exact Finset.val_injective hr
    have hsurj (i : Fin k) : ∃ j, f₀ j = f i := by
      have hm : f i ∈ Finset.univ.image f₀ := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    let σfun (i : Fin k) : Fin k := Classical.choose (hsurj i)
    have hσ (i : Fin k) : f₀ (σfun i) = f i := Classical.choose_spec (hsurj i)
    have hσ_inj : Function.Injective σfun := fun i₁ i₂ heq =>
      hz_mem.1 (show f i₁ = f i₂ by rw [← hσ i₁, ← hσ i₂, heq])
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, funext fun i => Fin.ext ?_⟩
    have hv := congrArg ZMod.val (hσ i)
    rw [ZMod.val_natCast_of_lt (by simpa using (z₀ (σfun i)).isLt),
      ZMod.val_natCast_of_lt (by simpa using (z i).isLt)] at hv
    simpa [σ] using hv
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]))

/-- Binomial expansion modulo `p ^ (m + 1)` for `m ≥ 1`. -/
lemma add_pow_mod_prime_pow {p m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (a w : ℤ) :
    ((p : ℤ) ^ (m + 1)) ∣
      ((a + (p : ℤ) ^ m * w) ^ j - (a ^ j + (j : ℤ) * (p : ℤ) ^ m * a ^ (j - 1) * w)) := by
  have h01 : Finset.range (j + 1) = insert 0 (insert 1 (Finset.Icc 2 j)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [add_comm a, add_pow, h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hsub : ((p : ℤ) ^ m * w) ^ 0 * a ^ (j - 0) * (j.choose 0 : ℤ) +
      (((p : ℤ) ^ m * w) ^ 1 * a ^ (j - 1) * (j.choose 1 : ℤ) +
        ∑ t ∈ Finset.Icc 2 j, ((p : ℤ) ^ m * w) ^ t * a ^ (j - t) * (j.choose t : ℤ)) -
      (a ^ j + (j : ℤ) * (p : ℤ) ^ m * a ^ (j - 1) * w) =
      ∑ t ∈ Finset.Icc 2 j, ((p : ℤ) ^ m * w) ^ t * a ^ (j - t) * (j.choose t : ℤ) := by
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, pow_one, Nat.choose_one_right,
      Nat.cast_one]; ring
  rw [hsub]
  refine Finset.dvd_sum fun t ht => ?_
  have ht2 := (Finset.mem_Icc.mp ht).1
  rw [mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow (p : ℤ) (by nlinarith)) _) _) _

/-- Inductive lifting step `m → m + 1` (`1 ≤ m < k`) of Linnik's congruence lemma. -/
lemma card_linnikSols_succ {p k m : ℕ} (hp : p.Prime) (hpk : k < p)
    (hm1 : 1 ≤ m) (hmk : m < k) (c : Fin k → ℤ) :
    (linnikSols p k (m + 1) c).card ≤ p ^ m * (linnikSols p k m c).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  let proj : (Fin k → Fin (p ^ (m + 1))) → (Fin k → Fin (p ^ m)) :=
    fun z i => ⟨(z i).val % p ^ m, Nat.mod_lt _ hpm_pos⟩
  have hmaps : ∀ z ∈ linnikSols p k (m + 1) c, proj z ∈ linnikSols p k m c := fun z hz => by
    have hz_mem := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ heq => ?_, fun j => ?_⟩
    · have hmod (i : Fin k) : (((proj z i).val : ℕ) : ZMod p) = ((z i).val : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          ((Nat.mod_modEq (z i).val (p ^ m)).of_dvd (dvd_pow_self p (by omega)))
      exact hz_mem.1 (by simpa [hmod] using heq)
    · have hd_z : ((p : ℤ) ^ min (j.val + 1) m) ∣
          ((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) - c j) :=
        dvd_trans (pow_dvd_pow _ (by omega)) (hz_mem.2 j)
      have hd_diff : ((p : ℤ) ^ min (j.val + 1) m) ∣
          ((∑ i : Fin k, ((proj z i).val : ℤ) ^ (j.val + 1)) -
            ∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => dvd_trans (dvd_trans (pow_dvd_pow _ (min_le_right _ _)) ?_)
          (sub_dvd_pow_sub_pow _ _ _)
        refine ⟨-(((z i).val / p ^ m : ℕ) : ℤ), ?_⟩
        have hdiv : (((z i).val % p ^ m : ℕ) : ℤ) + (p : ℤ) ^ m * (((z i).val / p ^ m : ℕ) : ℤ) =
            ((z i).val : ℤ) := by exact_mod_cast Nat.mod_add_div (z i).val (p ^ m)
        dsimp only [proj]; linarith
      simpa using dvd_add hd_diff hd_z
  have hfiber : ∀ a ∈ linnikSols p k m c,
      ((linnikSols p k (m + 1) c).filter fun z => proj z = a).card ≤ p ^ m := fun a ha => by
    have ha_inj : Function.Injective (fun i : Fin k => ((a i).val : ZMod p)) :=
      (Finset.mem_filter.mp ha).2.1
    have hNZ : k - m ≤ (Finset.univ.filter fun i : Fin k => ((a i).val : ZMod p) ≠ 0).card := by
      have hZ : (Finset.univ.filter fun i : Fin k => ((a i).val : ZMod p) = 0).card ≤ 1 :=
        Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ =>
          ha_inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
      have hp0 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun i => ((a i).val : ZMod p) = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hp0; simp only [ne_eq]; omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hNZ
    let fiber := (linnikSols p k (m + 1) c).filter fun z => proj z = a
    let restMap : (Fin k → Fin (p ^ (m + 1))) → ({i : Fin k // i ∉ S} → Fin p) := fun z i =>
      ⟨(z i.1).val / p ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (z i.1).isLt)⟩
    have hinj : Set.InjOn restMap fiber := fun z₁ hz₁ z₂ hz₂ hrest => by
      have hz₁' := Finset.mem_filter.mp hz₁; have hz₂' := Finset.mem_filter.mp hz₂
      let w₁ (i : Fin k) := (z₁ i).val / p ^ m
      let w₂ (i : Fin k) := (z₂ i).val / p ^ m
      have hdec₁ (i : Fin k) : ((z₁ i).val : ℤ) = (a i).val + (p : ℤ) ^ m * w₁ i := by
        have h1 : (z₁ i).val % p ^ m = (a i).val := congrArg Fin.val (congr_fun hz₁'.2 i)
        exact_mod_cast (h1 ▸ Nat.mod_add_div (z₁ i).val (p ^ m)).symm
      have hdec₂ (i : Fin k) : ((z₂ i).val : ℤ) = (a i).val + (p : ℤ) ^ m * w₂ i := by
        have h1 : (z₂ i).val % p ^ m = (a i).val := congrArg Fin.val (congr_fun hz₂'.2 i)
        exact_mod_cast (h1 ▸ Nat.mod_add_div (z₂ i).val (p ^ m)).symm
      let d (i : Fin k) : ZMod p := (w₁ i : ZMod p) - (w₂ i : ZMod p)
      have hd_notS (i : Fin k) (hi : i ∉ S) : d i = 0 := by
        have heq := congrArg Fin.val (congr_fun hrest ⟨i, hi⟩)
        simp [d, w₁, w₂, restMap] at heq ⊢; simp [heq]
      have hlin (t : Fin (k - m)) : ∑ i ∈ S, ((a i).val : ZMod p) ^ (m + t.val) * d i = 0 := by
        let j : Fin k := ⟨m + t.val, by omega⟩
        have hd1 := (Finset.mem_filter.mp hz₁'.1).2.2 j
        have hd2 := (Finset.mem_filter.mp hz₂'.1).2.2 j
        rw [show min (j.val + 1) (m + 1) = m + 1 by simp [j]] at hd1 hd2
        have hsub_d : ((p : ℤ) ^ (m + 1)) ∣
            ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1)) -
              ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) := by simpa using dvd_sub hd1 hd2
        have hexp (z : Fin k → Fin (p ^ (m + 1))) (w : Fin k → ℕ)
            (hdec : ∀ i, ((z i).val : ℤ) = (a i).val + (p : ℤ) ^ m * w i) :
            ((p : ℤ) ^ (m + 1)) ∣ ((∑ i : Fin k, ((z i).val : ℤ) ^ (j.val + 1)) -
              ∑ i : Fin k, (((a i).val : ℤ) ^ (j.val + 1) +
                (j.val + 1 : ℤ) * (p : ℤ) ^ m * ((a i).val : ℤ) ^ j.val * w i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun i _ => ?_
          simpa [hdec i, Nat.add_sub_cancel] using add_pow_mod_prime_pow hm1 (Nat.succ_pos _)
            ((a i).val : ℤ) (w i : ℤ)
        have hlin_d : ((p : ℤ) ^ (m + 1)) ∣ ((p : ℤ) ^ m *
            ((j.val + 1 : ℤ) * ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - w₂ i))) := by
          have hd := dvd_sub hsub_d (dvd_sub (hexp z₁ w₁ hdec₁) (hexp z₂ w₂ hdec₂))
          have heq : (∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1) -
                ∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1)) -
              ((∑ i : Fin k, ((z₁ i).val : ℤ) ^ (j.val + 1) -
                ∑ i : Fin k, (((a i).val : ℤ) ^ (j.val + 1) +
                  (j.val + 1 : ℤ) * (p : ℤ) ^ m * ((a i).val : ℤ) ^ j.val * w₁ i)) -
               (∑ i : Fin k, ((z₂ i).val : ℤ) ^ (j.val + 1) -
                ∑ i : Fin k, (((a i).val : ℤ) ^ (j.val + 1) +
                  (j.val + 1 : ℤ) * (p : ℤ) ^ m * ((a i).val : ℤ) ^ j.val * w₂ i))) =
              (p : ℤ) ^ m * ((j.val + 1 : ℤ) *
                ∑ i : Fin k, ((a i).val : ℤ) ^ j.val * ((w₁ i : ℤ) - w₂ i)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            simp only [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rwa [heq] at hd
        rw [pow_succ] at hlin_d
        have hp_d := (mul_dvd_mul_iff_left (pow_ne_zero m (by exact_mod_cast hp.ne_zero))).mp hlin_d
        have hzmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_d
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sum,
          Int.cast_pow, Int.cast_sub] at hzmod
        have hj_ne : ((j.val : ZMod p) + 1) ≠ 0 := by
          exact_mod_cast (ZMod.natCast_eq_zero_iff (j.val + 1) p).not.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))
        rw [← (mul_eq_zero.mp hzmod).resolve_left hj_ne]
        exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [hd_notS i hi]
      let eS : Fin (k - m) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
      let fS (u : Fin (k - m)) : ZMod p := ((a (eS u).1).val : ZMod p)
      let vS (u : Fin (k - m)) : ZMod p := fS u ^ m * d (eS u).1
      have hmulVec : (Matrix.vandermonde fS).transpose.mulVec vS = 0 := funext fun t => by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Pi.zero_apply]
        have hrew : ∑ u : Fin (k - m), fS u ^ t.val * vS u =
            ∑ i ∈ S, ((a i).val : ZMod p) ^ (m + t.val) * d i := by
          rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
          exact Finset.sum_congr rfl fun u _ => by simp only [fS, vS, pow_add]; ring
        rw [hrew, hlin t]
      have hdet : (Matrix.vandermonde fS).transpose.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
        exact fun _ _ h => eS.injective (Subtype.ext (ha_inj h))
      have hvS := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
      ext i
      have hd_i : d i = 0 := by
        by_cases hi : i ∈ S
        · have hv0 : vS (eS.symm ⟨i, hi⟩) = 0 := congr_fun hvS (eS.symm ⟨i, hi⟩)
          dsimp only [vS] at hv0
          rw [Equiv.apply_symm_apply] at hv0
          have hnz : fS (eS.symm ⟨i, hi⟩) ≠ 0 := by
            simpa [fS] using (Finset.mem_filter.mp (hS_sub hi)).2
          exact (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero m hnz)
        · exact hd_notS i hi
      have hw_eq : w₁ i = w₂ i := by
        have hv := congrArg ZMod.val (sub_eq_zero.mp hd_i)
        rwa [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (z₁ i).isLt)),
          ZMod.val_natCast_of_lt
            (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (z₂ i).isLt))] at hv
      exact_mod_cast (hdec₁ i).trans (hw_eq ▸ (hdec₂ i).symm)
    calc fiber.card ≤ (Finset.univ : Finset ({i : Fin k // i ∉ S} → Fin p)).card :=
          (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card (Finset.subset_univ _)
      _ = p ^ m := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
          congr 1
          have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
            (p := (· ∈ S))
          rw [show (Finset.univ.filter (· ∈ S)) = S by ext; simp, Finset.card_univ,
            Fintype.card_fin, hS_card] at h1
          omega
  rw [card_eq_sum_fiber _ _ proj hmaps]
  exact (Finset.sum_le_sum hfiber).trans (by simp [mul_comm])

lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t - 1), by ring⟩
  · exact ⟨(2 * t + 1) * t, by simp; ring⟩

/-- **Linnik's Congruence Lemma**: at most `k! * p ^ (m * (m - 1) / 2)` distinct-mod-`p` roots. -/
lemma card_linnikSols {p k m : ℕ} (hp : p.Prime) (hpk : k < p)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) (c : Fin k → ℤ) :
    (linnikSols p k m c).card ≤ k.factorial * p ^ (m * (m - 1) / 2) := by
  induction m with
  | zero => omega
  | succ m' ih =>
    rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
    · simpa using card_linnikSols_one hp hpk c
    · calc (linnikSols p k (m' + 1) c).card
        _ ≤ p ^ m' * (k.factorial * p ^ (m' * (m' - 1) / 2)) :=
            (card_linnikSols_succ hp hpk hm'_pos (by omega) c).trans
              (Nat.mul_le_mul_left _ (ih hm'_pos (by omega)))
        _ = k.factorial * p ^ (m' + m' * (m' - 1) / 2) := by rw [pow_add]; ring
        _ = k.factorial * p ^ ((m' + 1) * m' / 2) := by
            congr 2
            rcases two_dvd_mul_pred m' with ⟨q, hq⟩
            have h1 : m' * (m' - 1) / 2 = q := by omega
            have h2 : (m' + 1) * m' = 2 * m' + 2 * q := by
              rw [← hq]; (cases m' <;> simp); ring
            omega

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
  ext j; simp only [powTuple, Pi.add_apply]
  rw [← Equiv.sum_comp (splitFin hks), Fintype.sum_sum_type]

lemma JSet_wellSpaced_le_head {s k Y p : ℕ} (hks : k < s) :
    JSet (wellSpacedSet s k Y p) k ≤ (s.choose k) ^ 2 * JSet (wellSpacedHead hks.le Y p) k := by
  let e := splitFin hks.le
  let W₀ := wellSpacedHead hks.le Y p
  let W_of (I : Finset (Fin s)) :=
    (boxSet s Y).filter fun x => Set.InjOn (fun i : Fin s => (x i : ZMod p)) I
  let P := (Finset.univ : Finset (Fin s)).powersetCard k
  have hcov : wellSpacedSet s k Y p ⊆ P.biUnion W_of := fun x hx => by
    simp only [wellSpacedSet, Finset.mem_filter] at hx
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hx.2
    have hex : ∀ a ∈ T, ∃ i : Fin s, (x i : ZMod p) = a := fun a ha => by
      rcases Finset.mem_image.mp (hT_sub ha) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let pick (a : ZMod p) : Fin s := if h : a ∈ T then Classical.choose (hex a h) else ⟨0, by omega⟩
    have hps (a : ZMod p) (ha : a ∈ T) : (x (pick a) : ZMod p) = a := by
      simpa [pick, ha] using Classical.choose_spec (hex a ha)
    have hp_inj : Set.InjOn pick T := fun a₁ h₁ a₂ h₂ h => by rw [← hps a₁ h₁, ← hps a₂ h₂, h]
    refine Finset.mem_biUnion.mpr ⟨T.image pick, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injOn hp_inj, hT_card]⟩, Finset.mem_filter.mpr ⟨hx.1, ?_⟩⟩
    intro i₁ hi₁ i₂ hi₂ heq
    rcases Finset.mem_image.mp hi₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨a₂, ha₂, rfl⟩
    dsimp only at heq; rw [hps a₁ ha₁, hps a₂ ha₂] at heq; rw [heq]
  have hW_eq : ∀ I ∈ P, JSet (W_of I) k = JSet W₀ k := fun I hI => by
    have hIc : I.card = k := (Finset.mem_powersetCard.mp hI).2
    let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simp [hIc])).symm
    let eIc : Fin (s - k) ≃ (Iᶜ : Finset (Fin s)) :=
      (Fintype.equivFinOfCardEq (by simp [hIc])).symm
    let σ : Fin s ≃ Fin s := e.symm.trans <| (Equiv.sumCongr eI eIc).trans <|
      (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by simp))).trans
        (Equiv.Set.sumCompl (I : Set (Fin s)))
    have hσ (i : Fin k) : σ (e (Sum.inl i)) = (eI i).1 := by
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply]; rfl
    have himg : W₀ = (W_of I).image (· ∘ σ) := by
      ext x; simp only [Finset.mem_image, W₀, wellSpacedHead, W_of, Finset.mem_filter]
      refine ⟨fun hx => ⟨x ∘ σ.symm, ⟨mem_boxSet.mpr fun i => (mem_boxSet.mp hx.1) _, ?_⟩,
        by ext; simp⟩, ?_⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        let j₁ := eI.symm ⟨i₁, hi₁⟩; let j₂ := eI.symm ⟨i₂, hi₂⟩
        have h1 : σ.symm i₁ = e (Sum.inl j₁) := σ.symm_apply_eq.mpr (by simp [hσ, j₁])
        have h2 : σ.symm i₂ = e (Sum.inl j₂) := σ.symm_apply_eq.mpr (by simp [hσ, j₂])
        have hj : j₁ = j₂ := hx.2 (by simpa [h1, h2] using heq)
        simpa [j₁, j₂] using congrArg (fun j => (eI j).1) hj
      · rintro ⟨y, ⟨hy_b, hy_i⟩, rfl⟩
        refine ⟨mem_boxSet.mpr fun i => (mem_boxSet.mp hy_b) _, fun j₁ j₂ heq => ?_⟩
        exact Sum.inl.inj (e.injective (σ.injective
          (hy_i (by rw [hσ]; exact (eI j₁).2) (by rw [hσ]; exact (eI j₂).2) heq)))
    rw [himg, JSet_image_comp_equiv]
  calc JSet (wellSpacedSet s k Y p) k
    _ ≤ P.card * ∑ I ∈ P, JSet (W_of I) k := (JSet_mono hcov).trans (JSet_biUnion_le P W_of)
    _ = (s.choose k) ^ 2 * JSet W₀ k := by
        rw [Finset.sum_congr rfl hW_eq]; simp [P, sq, mul_assoc]

lemma JSet_wellSpacedHead_le_sum {s k Y p : ℕ} [NeZero p] (hks : k < s) :
    JSet (wellSpacedHead hks.le Y p) k ≤
      p ^ (2 * (s - k) - 1) * ∑ a : ZMod p, JSet (wellSpacedHeadRes hks.le Y p a) k := by
  let e := splitFin hks.le
  let W₀ := wellSpacedHead hks.le Y p
  let N := 2 * s * Y ^ k + 1
  have hN : 0 < N := Nat.succ_pos _
  let U (t : Fin k → Fin N) : ℂ :=
    ∑ u ∈ distinctBox k Y p, eChar (∑ j : Fin k, (powTuple k u j : ℝ) * ((t j).val : ℝ) / N)
  let f (a : ZMod p) (t : Fin k → Fin N) : ℂ :=
    ∑ y ∈ resSet Y p a, eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N)
  have hSplit (S : Finset ℤ) (hS : S ⊆ Finset.Ico 0 Y) (t : Fin k → Fin N) :
      (∑ x ∈ W₀.filter (fun x => ∀ i, x (e (Sum.inr i)) ∈ S),
          eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / N)) =
        U t * (∑ y ∈ S,
          eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N)) ^ (s - k) := by
    have hV : (∑ y ∈ S, eChar (∑ j : Fin k,
          ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N)) ^ (s - k) =
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (s - k) => S),
          eChar (∑ j : Fin k, (powTuple k v j : ℝ) * ((t j).val : ℝ) / N) := by
      rw [sum_piFinset_eChar_powTuple (fun _ : Fin (s - k) => S) t]; simp
    rw [hV, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ => (fun i => x (e (Sum.inl i)), fun i => x (e (Sum.inr i))))
      (fun x hx => ?_) (fun x₁ _ x₂ _ heq => ?_) (fun p' hp' => ?_) (fun x _ => ?_)
    · simp only [W₀, wellSpacedHead, Finset.mem_filter] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_boxSet.mpr fun _ => (mem_boxSet.mp hx.1.1) _, hx.1.2⟩, Fintype.mem_piFinset.mpr hx.2⟩
    · ext i; obtain ⟨z, rfl⟩ := e.surjective i
      rcases z with j | j
      · exact congr_fun (Prod.mk.inj heq).1 j
      · exact congr_fun (Prod.mk.inj heq).2 j
    · rcases Finset.mem_product.mp hp' with ⟨hu, hv⟩
      have hu' := Finset.mem_filter.mp hu
      refine ⟨fun i => Sum.elim p'.1 p'.2 (e.symm i), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun i => ?_, fun j₁ j₂ heq => hu'.2
          (by simpa [e] using heq)⟩, fun j => by simpa [e] using Fintype.mem_piFinset.mp hv j⟩,
        by simp⟩
      rcases e.symm i with j | j
      · exact (mem_boxSet.mp hu'.1) j
      · exact Finset.mem_Ico.mp (hS (Fintype.mem_piFinset.mp hv j))
    · rw [← eChar_add, powTuple_splitFin hks.le x, ← Finset.sum_add_distrib]
      exact congrArg eChar
        (Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; push_cast; ring)
  have hW_f (t : Fin k → Fin N) :
      (∑ x ∈ W₀, eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / N)) =
        U t * (∑ a : ZMod p, f a t) ^ (s - k) := by
    have hW0 : W₀.filter (fun x => ∀ i, x (e (Sum.inr i)) ∈ Finset.Ico (0 : ℤ) Y) = W₀ :=
      Finset.filter_eq_self.mpr fun x hx i =>
        Finset.mem_Ico.mpr ((mem_boxSet.mp (Finset.mem_filter.mp hx).1) _)
    have hF : ∑ a : ZMod p, f a t = ∑ y ∈ Finset.Ico (0 : ℤ) Y,
        eChar (∑ j : Fin k, ((y ^ (j.val + 1) : ℤ) : ℝ) * ((t j).val : ℝ) / N) := by
      rw [← Finset.sum_biUnion fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun y h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [resSet]
    rw [← hW0, hSplit _ subset_rfl t, hF]
  have hWr_f (a : ZMod p) (t : Fin k → Fin N) :
      (∑ x ∈ wellSpacedHeadRes hks.le Y p a,
          eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / N)) =
        U t * (f a t) ^ (s - k) := by
    have heq : wellSpacedHeadRes hks.le Y p a =
        W₀.filter (fun x => ∀ i, x (e (Sum.inr i)) ∈ resSet Y p a) := by
      ext x; simp only [wellSpacedHeadRes, W₀, resSet, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨hx, ha⟩ => ⟨hx, fun i => ⟨(mem_boxSet.mp (Finset.mem_filter.mp hx).1) _, ha i⟩⟩,
        fun ⟨hx, ha⟩ => ⟨hx, fun i => (ha i).2⟩⟩
    rw [heq, hSplit (resSet Y p a) (Finset.filter_subset _ _) t]
  suffices hreal : ((N ^ k : ℕ) : ℝ) * (JSet W₀ k : ℝ) ≤
      ((N ^ k : ℕ) : ℝ) * (((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
        ∑ a : ZMod p, (JSet (wellSpacedHeadRes hks.le Y p a) k : ℝ)) from
    by exact_mod_cast le_of_mul_le_mul_left hreal (by positivity)
  rw [JSet_eq_fourier_sum hN W₀ fun _ hx _ hy j =>
    boxSet_powTuple_bound (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 j]
  calc ∑ t : Fin k → Fin N,
        ‖∑ x ∈ W₀, eChar (∑ j : Fin k, (powTuple k x j : ℝ) * ((t j).val : ℝ) / N)‖ ^ 2
    _ = ∑ t : Fin k → Fin N, ‖U t‖ ^ 2 * ‖∑ a : ZMod p, f a t‖ ^ (2 * (s - k)) :=
        Finset.sum_congr rfl fun t _ => by
          rw [hW_f t, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (s - k) 2]
    _ ≤ ∑ t : Fin k → Fin N,
          ‖U t‖ ^ 2 * ((p : ℝ) ^ (2 * (s - k) - 1) * ∑ a : ZMod p, ‖f a t‖ ^ (2 * (s - k))) :=
        Finset.sum_le_sum fun t _ => by
          have hp_m := pow_sum_le_card_mul_sum_pow Finset.univ
            (fun a : ZMod p => ‖f a t‖) (fun _ _ => norm_nonneg _) (n := 2 * (s - k)) (by omega)
          rw [Finset.card_univ, ZMod.card] at hp_m
          gcongr
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans hp_m
    _ = ((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
          ∑ a : ZMod p, ∑ t : Fin k → Fin N, ‖U t‖ ^ 2 * ‖f a t‖ ^ (2 * (s - k)) := by
        simp_rw [← mul_assoc, mul_comm (‖U _‖ ^ 2) ((p : ℝ) ^ _), mul_assoc, Finset.mul_sum]
        rw [Finset.sum_comm]; simp_rw [Nat.cast_pow]
    _ = ((N ^ k : ℕ) : ℝ) * (((p ^ (2 * (s - k) - 1) : ℕ) : ℝ) *
          ∑ a : ZMod p, (JSet (wellSpacedHeadRes hks.le Y p a) k : ℝ)) := by
        rw [mul_left_comm ((N ^ k : ℕ) : ℝ)]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [JSet_eq_fourier_sum hN (wellSpacedHeadRes hks.le Y p a) fun _ hx _ hy j =>
          boxSet_powTuple_bound
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 j]
        exact Finset.sum_congr rfl fun t _ => by
          rw [hWr_f a t, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (s - k) 2]

lemma JSet_wellSpacedHeadRes_le {s k Y p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk : k < p)
    (hks : k < s) (hYp : Y ≤ p ^ k) (a : ZMod p) :
    JSet (wellSpacedHeadRes hks.le Y p a) k ≤
      Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k ((Y + p - 1) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := splitFin hks.le
  let M := (Y + p - 1) / p
  let a₀ : ℤ := a.val
  let W_a := wellSpacedHeadRes hks.le Y p a
  let pairSet := (W_a ×ˢ W_a).filter fun q => powTuple k q.1 = powTuple k q.2
  let uPairs := (distinctBox k Y p ×ˢ distinctBox k Y p).filter fun uu =>
    ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣
      (powTuple k (fun i => uu.2 i - a₀) j - powTuple k (fun i => uu.1 i - a₀) j)
  let diffOf (uu : (Fin k → ℤ) × (Fin k → ℤ)) (j : Fin k) : ℤ :=
    (powTuple k (fun i => uu.2 i - a₀) j - powTuple k (fun i => uu.1 i - a₀) j) /
      ((p : ℤ) ^ (j.val + 1))
  let wPairsOf (uu : (Fin k → ℤ) × (Fin k → ℤ)) :=
    ((boxSet (s - k) M) ×ˢ (boxSet (s - k) M)).filter fun ww =>
      powTuple k ww.1 - powTuple k ww.2 = diffOf uu
  let toSigma (q : (Fin s → ℤ) × (Fin s → ℤ)) :
      Σ _ : (Fin k → ℤ) × (Fin k → ℤ), (Fin (s - k) → ℤ) × (Fin (s - k) → ℤ) :=
    ⟨(fun i => q.1 (e (Sum.inl i)), fun i => q.2 (e (Sum.inl i))),
     (fun i => (q.1 (e (Sum.inr i)) - a₀) / p, fun i => (q.2 (e (Sum.inr i)) - a₀) / p)⟩
  have hdiv_w : ∀ x ∈ W_a, ∀ i : Fin (s - k),
      (p : ℤ) * ((x (e (Sum.inr i)) - a₀) / p) + a₀ = x (e (Sum.inr i)) ∧
      0 ≤ (x (e (Sum.inr i)) - a₀) / (p : ℤ) ∧ (x (e (Sum.inr i)) - a₀) / (p : ℤ) < M :=
    fun x hx i => by
      have hxb :=
        (mem_boxSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (e (Sum.inr i))
      exact res_ediv_spec hp.pos hxb.1 hxb.2 ((Finset.mem_filter.mp hx).2 i)
  have hmaps_sigma : ∀ q ∈ pairSet, toSigma q ∈ uPairs.sigma wPairsOf := fun q hq => by
    have hq' := Finset.mem_filter.mp hq
    have ⟨hq1, hq2⟩ := Finset.mem_product.mp hq'.1
    have hshift := (powTuple_shift_eq_iff (-a₀)).mpr hq'.2
    rw [powTuple_splitFin hks.le, powTuple_splitFin hks.le] at hshift
    have hcoord (j : Fin k) : ((p : ℤ) ^ (j.val + 1)) *
        (powTuple k (fun i => (q.1 (e (Sum.inr i)) - a₀) / p) j -
          powTuple k (fun i => (q.2 (e (Sum.inr i)) - a₀) / p) j) =
        powTuple k (fun i => q.2 (e (Sum.inl i)) - a₀) j -
          powTuple k (fun i => q.1 (e (Sum.inl i)) - a₀) j := by
      have hj := congr_fun hshift j
      simp only [Pi.add_apply] at hj
      have hw1 : (fun i : Fin (s - k) => q.1 (e (Sum.inr i)) + -a₀) =
          fun i => (p : ℤ) * ((q.1 (e (Sum.inr i)) - a₀) / p) :=
        funext fun i => by linarith [(hdiv_w q.1 hq1 i).1]
      have hw2 : (fun i : Fin (s - k) => q.2 (e (Sum.inr i)) + -a₀) =
          fun i => (p : ℤ) * ((q.2 (e (Sum.inr i)) - a₀) / p) :=
        funext fun i => by linarith [(hdiv_w q.2 hq2 i).1]
      rw [hw1, hw2] at hj
      simp only [powTuple, mul_pow, ← Finset.mul_sum, ← sub_eq_add_neg] at hj ⊢
      linarith
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun _ => (mem_boxSet.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1) _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2⟩,
       Finset.mem_filter.mpr ⟨mem_boxSet.mpr fun _ => (mem_boxSet.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1) _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2⟩⟩,
      fun j => ⟨_, (hcoord j).symm⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_boxSet.mpr fun i => (hdiv_w q.1 hq1 i).2,
       mem_boxSet.mpr fun i => (hdiv_w q.2 hq2 i).2⟩, funext fun j => ?_⟩⟩
    simp only [Pi.sub_apply, diffOf, toSigma, ← hcoord j]
    exact (Int.mul_ediv_cancel_left _ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).symm
  have hinj_sigma : Set.InjOn toSigma pairSet := fun q₁ hq₁ q₂ hq₂ heq => by
    have ⟨hq₁1, hq₁2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1
    have ⟨hq₂1, hq₂2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1
    have h1 := congrArg Sigma.fst heq
    have h2 : (toSigma q₁).2 = (toSigma q₂).2 := by simpa using congrArg Sigma.snd heq
    ext i <;> obtain ⟨z, rfl⟩ := e.surjective i <;> rcases z with j | j
    · exact congr_fun (Prod.mk.inj h1).1 j
    · have hw := congr_fun (Prod.mk.inj h2).1 j
      have hd1 := (hdiv_w q₁.1 hq₁1 j).1
      rw [hw] at hd1; linarith [(hdiv_w q₂.1 hq₂1 j).1]
    · exact congr_fun (Prod.mk.inj h1).2 j
    · have hw := congr_fun (Prod.mk.inj h2).2 j
      have hd1 := (hdiv_w q₁.2 hq₁2 j).1
      rw [hw] at hd1; linarith [(hdiv_w q₂.2 hq₂2 j).1]
  have huPairs_card : uPairs.card ≤ Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
    rw [card_eq_sum_fiber _ (distinctBox k Y p) Prod.fst
      fun _ h => (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1]
    have hfib : ∀ u ∈ distinctBox k Y p,
        (uPairs.filter fun uu => uu.1 = u).card ≤ k.factorial * p ^ (k * (k - 1) / 2) :=
      fun u _ => by
        let c := powTuple k fun i => u i - a₀
        have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := by exact_mod_cast pow_pos hp.pos k
        let toL (uu : (Fin k → ℤ) × (Fin k → ℤ)) (i : Fin k) : Fin (p ^ k) :=
          ⟨((uu.2 i - a₀) % (p : ℤ) ^ k).toNat, Int.ofNat_lt.mp (by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')]
            exact_mod_cast Int.emod_lt_of_pos _ hpk_pos)⟩
        have hmaps_L : ∀ uu ∈ uPairs.filter (fun uu => uu.1 = u),
            toL uu ∈ linnikSols p k k c := fun uu huu => by
          have ⟨huu_p, huu1⟩ := Finset.mem_filter.mp huu
          have ⟨huu_prod, hd⟩ := Finset.mem_filter.mp huu_p
          have ⟨_, hu2⟩ := Finset.mem_product.mp huu_prod
          have hd_pk (i : Fin k) : ((p : ℤ) ^ k) ∣ (((toL uu i).val : ℤ) - (uu.2 i - a₀)) := by
            refine ⟨-((uu.2 i - a₀) / (p : ℤ) ^ k), ?_⟩
            have := Int.emod_add_mul_ediv (uu.2 i - a₀) ((p : ℤ) ^ k)
            have := Int.toNat_of_nonneg (Int.emod_nonneg (uu.2 i - a₀) hpk_pos.ne')
            dsimp only [toL] at *; linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ heq => ?_, fun j => ?_⟩
          · have hmp (i : Fin k) : (((toL uu i).val : ℕ) : ZMod p) = (uu.2 i : ZMod p) - a := by
              have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
                (dvd_trans (dvd_pow_self _ (by omega)) (hd_pk i))
              simpa [a₀, sub_eq_zero] using h0
            exact (Finset.mem_filter.mp hu2).2 (by simpa [hmp] using heq)
          · rw [show min (j.val + 1) k = j.val + 1 by omega]
            have hd_diff : ((p : ℤ) ^ (j.val + 1)) ∣
                ((∑ i : Fin k, ((toL uu i).val : ℤ) ^ (j.val + 1)) -
                  powTuple k (fun i => uu.2 i - a₀) j) := by
              simp only [powTuple, ← Finset.sum_sub_distrib]
              exact Finset.dvd_sum fun i _ => dvd_trans
                (dvd_trans (pow_dvd_pow _ (by omega)) (hd_pk i)) (sub_dvd_pow_sub_pow _ _ _)
            simpa [c, huu1] using dvd_add hd_diff (hd j)
        have hinj_L : Set.InjOn toL (uPairs.filter fun uu => uu.1 = u) :=
          fun uu₁ h₁ uu₂ h₂ heq => by
            have ⟨h₁p, h₁u⟩ := Finset.mem_filter.mp h₁
            have ⟨h₂p, h₂u⟩ := Finset.mem_filter.mp h₂
            have hb₁ := mem_boxSet.mp
              (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁p).1).2).1
            have hb₂ := mem_boxSet.mp
              (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂p).1).2).1
            refine Prod.ext (h₁u.trans h₂u.symm) (funext fun i => ?_)
            have hv : (((uu₁.2 i - a₀) % (p : ℤ) ^ k).toNat : ℤ) =
                (((uu₂.2 i - a₀) % (p : ℤ) ^ k).toNat : ℤ) :=
              by exact_mod_cast congrArg Fin.val (congr_fun heq i)
            rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne'),
              Int.toNat_of_nonneg (Int.emod_nonneg _ hpk_pos.ne')] at hv
            have hdvd : ((p : ℤ) ^ k) ∣ (uu₁.2 i - uu₂.2 i) :=
              ⟨(uu₁.2 i - a₀) / (p : ℤ) ^ k - (uu₂.2 i - a₀) / (p : ℤ) ^ k, by
                linarith [Int.emod_add_mul_ediv (uu₁.2 i - a₀) ((p : ℤ) ^ k),
                  Int.emod_add_mul_ediv (uu₂.2 i - a₀) ((p : ℤ) ^ k)]⟩
            rcases hdvd with ⟨q, hq⟩
            have hYpZ : (Y : ℤ) ≤ (p : ℤ) ^ k := by exact_mod_cast hYp
            have h1 := (hb₁ i).2.trans_le hYpZ
            have h2 := (hb₂ i).2.trans_le hYpZ
            have hq0 : q = 0 := by
              by_contra hqne; rcases lt_or_gt_of_ne hqne with hql | hqg
              · have : q ≤ -1 := by omega
                nlinarith [(hb₁ i).1]
              · have : 1 ≤ q := by omega
                nlinarith [(hb₂ i).1]
            subst hq0; linarith
        exact (Finset.card_image_of_injOn hinj_L).symm ▸
          (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_L)).trans
            (card_linnikSols hp hpk hk le_rfl c)
    calc ∑ u ∈ distinctBox k Y p, (uPairs.filter fun uu => uu.1 = u).card
      _ ≤ (distinctBox k Y p).card * (k.factorial * p ^ (k * (k - 1) / 2)) :=
          (Finset.sum_le_sum hfib).trans (by simp)
      _ ≤ Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) := by
          rw [← card_boxSet k Y]; exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  calc JSet W_a k = (pairSet.image toSigma).card := (Finset.card_image_of_injOn hinj_sigma).symm
    _ ≤ ∑ uu ∈ uPairs, (wPairsOf uu).card :=
        (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_sigma)).trans
          (Finset.card_sigma uPairs wPairsOf).le
    _ ≤ uPairs.card * J (s - k) k M :=
        (Finset.sum_le_sum fun uu _ => diffCount_le_JSet _ (diffOf uu)).trans (by simp [J])
    _ ≤ Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k M :=
        Nat.mul_le_mul_right _ huPairs_card

/-- Well-spaced reduction bound for prime `p > k`, `k < s`, `Y ≤ p ^ k`. -/
lemma JSet_wellSpaced_le {s k Y p : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpk : k < p)
    (hks : k < s) (hYp : Y ≤ p ^ k) :
    JSet (wellSpacedSet s k Y p) k ≤
      (s.choose k) ^ 2 * k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) *
        Y ^ k * J (s - k) k ((Y + p - 1) / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let M := (Y + p - 1) / p
  calc JSet (wellSpacedSet s k Y p) k
    _ ≤ (s.choose k) ^ 2 * (p ^ (2 * (s - k) - 1) *
          ∑ a : ZMod p, JSet (wellSpacedHeadRes hks.le Y p a) k) :=
        (JSet_wellSpaced_le_head hks).trans
          (Nat.mul_le_mul_left _ (JSet_wellSpacedHead_le_sum hks))
    _ ≤ (s.choose k) ^ 2 * (p ^ (2 * (s - k) - 1) *
          ∑ _a : ZMod p, (Y ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * J (s - k) k M)) :=
        Nat.mul_le_mul_left _ <| Nat.mul_le_mul_left _ <|
          Finset.sum_le_sum fun a _ => JSet_wellSpacedHeadRes_le hp hk hpk hks hYp a
    _ = (s.choose k) ^ 2 * k.factorial * p ^ (2 * (s - k) + k * (k - 1) / 2) *
          Y ^ k * J (s - k) k M := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, pow_add]
        have hp_pow : p ^ (2 * (s - k) - 1) * p = p ^ (2 * (s - k)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        linear_combination (s.choose k) ^ 2 * k.factorial * p ^ (k * (k - 1) / 2) *
          Y ^ k * J (s - k) k M * hp_pow

/-- Auxiliary Vinogradov exponent `Δ(k, l) = (k(k + 1)/2) * (1 - (1 - 1/k)^l)`. -/
def vmvDelta (k l : ℕ) : ℝ :=
  ((k * (k + 1) : ℝ) / 2) * (1 - (1 - 1 / (k : ℝ)) ^ l)

/-- Auxiliary Vinogradov step constant `B(s, k) = 4 * (128 * k)^(2s) * s^(2k)`. -/
def vmvConst (s k : ℕ) : ℝ :=
  4 * (128 * (k : ℝ)) ^ (2 * s) * (s : ℝ) ^ (2 * k)

lemma vmvDelta_nonneg {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : 0 ≤ vmvDelta k l := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
  have h2 : (1 - 1 / (k : ℝ)) ^ l ≤ 1 :=
    pow_le_one₀ h1 (by linarith [show 0 ≤ 1 / (k : ℝ) by positivity])
  unfold vmvDelta; exact mul_nonneg (by positivity) (by linarith)

lemma vmvDelta_le_sq {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : vmvDelta k l ≤ (k : ℝ) ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpow : 0 ≤ (1 - 1 / (k : ℝ)) ^ l :=
    pow_nonneg (by rw [sub_nonneg, div_le_one hk_pos]; linarith) l
  unfold vmvDelta; nlinarith

lemma vmvDelta_succ {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    vmvDelta k (l + 1) = ((k : ℝ) + 1) / 2 + (1 - 1 / (k : ℝ)) * vmvDelta k l := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold vmvDelta; rw [pow_succ]; field_simp [hk_ne]; ring

lemma vmvConst_ge_one {s k : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) : 1 ≤ vmvConst s k := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (128 * (k : ℝ)) ^ (2 * s) := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) := one_le_pow₀ (by exact_mod_cast hs)
  unfold vmvConst; nlinarith

lemma vmvConst_mono_s {s₁ s₂ k : ℕ} (hk : 2 ≤ k) (hs : s₁ ≤ s₂) :
    vmvConst s₁ k ≤ vmvConst s₂ k := by
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold vmvConst
  have h1 : (128 * (k : ℝ)) ^ (2 * s₁) ≤ (128 * (k : ℝ)) ^ (2 * s₂) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (s₁ : ℝ) ^ (2 * k) ≤ (s₂ : ℝ) ^ (2 * k) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _
  gcongr

private lemma p_pow_le_rpow {Y p k : ℕ} (hY : 0 < (Y : ℝ))
    (hp_up : (p : ℝ) ≤ 4 * (Y : ℝ) ^ (1 / (k : ℝ))) (e : ℕ) :
    (p : ℝ) ^ e ≤ (4 : ℝ) ^ e * (Y : ℝ) ^ ((e : ℝ) / (k : ℝ)) := by
  calc (p : ℝ) ^ e ≤ (4 * (Y : ℝ) ^ (1 / (k : ℝ))) ^ e :=
        pow_le_pow_left₀ (Nat.cast_nonneg p) hp_up e
    _ = (4 : ℝ) ^ e * (Y : ℝ) ^ ((e : ℝ) / (k : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul hY.le, one_div_mul_eq_div]

private lemma M_rpow_le_rpow {Y M k s : ℕ} (hY : 0 < (Y : ℝ)) (hM : 0 < (M : ℝ))
    (hM_up : (M : ℝ) ≤ 2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ))) {e : ℝ} (he0 : 0 ≤ e)
    (hes : e ≤ (2 * s : ℕ)) :
    (M : ℝ) ^ e ≤ (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e) := by
  calc (M : ℝ) ^ e ≤ (2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e := Real.rpow_le_rpow hM.le hM_up he0
    _ = (2 : ℝ) ^ e * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * ((Y : ℝ) ^ (1 - 1 / (k : ℝ))) ^ e := by gcongr; norm_num
    _ = (2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e) := by
        rw [Real.rpow_natCast, ← Real.rpow_mul hY.le]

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
  have hks_lt : k < s := by nlinarith
  set M := (Y + p - 1) / p
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  set e_p : ℕ := 2 * (s - k) + k * (k - 1) / 2
  have hcf : ((s.choose k) ^ 2 * k.factorial : ℝ) ≤ (s : ℝ) ^ (2 * k) := by
    have h1 : s.choose k * k.factorial ≤ s ^ k :=
      mul_comm (s.choose k) k.factorial ▸ Nat.descFactorial_eq_factorial_mul_choose s k ▸
        Nat.descFactorial_le_pow s k
    exact_mod_cast (by calc (s.choose k) ^ 2 * k.factorial
      _ = s.choose k * (s.choose k * k.factorial) := by ring
      _ ≤ s ^ k * s ^ k := Nat.mul_le_mul (Nat.choose_le_pow s k) h1
      _ = s ^ (2 * k) := by rw [← pow_add, two_mul])
  have h2ep : 2 * e_p ≤ 5 * s := by
    have h2 : k * (k - 1) ≤ k ^ 2 := by nlinarith [Nat.sub_le k 1]
    have h3 : k ^ 2 ≤ s := by nlinarith
    dsimp only [e_p]; omega
  have hep_eq : (e_p : ℝ) = 2 * ((s : ℝ) - k) + (k * ((k : ℝ) - 1)) / 2 := by
    rcases two_dvd_mul_pred k with ⟨q, hq⟩
    have hqr : (2 : ℝ) * q = k * ((k : ℝ) - 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ k)] using congrArg (Nat.cast (R := ℝ)) hq.symm
    dsimp only [e_p]
    rw [show k * (k - 1) / 2 = q by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hks_lt.le]
    linarith
  set e_M : ℝ := 2 * ((s - k : ℕ) : ℝ) - vmvDelta k l
  have heM_nn : 0 ≤ e_M := by
    have h1 : k * (l + 1) = k * l + k := by ring
    have : (k : ℝ) ^ 2 ≤ ((s - k : ℕ) : ℝ) := by exact_mod_cast (show k ^ 2 ≤ s - k by omega)
    dsimp only [e_M]; linarith [vmvDelta_le_sq hk l]
  have heM_le : e_M ≤ (2 * s : ℕ) := by
    have : ((s - k : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s k
    dsimp only [e_M]; push_cast; linarith [vmvDelta_nonneg hk l]
  have hM_pow := M_rpow_le_rpow hY_pos hM_pos hM_upper heM_nn heM_le
  have hp_pow := p_pow_le_rpow hY_pos hp_upper e_p
  have hconst_ws : 2 * (s : ℝ) ^ (2 * k) * (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s) ≤
      vmvConst s k / 2 := by
    have h42 : (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s) ≤ (128 * (k : ℝ)) ^ (2 * s) := by
      calc (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s)
        _ ≤ (2 : ℝ) ^ (5 * s) * (2 : ℝ) ^ (2 * s) := mul_le_mul_of_nonneg_right
            (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
                exact pow_le_pow_right₀ (by norm_num) h2ep) (by positivity)
        _ = (128 : ℝ) ^ s := by
            rw [← pow_add, show 5 * s + 2 * s = 7 * s by ring,
              show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul]
        _ ≤ (128 * (k : ℝ)) ^ (2 * s) := (pow_le_pow_left₀ (by norm_num) (by linarith) s).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
    unfold vmvConst; nlinarith [show 0 ≤ (s : ℝ) ^ (2 * k) by positivity]
  have hB_pow : (vmvConst (s - k) k) ^ l ≤ (vmvConst s k) ^ l :=
    pow_le_pow_left₀ (by unfold vmvConst; positivity) (vmvConst_mono_s hk (Nat.sub_le s k)) l
  have hB_nn : 0 ≤ vmvConst s k := zero_le_one.trans (vmvConst_ge_one hk (by omega))
  have hJ_b : (J (s - k) k M : ℝ) ≤ (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
      ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)) :=
    hih.trans (by gcongr)
  have hws : (JSet (wellSpacedSet s k Y p) k : ℝ) ≤
      ((s.choose k) ^ 2 * k.factorial : ℝ) * (p : ℝ) ^ e_p * (Y : ℝ) ^ k * (J (s - k) k M : ℝ) :=
    by exact_mod_cast JSet_wellSpaced_le hp (by omega) hpk hks_lt hYp
  calc 2 * (JSet (wellSpacedSet s k Y p) k : ℝ)
    _ ≤ 2 * ((s : ℝ) ^ (2 * k) * ((4 : ℝ) ^ e_p * (Y : ℝ) ^ ((e_p : ℝ) / k)) *
          (Y : ℝ) ^ (k : ℝ) *
          ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_M)))) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (hws.trans (by gcongr)) (by norm_num)
    _ = (2 * (s : ℝ) ^ (2 * k) * (4 : ℝ) ^ e_p * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
        have hY_exp : (e_p : ℝ) / k + k + (1 - 1 / (k : ℝ)) * e_M =
            (2 * s : ℝ) - vmvDelta k (l + 1) := by
          rw [vmvDelta_succ hk l, hep_eq]; dsimp only [e_M]
          rw [Nat.cast_sub hks_lt.le]; field_simp [hk_pos.ne']; ring
        rw [← hY_exp, Real.rpow_add hY_pos, Real.rpow_add hY_pos]; ring
    _ ≤ (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by gcongr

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
  have hs_pos : 0 < s := by nlinarith
  set M := (Y + p - 1) / p
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  set e_Ms : ℝ := (2 * s : ℝ) - vmvDelta k l
  have heMs_nn : 0 ≤ e_Ms := by
    have : (k : ℝ) ^ 2 ≤ s := by exact_mod_cast (show k ^ 2 ≤ s by nlinarith)
    dsimp only [e_Ms]; linarith [vmvDelta_le_sq hk l]
  have heMs_le : e_Ms ≤ (2 * s : ℕ) := by
    dsimp only [e_Ms]; push_cast; linarith [vmvDelta_nonneg hk l]
  have hp_sing : (p : ℝ) ^ (2 * (k - 1)) ≤
      (4 : ℝ) ^ (2 * (k - 1)) * (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / k) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using p_pow_le_rpow hY_pos hp_upper (2 * (k - 1))
  have hM_sing := M_rpow_le_rpow hY_pos hM_pos hM_upper heMs_nn heMs_le
  have hY_exp : (2 * ((k : ℝ) - 1)) / k + (1 - 1 / (k : ℝ)) * e_Ms ≤
      (2 * s : ℝ) - vmvDelta k (l + 1) := by
    rw [vmvDelta_succ hk l]; dsimp only [e_Ms]
    have hks : (k : ℝ) ^ 2 ≤ s := by exact_mod_cast (show k ^ 2 ≤ s by nlinarith)
    have hdiff : ((2 * s : ℝ) - (((k : ℝ) + 1) / 2 + (1 - 1 / (k : ℝ)) * vmvDelta k l)) -
        ((2 * ((k : ℝ) - 1)) / k + (1 - 1 / (k : ℝ)) * ((2 * s : ℝ) - vmvDelta k l)) =
        (4 * (s : ℝ) - ((k : ℝ) ^ 2 + 5 * k - 4)) / (2 * k) := by field_simp [hk_pos.ne']; ring
    linarith [div_nonneg (show 0 ≤ 4 * (s : ℝ) - ((k : ℝ) ^ 2 + 5 * k - 4) by nlinarith)
      (show 0 ≤ 2 * (k : ℝ) by positivity)]
  have hconst_s : 2 * (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) ≤
      vmvConst s k / 2 := by
    have hprod : (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) ≤
        (128 * (k : ℝ)) ^ (2 * s) := by
      calc (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)
        _ ≤ (4 : ℝ) ^ (2 * s) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s) := by
            gcongr
            · norm_num
            · have : k ≤ s := by nlinarith
              omega
        _ = (8 * (k : ℝ)) ^ (2 * s) := by
            rw [← mul_pow, ← mul_pow]; exact congrArg (· ^ (2 * s)) (by ring)
        _ ≤ (128 * (k : ℝ)) ^ (2 * s) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hs2k : (1 : ℝ) ≤ (s : ℝ) ^ (2 * k) := one_le_pow₀ (by exact_mod_cast hs_pos)
    unfold vmvConst; nlinarith [show 0 ≤ (128 * (k : ℝ)) ^ (2 * s) by positivity]
  have hsing : (JSet (singularSet s k Y p) k : ℝ) ≤
      (p : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (J s k M : ℝ) := by
    have hc : (JSet (singularSet s k Y p) k : ℝ) ≤
        ((p ^ (k - 1) * k ^ s) ^ 2 : ℝ) * (J s k M : ℝ) :=
      by exact_mod_cast JSet_singular_le hs_pos (by omega) hpk.le
    simpa [mul_pow, ← pow_mul, mul_comm _ 2] using hc
  have hB_nn : 0 ≤ vmvConst s k := zero_le_one.trans (vmvConst_ge_one hk hs_pos)
  have hJ_b : (J s k M : ℝ) ≤ (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
      ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)) := hih.trans (by gcongr)
  calc 2 * (JSet (singularSet s k Y p) k : ℝ)
    _ ≤ 2 * (((4 : ℝ) ^ (2 * (k - 1)) * (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / k)) * (k : ℝ) ^ (2 * s) *
          ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
            ((2 : ℝ) ^ (2 * s) * (Y : ℝ) ^ ((1 - 1 / (k : ℝ)) * e_Ms)))) :=
        mul_le_mul_of_nonneg_left (hsing.trans (by gcongr)) (by norm_num)
    _ = (2 * (4 : ℝ) ^ (2 * (k - 1)) * (k : ℝ) ^ (2 * s) * (2 : ℝ) ^ (2 * s)) *
          (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * ((k : ℝ) - 1)) / k + (1 - 1 / (k : ℝ)) * e_Ms) := by
        rw [Real.rpow_add hY_pos]; ring
    _ ≤ (vmvConst s k / 2) * (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) *
          (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by gcongr

/-- **Vinogradov's Mean Value Theorem** (Iwaniec–Kowalski, Theorem 8.23). -/
theorem vinogradov_mvt (k l s Y : ℕ) (hk : 2 ≤ k) (hs : k * l + k ^ 2 ≤ s) (hY : 1 ≤ Y) :
    (J s k Y : ℝ) ≤
      (vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l) := by
  induction l generalizing s Y with
  | zero =>
    have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
    have hJ : (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := by exact_mod_cast J_le_pow s k Y
    simp only [vmvDelta, pow_zero, sub_self, mul_zero, sub_zero, one_mul]
    rw [show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact hJ.trans (le_mul_of_one_le_left (pow_nonneg hY_pos.le _)
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))))
  | succ l ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hY_pos : (0 : ℝ) < Y := by exact_mod_cast hY
    have hY_ge1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hs_pos : 1 ≤ s := by nlinarith
    by_cases hY_small : Y < k ^ k
    · have hJ : (J s k Y : ℝ) ≤ (Y : ℝ) ^ (2 * s) := by exact_mod_cast J_le_pow s k Y
      have hY_Δ : (Y : ℝ) ^ vmvDelta k (l + 1) ≤ (k : ℝ) ^ (k ^ 3) := by
        calc (Y : ℝ) ^ vmvDelta k (l + 1)
          _ ≤ (Y : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hY_ge1 (by push_cast; exact vmvDelta_le_sq hk _)
          _ ≤ ((k : ℝ) ^ k) ^ (k ^ 2) := by
              rw [Real.rpow_natCast]
              exact pow_le_pow_left₀ hY_pos.le (by exact_mod_cast hY_small.le) _
          _ = (k : ℝ) ^ (k ^ 3) := by rw [← pow_mul]; ring
      calc (J s k Y : ℝ)
        _ ≤ (Y : ℝ) ^ vmvDelta k (l + 1) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
            rw [← Real.rpow_add hY_pos, add_sub_cancel,
              show (2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
            exact hJ
        _ ≤ 1 * ((k : ℝ) ^ (k ^ 3) * (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right hY_Δ (by positivity)
        _ ≤ (vmvConst s k) ^ (l + 1) * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (one_le_pow₀ (vmvConst_ge_one hk hs_pos)) (by positivity)
    · push Not at hY_small
      let n : ℕ := ⌈(Y : ℝ) ^ (1 / (k : ℝ))⌉₊
      have hY_root : (k : ℝ) ≤ (Y : ℝ) ^ (1 / (k : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity)
          (show ((k : ℝ) ^ k) ≤ Y by exact_mod_cast hY_small) (show 0 ≤ 1 / (k : ℝ) by positivity)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one] at h1
      have hn_ge_k : k ≤ n := by exact_mod_cast hY_root.trans (Nat.le_ceil _)
      obtain ⟨p, hp_prime, hn_lt_p, hp_le_2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
      have hpk : k < p := hn_ge_k.trans_lt hn_lt_p
      have hY_lt_p : (Y : ℝ) ^ (1 / (k : ℝ)) < p :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_lt_p)
      have hYp : Y ≤ p ^ k := by
        have h1 := pow_le_pow_left₀ (by positivity) hY_lt_p.le k
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le, one_div_mul_cancel hk_pos.ne',
          Real.rpow_one] at h1
        exact_mod_cast h1
      have hp_upper : (p : ℝ) ≤ 4 * (Y : ℝ) ^ (1 / (k : ℝ)) := by
        have : (n : ℝ) < (Y : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
        have : (1 : ℝ) ≤ (Y : ℝ) ^ (1 / (k : ℝ)) :=
          (show (1 : ℝ) ≤ k by exact_mod_cast (by omega : 1 ≤ k)).trans hY_root
        have : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp_le_2n
        linarith
      let M := (Y + p - 1) / p
      have hM_ge1 : 1 ≤ M := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by omega)
      have hM_upper : (M : ℝ) ≤ 2 * (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        have hp_pos' : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
        have hdiv : (M : ℝ) ≤ ((Y + p - 1 : ℕ) : ℝ) / p :=
          (le_div_iff₀ hp_pos').mpr (by exact_mod_cast Nat.div_mul_le_self (Y + p - 1) p)
        have hYp_r : (Y : ℝ) / p ≤ (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          rw [Real.rpow_sub hY_pos, Real.rpow_one]
          exact div_le_div_of_nonneg_left hY_pos.le (by positivity) hY_lt_p.le
        have h1_le : (1 : ℝ) ≤ (Y : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.one_le_rpow hY_ge1
          (by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k))
        have h2 : ((Y + p - 1 : ℕ) : ℝ) / p ≤ (Y : ℝ) / p + 1 := by
          rw [← div_self hp_pos'.ne', ← add_div]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (Nat.sub_le (Y + p) 1)) hp_pos'.le
        linarith
      have hWS := vinogradov_mvt_wellSpaced_step hk hp_prime hpk hs hY hYp hp_upper hM_upper
        (ih (s - k) M (Nat.le_sub_of_add_le (by linarith)) hM_ge1)
      have hSing := vinogradov_mvt_singular_step hk hp_prime hpk hs hY hp_upper hM_upper
        (ih s M (by nlinarith) hM_ge1)
      have hsplit_J : (J s k Y : ℝ) ≤
          2 * (JSet (wellSpacedSet s k Y p) k : ℝ) + 2 * (JSet (singularSet s k Y p) k : ℝ) := by
        rw [J, boxSet_eq_wellSpaced_union_singular s k Y p]; exact_mod_cast JSet_union_le _ _
      calc (J s k Y : ℝ)
        _ ≤ _ := hsplit_J.trans (add_le_add hWS hSing)
        _ = (vmvConst s k) ^ (l + 1) * (k : ℝ) ^ (k ^ 3) *
              (Y : ℝ) ^ ((2 * s : ℝ) - vmvDelta k (l + 1)) := by rw [pow_succ]; ring

end SingmastersConjecture.Prerequisites
