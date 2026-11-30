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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Log
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.StrongGlobalBound.ComplexCurve

/-!
# Unconditional Global Multiplicity Bound `O(log t · (log₃ t)² / (log₂ t)³)` (H5 Stretch)

This module proves an unconditional global upper bound on Singmaster's multiplicity function `N(t)`
strictly improving both the MRSTT baseline `O(log t / (log log t)^(3/2 - δ))` and Kane (2004)'s
`O(log t · log₃ t / (log₂ t)²)`:
  `N(t) = O(log t · (log log log t)² / (log log t)³)`.

The proof combines:
1. The baseline interior bound `MRSTT` (`Outer.Basic.mrstt_base`, at `ε = 1/12`), reducing `N(t)` to
   `6 + 2 * outerLeftCount (1/12) t`, whose solutions all satisfy `m ≤ 32 * L / (log L)^(4/3)`.
2. Higher-order derivative bounds and strict signs for `Analytic.curve t` from
   `Outer.StrongGlobalBound.ComplexCurve.curve_iteratedDeriv_bounds`.
3. A `k`-th divided-difference Mean Value Theorem (`divDiff_eq_iteratedDeriv_div_factorial`) via
   `(k + 1)`-point Lagrange interpolation and `k`-fold Rolle's theorem.
4. A two-stage integer-point counting argument:
   - **Stage 1 (Vandermonde denominator)** on `[M₁, M₀]` (`M₁ = 160 * L * L₃ / L₂²`), giving
     `O(L * L₃ / L₂⁴)` solutions.
   - **Stage 2 (Factorial `D!` denominator)** on `[M₂, M₁]` (`M₂ = L * L₃² / L₂³`), using dyadic
     blocks `[M, 2M]` with `k = ⌈8 L / (M L₂)⌉`, `R = ⌊L₂ / (16 L₃)⌋`, `D = R * k`, summing
     geometrically to `O(L * L₃² / L₂³)` solutions.
   - **Stage 3 (Trivial column bound)** on `[2, M₂]`, contributing at most `M₂ = L * L₃² / L₂³`.
-/

@[expose] public section

open Real Filter Topology Asymptotics
open scoped BigOperators

namespace SingmastersConjecture.Outer

/-! ## Section 1: `k`-Fold Rolle's Theorem and Divided-Difference Mean Value Theorem -/

/-- The `k`-th divided difference of `f : ℝ → ℝ` at `k + 1` nodes `xs : Fin (k + 1) → ℝ`. -/
noncomputable def divDiff (f : ℝ → ℝ) {k : ℕ} (xs : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), f (xs i) / ∏ j ∈ Finset.univ.erase i, (xs i - xs j)

private lemma exists_iteratedDeriv_eq_zero_of_zeros :
    ∀ (k : ℕ) {g : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} (_hU : IsOpen U) (_hsub : Set.Icc a b ⊆ U)
      (xs : Fin (k + 1) → ℝ),
      StrictMono xs →
      (∀ i, xs i ∈ Set.Icc a b) →
      (∀ i, g (xs i) = 0) →
      (∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x) →
      ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last k)), iteratedDeriv k g ξ = 0
  | 0, g, _, _, _, _, _, xs, _, _, hzeros, _ =>
    ⟨xs 0, ⟨le_rfl, le_rfl⟩, by simpa [iteratedDeriv_zero] using hzeros 0⟩
  | k + 1, g, a, b, U, hU, hsub, xs, hxs, hmem, hzeros, hdiff => by
    have hstep : ∀ i : Fin (k + 1), ∃ y ∈ Set.Ioo (xs i.castSucc) (xs i.succ), deriv g y = 0 := by
      intro i
      have hlt : xs i.castSucc < xs i.succ := hxs (Fin.castSucc_lt_succ (i := i))
      have hcont : ContinuousOn g (Set.Icc (xs i.castSucc) (xs i.succ)) := by
        intro x hx
        have hxU : x ∈ U := hsub ⟨(hmem i.castSucc).1.trans hx.1, hx.2.trans (hmem i.succ).2⟩
        have hd0 := hdiff 0 (by omega) x hxU
        rw [iteratedDeriv_zero] at hd0
        exact hd0.continuousAt.continuousWithinAt
      exact exists_deriv_eq_zero hlt hcont ((hzeros i.castSucc).trans (hzeros i.succ).symm)
    choose ys hys_mem hys_zero using hstep
    have hys_mono : StrictMono ys := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := by
        change (i : ℕ) + 1 ≤ (j : ℕ)
        exact Nat.succ_le_of_lt hij
      exact lt_trans (hys_mem i).2
        ((hxs.monotone hle).trans_lt (hys_mem j).1)
    have hys_Icc : ∀ i, ys i ∈ Set.Icc a b := fun i =>
      ⟨(hmem i.castSucc).1.trans (hys_mem i).1.le, (hys_mem i).2.le.trans (hmem i.succ).2⟩
    have hdiff' : ∀ j < k, ∀ x ∈ U,
        HasDerivAt (iteratedDeriv j (deriv g)) (iteratedDeriv (j + 1) (deriv g) x) x := by
      intro j hj x hx
      have h1 : iteratedDeriv j (deriv g) = iteratedDeriv (j + 1) g :=
        (iteratedDeriv_succ' (n := j) (f := g)).symm
      have h2 : iteratedDeriv (j + 1) (deriv g) = iteratedDeriv (j + 2) g :=
        (iteratedDeriv_succ' (n := j + 1) (f := g)).symm
      rw [h1, h2]
      exact hdiff (j + 1) (by omega) x hx
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros k hU hsub ys
      hys_mono hys_Icc hys_zero hdiff'
    refine ⟨ξ, ?_, ?_⟩
    · have h0 : xs 0 ≤ ys 0 := (hys_mem 0).1.le
      have hlast : ys (Fin.last k) ≤ xs (Fin.last (k + 1)) := by
        have h := (hys_mem (Fin.last k)).2.le
        simpa [Fin.succ_last] using h
      exact ⟨h0.trans hξ_mem.1, hξ_mem.2.trans hlast⟩
    · rw [iteratedDeriv_succ']
      exact hξ_zero

private lemma iteratedDeriv_const_zero (c : ℝ) :
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, iteratedDeriv n (fun _ : ℝ => c) x = 0
  | 0, hn, _ => by omega
  | n + 1, _, x => by
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by ext u; exact deriv_const u c
    rw [h0]
    have hzero : ∀ m : ℕ, ∀ u : ℝ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) u = 0 := by
      intro m
      induction m with
      | zero => intro u; simp
      | succ m ih =>
        intro u
        rw [iteratedDeriv_succ]
        have hz : iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext ih
        rw [hz]
        exact deriv_const u 0
    exact hzero n x

private lemma iteratedDeriv_sub_const_ge_two (c : ℝ) :
    ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, iteratedDeriv n (fun u : ℝ => u - c) x = 0
  | 0, hn, _ => by omega
  | 1, hn, _ => by omega
  | n + 2, _, x => by
    rw [iteratedDeriv_succ']
    have h1 : deriv (fun u : ℝ => u - c) = fun _ => (1 : ℝ) := by
      ext u; exact ((hasDerivAt_id u).sub_const c).deriv
    rw [h1]
    exact iteratedDeriv_const_zero 1 (n + 1) (by omega) x

private lemma iteratedDeriv_linear_prod {ι : Type*} (c : ι → ℝ) :
    ∀ s : Finset ι,
      ContDiff ℝ ⊤ (fun x : ℝ => ∏ j ∈ s, (x - c j)) ∧
      (∀ n : ℕ, s.card < n → ∀ x : ℝ, iteratedDeriv n (fun u : ℝ => ∏ j ∈ s, (u - c j)) x = 0) ∧
      (∀ x : ℝ,
        iteratedDeriv s.card (fun u : ℝ => ∏ j ∈ s, (u - c j)) x = (s.card.factorial : ℝ)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const (c := (1 : ℝ)), ?_, ?_⟩
    · intro n hn x
      simpa using iteratedDeriv_const_zero 1 n (by simp at hn; omega) x
    · intro x; simp [iteratedDeriv_zero]
  | insert a s ha ih =>
    obtain ⟨hcdQ, hgtQ, heqQ⟩ := ih
    let L : ℝ → ℝ := fun u => u - c a
    let Q : ℝ → ℝ := fun u => ∏ j ∈ s, (u - c j)
    have hcdL : ContDiff ℝ ⊤ L := contDiff_id.sub contDiff_const
    have hfun : (fun u : ℝ => ∏ j ∈ insert a s, (u - c j)) = L * Q := by
      ext u; simp [L, Q, Finset.prod_insert ha, Pi.mul_apply]
    have hmul_form : ∀ (m : ℕ) (x : ℝ),
        iteratedDeriv (m + 1) (L * Q) x =
          L x * iteratedDeriv (m + 1) Q x + ((m + 1 : ℕ) : ℝ) * iteratedDeriv m Q x := by
      intro m x
      have hcdL' : ContDiffAt ℝ (m + 1) L x := (hcdL.of_le le_top).contDiffAt
      have hcdQ' : ContDiffAt ℝ (m + 1) Q x := (hcdQ.of_le le_top).contDiffAt
      rw [iteratedDeriv_mul hcdL' hcdQ']
      have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have htail : ∑ r ∈ Finset.Icc 2 (m + 1),
          ((m + 1).choose r : ℝ) * iteratedDeriv r L x * iteratedDeriv (m + 1 - r) Q x = 0 := by
        refine Finset.sum_eq_zero (fun r hr => ?_)
        rw [iteratedDeriv_sub_const_ge_two (c a) r (Finset.mem_Icc.mp hr).1 x]
        ring
      rw [htail, add_zero]
      have hd1 : iteratedDeriv 1 L x = 1 := by
        rw [iteratedDeriv_one]; exact ((hasDerivAt_id x).sub_const (c a)).deriv
      simp [iteratedDeriv_zero, hd1, Nat.choose_one_right]
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun]; exact hcdL.mul hcdQ
    · intro n hn x
      rw [Finset.card_insert_of_notMem ha] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hfun, hmul_form m x, hgtQ (m + 1) (by omega) x, hgtQ m (by omega) x]
      ring
    · intro x
      rw [Finset.card_insert_of_notMem ha, hfun, hmul_form s.card x,
        hgtQ (s.card + 1) (by omega) x, heqQ x, Nat.factorial_succ]
      push_cast; ring

private lemma iteratedDeriv_finset_sum_contDiff {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ⊤ (F i)) :
    ∀ k : ℕ, ∀ x : ℝ,
      iteratedDeriv k (fun u => ∑ i ∈ s, F i u) x = ∑ i ∈ s, iteratedDeriv k (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k x
    rcases k with _ | k
    · simp [iteratedDeriv_zero]
    · simp [iteratedDeriv_const_zero 0 (k + 1) (by omega) x]
  | insert a s ha ih =>
    intro k x
    have hFa : ContDiff ℝ ⊤ (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ContDiff ℝ ⊤ (fun u => ∑ i ∈ s, F i u) :=
      ContDiff.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun u => ∑ i ∈ insert a s, F i u) = F a + (fun u => ∑ i ∈ s, F i u) := by
      ext u; simp [Finset.sum_insert ha, Pi.add_apply]
    rw [hfun, iteratedDeriv_add (hFa.of_le le_top).contDiffAt (hFs.of_le le_top).contDiffAt,
      Finset.sum_insert ha, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) k x]

private lemma contDiff_iteratedDeriv_top {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) :
    ∀ j : ℕ, ContDiff ℝ ⊤ (iteratedDeriv j P)
  | 0 => by simpa [iteratedDeriv_zero] using hP
  | j + 1 => by
    rw [iteratedDeriv_succ]
    have h := contDiff_iteratedDeriv_top hP j
    have h' : ContDiff ℝ (⊤ + 1) (iteratedDeriv j P) := h.of_le le_top
    exact h'.deriv'

private lemma iteratedDeriv_sub_contDiff_on_open {f P : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hP : ContDiff ℝ ⊤ P) {k : ℕ}
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    ∀ j ≤ k,
      (∀ x ∈ U,
        iteratedDeriv j (fun u => f u - P u) x = iteratedDeriv j f x - iteratedDeriv j P x) ∧
      (j < k → ∀ x ∈ U, HasDerivAt (iteratedDeriv j (fun u => f u - P u))
        (iteratedDeriv (j + 1) (fun u => f u - P u) x) x) := by
  intro j
  induction j with
  | zero =>
    intro _
    have heq : ∀ x ∈ U, iteratedDeriv 0 (fun u => f u - P u) x =
        iteratedDeriv 0 f x - iteratedDeriv 0 P x := fun x _ => by simp [iteratedDeriv_zero]
    refine ⟨heq, fun h0k x hx => ?_⟩
    have hdf := hdiff 0 h0k x hx
    have hdP : HasDerivAt (iteratedDeriv 0 P) (iteratedDeriv 1 P x) x := by
      rw [iteratedDeriv_zero, iteratedDeriv_one]
      exact (hP.differentiable (by simp) x).hasDerivAt
    have hsub := hdf.fun_sub hdP
    have h1 : iteratedDeriv 1 (fun u => f u - P u) x =
        iteratedDeriv 1 f x - iteratedDeriv 1 P x := by
      rw [iteratedDeriv_one]
      exact hsub.deriv
    rw [h1]
    simpa [iteratedDeriv_zero] using hsub
  | succ j ih =>
    intro hjk
    obtain ⟨ih_eq, ih_diff⟩ := ih (by omega)
    have heq : ∀ x ∈ U, iteratedDeriv (j + 1) (fun u => f u - P u) x =
        iteratedDeriv (j + 1) f x - iteratedDeriv (j + 1) P x := by
      intro x hx
      have hev : iteratedDeriv j (fun u => f u - P u) =ᶠ[𝓝 x]
          fun u => iteratedDeriv j f u - iteratedDeriv j P u := by
        filter_upwards [hU.mem_nhds hx] with u hu using ih_eq u hu
      have hdf := hdiff j (by omega) x hx
      have hdP : HasDerivAt (iteratedDeriv j P) (iteratedDeriv (j + 1) P x) x := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_top hP j).differentiable (by simp) x).hasDerivAt
      rw [iteratedDeriv_succ]
      exact ((hdf.fun_sub hdP).congr_of_eventuallyEq hev).deriv
    refine ⟨heq, fun hjk1 x hx => ?_⟩
    have hev : iteratedDeriv (j + 1) (fun u => f u - P u) =ᶠ[𝓝 x]
        fun u => iteratedDeriv (j + 1) f u - iteratedDeriv (j + 1) P u := by
      filter_upwards [hU.mem_nhds hx] with u hu using heq u hu
    have hdf := hdiff (j + 1) hjk1 x hx
    have hdP : HasDerivAt (iteratedDeriv (j + 1) P) (iteratedDeriv (j + 2) P x) x := by
      rw [iteratedDeriv_succ (n := j + 1) (f := P)]
      exact ((contDiff_iteratedDeriv_top hP (j + 1)).differentiable (by simp) x).hasDerivAt
    have hsub := (hdf.fun_sub hdP).congr_of_eventuallyEq hev
    rw [iteratedDeriv_succ (n := j + 1) (f := fun u => f u - P u), hsub.deriv]
    exact hsub

/-- **Divided-Difference Mean Value Theorem**: for any `k + 1` strictly increasing nodes
`xs : Fin (k + 1) → ℝ` in `[a, b] ⊆ U` (open) and `f` having derivatives up to order `k` on `U`,
there exists `ξ ∈ [xs 0, xs (Fin.last k)]` such that `divDiff f xs = iteratedDeriv k f ξ / k!`. -/
theorem divDiff_eq_iteratedDeriv_div_factorial {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (xs : Fin (k + 1) → ℝ) (hxs : StrictMono xs)
    (hmem : ∀ i, xs i ∈ Set.Icc a b)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last k)),
      divDiff f xs = iteratedDeriv k f ξ / (k.factorial : ℝ) := by
  let denom : Fin (k + 1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (xs i - xs j)
  have hdenom_ne : ∀ i : Fin (k + 1), denom i ≠ 0 := by
    intro i
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h => hij (hxs.injective h.symm))
  let term : Fin (k + 1) → ℝ → ℝ := fun i u =>
    (f (xs i) / denom i) * ∏ j ∈ Finset.univ.erase i, (u - xs j)
  let P : ℝ → ℝ := fun u => ∑ i : Fin (k + 1), term i u
  have hterm_cd : ∀ i : Fin (k + 1), ContDiff ℝ ⊤ (term i) := fun i =>
    contDiff_const.mul (iteratedDeriv_linear_prod xs (Finset.univ.erase i)).1
  have hP_cd : ContDiff ℝ ⊤ P := ContDiff.sum (fun i _ => hterm_cd i)
  have hP_val : ∀ m : Fin (k + 1), P (xs m) = f (xs m) := by
    intro m
    dsimp only [P]
    rw [Finset.sum_eq_single m]
    · dsimp only [term, denom]
      exact div_mul_cancel₀ (f (xs m)) (hdenom_ne m)
    · intro i _ him
      have hm_in : m ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩
      have hprod0 : ∏ j ∈ Finset.univ.erase i, (xs m - xs j) = 0 :=
        Finset.prod_eq_zero hm_in (sub_self (xs m))
      simp [term, hprod0]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hP_deriv : ∀ x : ℝ, iteratedDeriv k P x = (k.factorial : ℝ) * divDiff f xs := by
    intro x
    dsimp only [P]
    rw [iteratedDeriv_finset_sum_contDiff Finset.univ term (fun i _ => hterm_cd i) k x]
    have hterm_d : ∀ i : Fin (k + 1),
        iteratedDeriv k (term i) x = (k.factorial : ℝ) * (f (xs i) / denom i) := by
      intro i
      dsimp only [term]
      rw [iteratedDeriv_const_mul_field]
      have hcard : (Finset.univ.erase i).card = k := by simp
      have hd := (iteratedDeriv_linear_prod xs (Finset.univ.erase i)).2.2 x
      rw [hcard] at hd
      rw [hd]
      ring
    simp_rw [hterm_d, ← Finset.mul_sum]
    rfl
  let g : ℝ → ℝ := fun u => f u - P u
  have hg_zeros : ∀ i : Fin (k + 1), g (xs i) = 0 := fun i => by
    dsimp only [g]; rw [hP_val i, sub_self]
  have hg_diff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x :=
    fun j hj => (iteratedDeriv_sub_contDiff_on_open hU hP_cd hdiff j (by omega)).2 hj
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros k hU hsub xs
    hxs hmem hg_zeros hg_diff
  have hξ_U : ξ ∈ U := hsub ⟨(hmem 0).1.trans hξ_mem.1, hξ_mem.2.trans (hmem (Fin.last k)).2⟩
  have hg_eq := (iteratedDeriv_sub_contDiff_on_open hU hP_cd hdiff k le_rfl).1 ξ hξ_U
  rw [hξ_zero, hP_deriv ξ] at hg_eq
  refine ⟨ξ, hξ_mem, ?_⟩
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac_ne]
  linarith

/-! ## Section 2: Vandermonde and Factorial Integer-Point Counting Lemmas -/

private lemma card_lt_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : (Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)).card =
        ∑ j : Fin (m + 1), (Finset.univ.filter (fun i : Fin (m + 1) => i < j)).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [h]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨(i, j), by simp [hi], rfl⟩
    have hfiber : ∀ j : Fin (m + 1),
        (Finset.univ.filter (fun i : Fin (m + 1) => i < j)).card = (j : ℕ) := by
      intro j
      rw [← Finset.card_range (j : ℕ)]
      refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro r hr
        have hr' : r < (j : ℕ) := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_trans hr' j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
    have hsum2 : (∑ j : Fin (m + 1), (j : ℕ)) = ∑ r ∈ Finset.range (m + 1), r := by
      rw [Fin.sum_univ_eq_sum_range (fun r => r)]
    rw [hsum]
    simp_rw [hfiber]
    rw [hsum2, Finset.sum_range_id]

private lemma finset_prod_Icc_one_eq_factorial (N : ℕ) :
    ∏ x ∈ Finset.Icc 1 N, x = N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma ncard_int_points_le_of_mul_divDiff_int {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B)
    (hdenom : ∀ (ms : Fin (k + 1) → ℤ), StrictMono ms →
      (∀ i, a ≤ (ms i : ℝ) ∧ (ms i : ℝ) ≤ b) →
      ∃ M : ℤ, 0 < M ∧
        (∀ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (ms i - ms j)) ∣ M) ∧
        (M : ℝ) * B / (k.factorial : ℝ) < 1)
    {S : Set ℤ} (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) :
    S.ncard ≤ k := by
  by_contra hgt
  push Not at hgt
  let s : Finset ℤ := hSfin.toFinset
  have hscard : k + 1 ≤ s.card := by
    rw [← Set.ncard_coe_finset s]
    simpa [s] using hgt
  let emb : Fin s.card ↪o ℤ := s.orderEmbOfFin rfl
  let ms : Fin (k + 1) → ℤ := fun i => emb (Fin.castLE hscard i)
  have hms_mono : StrictMono ms := fun i j hij =>
    emb.strictMono (by exact hij)
  have hms_mem : ∀ i : Fin (k + 1), ms i ∈ S := fun i =>
    hSfin.mem_toFinset.mp (s.orderEmbOfFin_mem rfl (Fin.castLE hscard i))
  have hms_Icc : ∀ i, a ≤ (ms i : ℝ) ∧ (ms i : ℝ) ≤ b := fun i =>
    ⟨(hS (ms i) (hms_mem i)).1, (hS (ms i) (hms_mem i)).2.1⟩
  choose ns hns using fun i => (hS (ms i) (hms_mem i)).2.2
  obtain ⟨M, hMpos, hMdvd, hMlt⟩ := hdenom ms hms_mono hms_Icc
  let xs : Fin (k + 1) → ℝ := fun i => (ms i : ℝ)
  have hxs_mono : StrictMono xs := fun i j hij => Int.cast_lt.mpr (hms_mono hij)
  obtain ⟨ξ, hξ_mem, hdiv_eq⟩ := divDiff_eq_iteratedDeriv_div_factorial hU hsub xs hxs_mono
    hms_Icc hdiff
  have hξ_Icc : ξ ∈ Set.Icc a b :=
    ⟨(hms_Icc 0).1.trans hξ_mem.1, hξ_mem.2.trans (hms_Icc (Fin.last k)).2⟩
  -- Show `(M : ℝ) * divDiff f xs` is a nonzero integer
  choose qs hqs using hMdvd
  have hterm_int : ∀ i : Fin (k + 1),
      (M : ℝ) * (f (xs i) / ∏ j ∈ Finset.univ.erase i, (xs i - xs j)) =
        (ns i : ℝ) * (qs i : ℝ) := by
    intro i
    have hprod_ne : (∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (fun h => hij (hms_mono.injective h.symm))
    have hprod_cast : (∏ j ∈ Finset.univ.erase i, (xs i - xs j)) =
        ((∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) : ℝ) := by
      rw [Int.cast_prod]; simp [xs]
    have hMcast : (M : ℝ) = ((∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) : ℝ) * (qs i : ℝ) := by
      exact_mod_cast hqs i
    have hprod_neR : ((∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr hprod_ne
    rw [hprod_cast, hMcast, hns i]
    field_simp [hprod_neR]
  let Z : ℤ := ∑ i : Fin (k + 1), ns i * qs i
  have hZ_eq : (Z : ℝ) = (M : ℝ) * divDiff f xs := by
    dsimp only [Z, divDiff]
    rw [Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => (hterm_int i).symm)
  have hdiv_ne0 : divDiff f xs ≠ 0 := by
    rw [hdiv_eq]
    exact div_ne_zero (hne0 ξ hξ_Icc) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hZ_ne0 : Z ≠ 0 := by
    intro h0
    have hR : (M : ℝ) * divDiff f xs = 0 := by rw [← hZ_eq, h0]; simp
    have hMne : (M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hMpos.ne'
    exact hdiv_ne0 ((mul_eq_zero.mp hR).resolve_left hMne)
  have hZ_abs_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne0
    exact_mod_cast h1
  have hZ_abs_lt1 : |(Z : ℝ)| < 1 := by
    have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    rw [hZ_eq, hdiv_eq, abs_mul, abs_of_pos (Int.cast_pos.mpr hMpos), abs_div,
      hfac_abs, ← mul_div_assoc]
    have hle : (M : ℝ) * |iteratedDeriv k f ξ| / (k.factorial : ℝ) ≤
        (M : ℝ) * B / (k.factorial : ℝ) := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos.le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB ξ hξ_Icc) hMnn) (Nat.cast_nonneg _)
    exact lt_of_le_of_lt hle hMlt
  linarith

/-- **Stage 1 Integer-Point Bound (Vandermonde denominator)**:
if `0 < |f^{(k)}| ≤ B` on `[a, b]` and `(b - a)^(k(k+1)/2) * B / k! < 1`, then `f` takes integer
values at most `k` times among integers in `[a, b]`. -/
theorem ncard_int_points_le_of_vandermonde {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B)
    (hB_nn : 0 ≤ B)
    (hsmall : (b - a) ^ (k * (k + 1) / 2) * B / (k.factorial : ℝ) < 1)
    {S : Set ℤ} (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) :
    S.ncard ≤ k := by
  refine ncard_int_points_le_of_mul_divDiff_int hU hsub hdiff hne0 hB ?_ hSfin hS
  intro ms hms hms_Icc
  let pairs : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.filter (fun p => p.1 < p.2)
  let V : ℤ := ∏ p ∈ pairs, (ms p.2 - ms p.1)
  have hV_pos : 0 < V := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact sub_pos.mpr (hms hlt)
  have hV_dvd : ∀ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (ms i - ms j)) ∣ V := by
    intro i
    let L : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => j < i)
    let R : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => i < j)
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro j hjL hjR
      have h1 : j < i := (Finset.mem_filter.mp hjL).2
      have h2 : i < j := (Finset.mem_filter.mp hjR).2
      exact lt_asymm h1 h2
    have hunion : Finset.univ.erase i = L ∪ R := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, L, R]
      exact ne_iff_lt_or_gt
    let Si : Finset (Fin (k + 1) × Fin (k + 1)) :=
      L.image (fun j => (j, i)) ∪ R.image (fun j => (i, j))
    have hSi_sub : Si ⊆ pairs := by
      intro p hp
      simp only [Si, Finset.mem_union, Finset.mem_image, L, R, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with ⟨j, hji, rfl⟩ | ⟨j, hij, rfl⟩ <;> assumption
    have hSi_disj : Disjoint (L.image (fun j => (j, i))) (R.image (fun j => (i, j))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨j₁, hj₁, rfl⟩
      rcases hp2 with ⟨j₂, hj₂, heq⟩
      have h1 : i = j₁ := congr_arg Prod.fst heq
      subst h1
      exact lt_irrefl _ hj₁
    have hprod_Si : ∏ p ∈ Si, (ms p.2 - ms p.1) =
        (-1 : ℤ) ^ R.card * ∏ j ∈ Finset.univ.erase i, (ms i - ms j) := by
      rw [hunion, Finset.prod_union hdisj, Finset.prod_union hSi_disj]
      have hL_eq : ∏ p ∈ L.image (fun j => (j, i)), (ms p.2 - ms p.1) =
          ∏ j ∈ L, (ms i - ms j) := by
        rw [Finset.prod_image (fun a _ b _ h => congr_arg Prod.fst h)]
      have hR_eq : ∏ p ∈ R.image (fun j => (i, j)), (ms p.2 - ms p.1) =
          (-1 : ℤ) ^ R.card * ∏ j ∈ R, (ms i - ms j) := by
        rw [Finset.prod_image (fun a _ b _ h => congr_arg Prod.snd h)]
        have hneg : ∀ j ∈ R, ms j - ms i = (-1 : ℤ) * (ms i - ms j) := fun j _ => by ring
        rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
      rw [hL_eq, hR_eq]
      ring
    have hdvd1 : (∏ p ∈ Si, (ms p.2 - ms p.1)) ∣ V :=
      Finset.prod_dvd_prod_of_subset Si pairs (fun p => ms p.2 - ms p.1) hSi_sub
    rw [hprod_Si] at hdvd1
    exact (dvd_mul_left _ _).trans hdvd1
  have hV_le : (V : ℝ) ≤ (b - a) ^ (k * (k + 1) / 2) := by
    have hcard : pairs.card = k * (k + 1) / 2 := by
      simpa [pairs, Nat.mul_comm] using card_lt_pairs (k + 1)
    have hcast : (V : ℝ) = ∏ p ∈ pairs, ((ms p.2 : ℝ) - (ms p.1 : ℝ)) := by
      dsimp only [V]; push_cast; rfl
    rw [hcast, ← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have : (ms p.1 : ℝ) < (ms p.2 : ℝ) := Int.cast_lt.mpr (hms hlt)
      linarith
    · linarith [(hms_Icc p.2).2, (hms_Icc p.1).1]
  refine ⟨V, hV_pos, hV_dvd, ?_⟩
  have hle : (V : ℝ) * B / (k.factorial : ℝ) ≤
      (b - a) ^ (k * (k + 1) / 2) * B / (k.factorial : ℝ) := by gcongr
  exact lt_of_le_of_lt hle hsmall

/-- **Stage 2 Integer-Point Bound (Factorial `D!` denominator)**:
if `b - a ≤ D`, `0 < |f^{(k)}| ≤ B` on `[a, b]`, and `D! * B / k! < 1`, then `f` takes integer
values at most `k` times among integers in `[a, b]`. -/
theorem ncard_int_points_le_of_factorial {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k D : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B)
    (hlen : b - a ≤ (D : ℝ))
    (hsmall : (D.factorial : ℝ) * B / (k.factorial : ℝ) < 1)
    {S : Set ℤ} (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) :
    S.ncard ≤ k := by
  refine ncard_int_points_le_of_mul_divDiff_int hU hsub hdiff hne0 hB ?_ hSfin hS
  intro ms hms hms_Icc
  refine ⟨(D.factorial : ℤ), Int.natCast_pos.mpr (Nat.factorial_pos D), ?_, by simpa using hsmall⟩
  intro i
  let L : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => j < i)
  let R : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => i < j)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    exact lt_asymm (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjR).2
  have hunion : Finset.univ.erase i = L ∪ R := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, L, R]
    exact ne_iff_lt_or_gt
  let u : ℕ := (ms i - ms 0).toNat
  let v : ℕ := (ms (Fin.last k) - ms i).toNat
  have hu_eq : (u : ℤ) = ms i - ms 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hms.monotone (Fin.zero_le i)))
  have hv_eq : (v : ℤ) = ms (Fin.last k) - ms i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hms.monotone (Fin.le_last i)))
  have huv_le : u + v ≤ D := by
    have hdiffR : ((u + v : ℕ) : ℝ) ≤ (D : ℝ) := by
      have h1 : ((u + v : ℕ) : ℤ) = ms (Fin.last k) - ms 0 := by
        push_cast; linarith [hu_eq, hv_eq]
      have h2 : ((u + v : ℕ) : ℝ) = (ms (Fin.last k) : ℝ) - (ms 0 : ℝ) := by exact_mod_cast h1
      linarith [(hms_Icc (Fin.last k)).2, (hms_Icc 0).1]
    exact_mod_cast hdiffR
  -- Left factors divide `u!`
  have hdvdL : (∏ j ∈ L, (ms i - ms j).toNat) ∣ u.factorial := by
    let gL : Fin (k + 1) → ℕ := fun j => (ms i - ms j).toNat
    have hinjL : Set.InjOn gL (L : Set (Fin (k + 1))) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : ms j₁ < ms i := hms (Finset.mem_filter.mp hj₁).2
      have h2 : ms j₂ < ms i := hms (Finset.mem_filter.mp hj₂).2
      have hz1 : (gL j₁ : ℤ) = ms i - ms j₁ := Int.toNat_of_nonneg (by omega)
      have hz2 : (gL j₂ : ℤ) = ms i - ms j₂ := Int.toNat_of_nonneg (by omega)
      have hms_eq : ms j₁ = ms j₂ := by omega
      exact hms.injective hms_eq
    have hsubL : L.image gL ⊆ Finset.Icc 1 u := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hji : j < i := (Finset.mem_filter.mp hj).2
      have h1 : ms j < ms i := hms hji
      have h0 : ms 0 ≤ ms j := hms.monotone (Fin.zero_le j)
      have hz : (gL j : ℤ) = ms i - ms j := Int.toNat_of_nonneg (by omega)
      rw [Finset.mem_Icc]
      omega
    have heqL : ∏ j ∈ L, gL j = ∏ x ∈ L.image gL, x := (Finset.prod_image (f := id) hinjL).symm
    rw [heqL, ← finset_prod_Icc_one_eq_factorial u]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsubL
  -- Right factors divide `v!`
  have hdvdR : (∏ j ∈ R, (ms j - ms i).toNat) ∣ v.factorial := by
    let gR : Fin (k + 1) → ℕ := fun j => (ms j - ms i).toNat
    have hinjR : Set.InjOn gR (R : Set (Fin (k + 1))) := by
      intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : ms i < ms j₁ := hms (Finset.mem_filter.mp hj₁).2
      have h2 : ms i < ms j₂ := hms (Finset.mem_filter.mp hj₂).2
      have hz1 : (gR j₁ : ℤ) = ms j₁ - ms i := Int.toNat_of_nonneg (by omega)
      have hz2 : (gR j₂ : ℤ) = ms j₂ - ms i := Int.toNat_of_nonneg (by omega)
      have hms_eq : ms j₁ = ms j₂ := by omega
      exact hms.injective hms_eq
    have hsubR : R.image gR ⊆ Finset.Icc 1 v := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have h1 : ms i < ms j := hms hij
      have hlast : ms j ≤ ms (Fin.last k) := hms.monotone (Fin.le_last j)
      have hz : (gR j : ℤ) = ms j - ms i := Int.toNat_of_nonneg (by omega)
      rw [Finset.mem_Icc]
      omega
    have heqR : ∏ j ∈ R, gR j = ∏ x ∈ R.image gR, x := (Finset.prod_image (f := id) hinjR).symm
    rw [heqR, ← finset_prod_Icc_one_eq_factorial v]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsubR
  have hdvd_nat : (∏ j ∈ L, (ms i - ms j).toNat) * (∏ j ∈ R, (ms j - ms i).toNat) ∣ D.factorial :=
    (mul_dvd_mul hdvdL hdvdR).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add u v).trans
        (Nat.factorial_dvd_factorial huv_le))
  have hcastL : ((∏ j ∈ L, (ms i - ms j).toNat : ℕ) : ℤ) = ∏ j ∈ L, (ms i - ms j) := by
    push_cast
    refine Finset.prod_congr rfl (fun j hj => ?_)
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (hms (Finset.mem_filter.mp hj).2).le)
  have hcastR : ((∏ j ∈ R, (ms j - ms i).toNat : ℕ) : ℤ) =
      (-1 : ℤ) ^ R.card * ∏ j ∈ R, (ms i - ms j) := by
    push_cast
    have h1 : ∀ j ∈ R, ((ms j - ms i).toNat : ℤ) = (-1 : ℤ) * (ms i - ms j) := by
      intro j hj
      have hlt := hms (Finset.mem_filter.mp hj).2
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
  have hdvdZ : (((∏ j ∈ L, (ms i - ms j).toNat) * (∏ j ∈ R, (ms j - ms i).toNat) : ℕ) : ℤ) ∣
      (D.factorial : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
  rw [Nat.cast_mul, hcastL, hcastR] at hdvdZ
  have hprod_eq : (∏ j ∈ L, (ms i - ms j)) * ((-1 : ℤ) ^ R.card * ∏ j ∈ R, (ms i - ms j)) =
      (-1 : ℤ) ^ R.card * ∏ j ∈ Finset.univ.erase i, (ms i - ms j) := by
    rw [hunion, Finset.prod_union hdisj]; ring
  rw [hprod_eq] at hdvdZ
  exact (dvd_mul_left _ _).trans hdvdZ

/-- Covering lemma: partitioning `[M, 2M]` into subintervals of width `step > 0` where each
subinterval holds at most `k` points of `S` gives `(S.ncard : ℝ) ≤ (M / step + 1) * k`. -/
private lemma ncard_le_of_subinterval_cover {M step : ℝ} {k : ℕ} {S : Set ℤ}
    (hM : 0 < M) (hstep : 0 < step) (hSfin : S.Finite)
    (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hsub : ∀ a b : ℝ, M ≤ a → b ≤ 2 * M → b - a ≤ step →
      (S ∩ {m : ℤ | a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b}).ncard ≤ k) :
    (S.ncard : ℝ) ≤ (M / step + 1) * (k : ℝ) := by
  let q : ℕ := Nat.floor (M / step) + 1
  have hq_le : (q : ℝ) ≤ M / step + 1 := by
    dsimp only [q]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ M / step)]
  have hM_lt : M < (q : ℝ) * step := by
    have hlt : M / step < (q : ℝ) := by
      dsimp only [q]; push_cast; exact Nat.lt_floor_add_one (M / step)
    exact (div_lt_iff₀ hstep).mp hlt
  let piece : ℕ → Set ℤ := fun j =>
    S ∩ {m : ℤ | M + (j : ℝ) * step ≤ (m : ℝ) ∧
      (m : ℝ) ≤ min (2 * M) (M + ((j + 1 : ℕ) : ℝ) * step)}
  have hcover : S ⊆ ⋃ j ∈ Finset.range q, piece j := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := hS m hm
    let j : ℕ := Nat.floor (((m : ℝ) - M) / step)
    have hj_lt : j < q := by
      have hdiv_lt : ((m : ℝ) - M) / step < (q : ℝ) := by
        rw [div_lt_iff₀ hstep]; linarith
      have hj_le : (j : ℝ) ≤ ((m : ℝ) - M) / step := Nat.floor_le (by positivity)
      exact_mod_cast (lt_of_le_of_lt hj_le hdiv_lt)
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hm, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ ((m : ℝ) - M) / step := Nat.floor_le (by positivity)
      have h2 := (le_div_iff₀ hstep).mp h1
      linarith
    · refine le_min hm2 ?_
      have h1 : ((m : ℝ) - M) / step < ((j + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hstep).mp h1
      linarith
  have hpiece_card : ∀ j ∈ Finset.range q, (piece j).ncard ≤ k := by
    intro j _
    refine hsub (M + (j : ℝ) * step) (min (2 * M) (M + ((j + 1 : ℕ) : ℝ) * step)) ?_ ?_ ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · exact min_le_left _ _
    · have h1 : min (2 * M) (M + ((j + 1 : ℕ) : ℝ) * step) ≤ M + ((j + 1 : ℕ) : ℝ) * step :=
        min_le_right _ _
      push_cast at h1 ⊢
      linarith
  have hcard_le : S.ncard ≤ q * k := by
    have hfinU : (⋃ j ∈ Finset.range q, piece j).Finite :=
      (Finset.finite_toSet _).biUnion (fun j _ => hSfin.subset Set.inter_subset_left)
    have h1 : S.ncard ≤ (⋃ j ∈ Finset.range q, piece j).ncard := Set.ncard_le_ncard hcover hfinU
    have h2 : (⋃ j ∈ Finset.range q, piece j).ncard ≤ ∑ j ∈ Finset.range q, (piece j).ncard := by
      clear hcover h1 hfinU hpiece_card
      induction q with
      | zero => simp
      | succ n ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert,
          Finset.sum_insert Finset.notMem_range_self]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    have h3 : ∑ j ∈ Finset.range q, (piece j).ncard ≤ ∑ _ ∈ Finset.range q, k :=
      Finset.sum_le_sum hpiece_card
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
    omega
  have hcardR : (S.ncard : ℝ) ≤ (q : ℝ) * (k : ℝ) := by exact_mod_cast hcard_le
  exact hcardR.trans (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg k))

/-! ## Section 3: Asymptotic Helpers, Dyadic Counting, and Flagship Global Bounds -/

private lemma pow_le_exp_of_large {x : ℝ} (hx : 10 ^ 8 ≤ x) : x ^ 10 ≤ Real.exp x := by
  have h1 : x ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (by linarith) 11
  have hfac : ((11 : ℕ).factorial : ℝ) ≤ x := by
    have h11 : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
    linarith
  have hxpos : 0 < x := by linarith
  have hfac_pos : (0 : ℝ) < ((11 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 11)
  have h2 : x ^ 10 ≤ x ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, pow_succ]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hxpos.le 10)
  exact h2.trans h1

private lemma large_t_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ)
    let L₂ := Real.log L
    let L₃ := Real.log L₂
    0 < L ∧ 0 < L₂ ∧ 0 < L₃ ∧ L₃ ^ 10 ≤ L₂ ∧ (10 ^ 8 : ℝ) ≤ L₂ ∧ L₂ ^ 10 ≤ L ∧ L₃ ^ 2 ≤ L₂ := by
  intro L L₂ L₃
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < L₂ := by
    have ht4 : Real.exp 2 < (t : ℝ) := by
      have h2 : Real.exp 2 < 9 := by
        have h := Real.exp_one_lt_three
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
      linarith
    have hL_gt2 : 2 < L := by
      dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; exact ht4
    exact Real.log_pos (by linarith)
  have hL3_pos : 0 < L₃ := by linarith
  have hL2_ge : L₃ ^ 10 ≤ L₂ := by
    have h := pow_le_exp_of_large hL3; rwa [Real.exp_log hL2_pos] at h
  have hL2_large : (10 ^ 8 : ℝ) ≤ L₂ := by
    calc (10 ^ 8 : ℝ) ≤ L₃ := hL3
      _ = L₃ ^ 1 := (pow_one _).symm
      _ ≤ L₃ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ L₂ := hL2_ge
  have hL_ge : L₂ ^ 10 ≤ L := by
    have h := pow_le_exp_of_large hL2_large; rwa [Real.exp_log hL_pos] at h
  have hL3_sq : L₃ ^ 2 ≤ L₂ :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hL2_ge
  exact ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩

/-- Upper bound `m ≤ 32 * L / L₂^(4/3)` for every `(n, m) ∈ outerLeftSet (1/12) t` at large `t`. -/
private lemma outerLeftSet_snd_le_M0 {t n m : ℕ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hp : (n, m) ∈ outerLeftSet (1 / 12) t) :
    (m : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) := by
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩ :=
    large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  change (m : ℝ) ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3)
  obtain ⟨hch, hm2, hm_lt, h2m⟩ := hp
  have ht2 : 2 ≤ t := by omega
  have hmn : m ≤ n := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra hgt
  push Not at hgt
  have hM0_pos : 0 < 32 * L / L₂ ^ ((4 : ℝ) / 3) := by positivity
  -- Lower bound `log m ≥ (1 / 2) * L₂`
  have hlogm_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log hM0_pos hgt.le
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hL_pos.ne',
      Real.log_rpow hL2_pos] at h1
    have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have hL3_small : (4 / 3 : ℝ) * L₃ ≤ (1 / 2 : ℝ) * L₂ := by nlinarith
    linarith
  -- Upper bound `log (n / m) ≤ L / m ≤ L₂^(4/3) / 32`
  have hlog_div : Real.log ((n : ℝ) / (m : ℝ)) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
    have hpow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
      simpa [hch] using div_pow_le_choose hmn
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hle1 : Real.log ((n : ℝ) / (m : ℝ)) ≤ L / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
    have hle2 : L / (m : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
      rw [div_le_div_iff₀ hmpos (by norm_num)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < L₂ ^ ((4 : ℝ) / 3))).mp hgt
      linarith
    exact hle1.trans hle2
  -- Upper bound `log m ≤ L₂ + 1`
  have hlogm_le : Real.log (m : ℝ) ≤ L₂ + 1 := by
    have hm_hi : (m : ℝ) ≤ L / Real.log 2 := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hm_le2L : (m : ℝ) ≤ 2 * L := by
      refine hm_hi.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hlog := Real.log_le_log hmpos hm_le2L
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at hlog
    linarith [log_two_le_one]
  -- Combine to get `log n ≤ L₂^(4/3) / 16`
  have hlogn_le : Real.log (n : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) / 16 := by
    have hsplit : Real.log (n : ℝ) = Real.log (m : ℝ) + Real.log ((n : ℝ) / (m : ℝ)) := by
      rw [Real.log_div hnpos.ne' hmpos.ne']; ring
    have hL2_sub : L₂ + 1 ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
      have hcube : (32 * (L₂ + 1)) ^ 3 ≤ (L₂ ^ ((4 : ℝ) / 3)) ^ 3 := by
        have h3 : (L₂ ^ ((4 : ℝ) / 3)) ^ 3 = L₂ ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]
          have h4 : ((4 : ℝ) / 3) * (3 : ℕ) = ((4 : ℕ) : ℝ) := by push_cast; norm_num
          rw [h4, Real.rpow_natCast]
        rw [h3]
        have hstep1 : (L₂ + 1) ^ 3 ≤ 2 * L₂ ^ 3 := by nlinarith [sq_nonneg L₂]
        have hstep2 : (32 * (L₂ + 1)) ^ 3 = 32768 * (L₂ + 1) ^ 3 := by ring
        have hstep3 : 32768 * (2 * L₂ ^ 3) ≤ L₂ ^ 4 := by
          have : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
          rw [this]; nlinarith [pow_pos hL2_pos 3]
        linarith
      have hpow_le : 32 * (L₂ + 1) ≤ L₂ ^ ((4 : ℝ) / 3) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      linarith
    linarith
  -- Contradict `log m < (log n)^(3/4)`
  have hlogm_lt : Real.log (m : ℝ) < Real.log (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := Real.log_lt_log hmpos hm_lt
    rw [Real.log_exp] at h
    have hexp : (2 : ℝ) / 3 + 1 / 12 = 3 / 4 := by norm_num
    rwa [hexp] at h
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_le : Real.log (n : ℝ) ^ ((3 : ℝ) / 4) ≤ L₂ / 8 := by
    calc Real.log (n : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (L₂ ^ ((4 : ℝ) / 3) / 16) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hlogn_nn hlogn_le (by norm_num)
      _ = (L₂ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) / (16 : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.div_rpow (by positivity) (by norm_num) _
      _ = L₂ / 8 := by
          rw [← Real.rpow_mul hL2_pos.le]
          have h1 : ((4 : ℝ) / 3) * (3 / 4) = 1 := by norm_num
          have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
            have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h1, Real.rpow_one, h16]
  linarith

/-- Helper bound `((3/2) * L / M^2)^k / k! ≤ (5 * L / (k * M^2))^k` for `k ≥ 1`. -/
private lemma main_term_div_factorial_le {L M : ℝ} {k : ℕ}
    (hL : 0 < L) (hM : 0 < M) (hk : 1 ≤ k) :
    ((3 / 2 : ℝ) * L / M ^ 2) ^ k / (k.factorial : ℝ) ≤
      (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_k : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have hexp_eq : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hkpos k), div_mul_eq_mul_div, one_mul, ← hexp_eq]
    exact hexp_k
  calc ((3 / 2 : ℝ) * L / M ^ 2) ^ k / (k.factorial : ℝ)
      = ((3 / 2 : ℝ) * L / M ^ 2) ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ ((3 / 2 : ℝ) * L / M ^ 2) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hinv_fac (by positivity)
    _ = ((3 / 2 : ℝ) * Real.exp 1 * L / ((k : ℝ) * M ^ 2)) ^ k := by
        rw [← mul_pow]; congr 1; ring
    _ ≤ (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by
        gcongr
        nlinarith [Real.exp_one_lt_three]

/-- Uniform `curve_iteratedDeriv_bounds` wrapper on `(M / 2, 3 * M)` around `[M, 2 * M]`. -/
private lemma curve_deriv_on_dyadic {t : ℕ} {M : ℝ} {k : ℕ}
    (ht16 : 16 ≤ t) (hM_lo : 200 ≤ M) (hM_hi : 300 * M ≤ Real.log (t : ℝ))
    (hk_small : 1200 * (k : ℝ) * M ≤ Real.log (t : ℝ))
    (hk_err : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (Real.log (t : ℝ) / (3 * M))) :
    let U : Set ℝ := Set.Ioo (M / 2) (3 * M)
    IsOpen U ∧ Set.Icc M (2 * M) ⊆ U ∧
    (∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j (Analytic.curve (t : ℝ)))
      (iteratedDeriv (j + 1) (Analytic.curve (t : ℝ)) x) x) ∧
    (∀ x ∈ Set.Icc M (2 * M), iteratedDeriv k (Analytic.curve (t : ℝ)) x ≠ 0) ∧
    (∀ x ∈ Set.Icc M (2 * M), |iteratedDeriv k (Analytic.curve (t : ℝ)) x| ≤
      4 * M * ((3 / 2 : ℝ) * Real.log (t : ℝ) / M ^ 2) ^ k * Real.exp (Real.log (t : ℝ) / M)) := by
  intro U
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hMpos : 0 < M := by linarith
  have hLpos : 0 < Real.log (t : ℝ) := Real.log_pos ht1
  have hU_open : IsOpen U := isOpen_Ioo
  have hsub : Set.Icc M (2 * M) ⊆ U := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpt : ∀ x ∈ U,
      (∀ j ≤ k, HasDerivAt (iteratedDeriv j (Analytic.curve (t : ℝ)))
        (iteratedDeriv (j + 1) (Analytic.curve (t : ℝ)) x) x) ∧
      0 < (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve (t : ℝ)) x ∧
      |iteratedDeriv k (Analytic.curve (t : ℝ)) x| ≤
        2 * x * ((3 / 2 : ℝ) * Real.log (t : ℝ) / x ^ 2) ^ k * Real.exp (Real.log (t : ℝ) / x) := by
    intro x hx
    have hx_lo : 100 ≤ x := by linarith [hx.1]
    have hx_hi : x ≤ 3 * M := hx.2.le
    have hLx : 100 ≤ Real.log (t : ℝ) / x := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hk_s : 400 * (k : ℝ) * x ≤ Real.log (t : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_e : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
        (1 / 2 : ℝ) * Real.exp (Real.log (t : ℝ) / x) := by
      have hdiv : Real.log (t : ℝ) / (3 * M) ≤ Real.log (t : ℝ) / x :=
        div_le_div_of_nonneg_left hLpos.le (by linarith) hx_hi
      exact hk_err.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (by norm_num))
    exact curve_iteratedDeriv_bounds ht1 hx_lo hLx hk_s hk_e
  refine ⟨hU_open, hsub, fun j hj x hx => (hpt x hx).1 j hj.le, ?_, ?_⟩
  · intro x hx h0
    have hpos := (hpt x (hsub hx)).2.1
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro x hx
    have h1 := (hpt x (hsub hx)).2.2
    have h2x : 2 * x ≤ 4 * M := by linarith [hx.2]
    have hpow : ((3 / 2 : ℝ) * Real.log (t : ℝ) / x ^ 2) ^ k ≤
        ((3 / 2 : ℝ) * Real.log (t : ℝ) / M ^ 2) ^ k := by
      gcongr
      exact hx.1
    have hexp : Real.exp (Real.log (t : ℝ) / x) ≤ Real.exp (Real.log (t : ℝ) / M) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hLpos.le hMpos hx.1)
    have hprod : 2 * x * ((3 / 2 : ℝ) * Real.log (t : ℝ) / x ^ 2) ^ k *
          Real.exp (Real.log (t : ℝ) / x) ≤
        4 * M * ((3 / 2 : ℝ) * Real.log (t : ℝ) / M ^ 2) ^ k *
          Real.exp (Real.log (t : ℝ) / M) := by
      gcongr
    exact h1.trans hprod

/-- Dyadic-block integer points corresponding to solutions `(n, m) ∈ leftHalfSet t` with
`M ≤ m ≤ 2 * M`. -/
private lemma leftHalfSet_band_ncard_eq_intSet {t : ℕ} {A B : ℝ} (ht : 2 ≤ t) (hA : 1 ≤ A) :
    let band : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}
    let S : Set ℤ := {m : ℤ | A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B ∧
      ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}
    S.Finite ∧ band.ncard ≤ S.ncard ∧
    (∀ m ∈ S, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B ∧ ∃ n : ℤ, Analytic.curve (t : ℝ) (m : ℝ) = (n : ℝ)) := by
  intro band S
  have hfin_band : band.Finite := (leftHalfSet_finite ht).subset (fun _ hp => hp.1)
  have hS_sub : S ⊆ (fun p : ℕ × ℕ => (p.2 : ℤ)) '' band := by
    intro m hm
    obtain ⟨hmA, hmB, n, hnm⟩ := hm
    have hm_nn : 0 ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have hcastR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hcast
    exact ⟨(n, m.toNat), ⟨hnm, by rwa [hcastR], by rwa [hcastR]⟩, hcast⟩
  have hS_fin : S.Finite := (hfin_band.image _).subset hS_sub
  have hmaps : ∀ p ∈ band, (p.2 : ℤ) ∈ S := by
    intro ⟨n, m⟩ ⟨hnm, hmA, hmB⟩
    refine ⟨by exact_mod_cast hmA, by exact_mod_cast hmB, n, ?_⟩
    simpa using hnm
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℤ)) band := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hsnd : p₁.2 = p₂.2 := Int.ofNat.inj heq
    exact injOn_snd_leftHalfSet ht hp₁.1 hp₂.1 hsnd
  have hcard : band.ncard ≤ S.ncard := Set.ncard_le_ncard_of_injOn _ hmaps hinj hS_fin
  refine ⟨hS_fin, hcard, ?_⟩
  intro m ⟨hmA, hmB, n, hnm⟩
  refine ⟨hmA, hmB, (n : ℤ), ?_⟩
  have hm_ge1 : 1 ≤ m.toNat := (solution_bounds ht hnm.1).1
  have hmn : m.toNat ≤ n := (solution_bounds ht hnm.1).2.1.le
  have hm_nn : 0 ≤ m := by
    have : (0 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hcastR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
  rw [← hcastR]
  simpa using Analytic.curve_nat_eq ht hm_ge1 hmn hnm.1

private lemma log_600_le_ten : Real.log 600 ≤ 10 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h600 : (600 : ℝ) ≤ Real.exp 10 := by
    calc (600 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.log_le_log (by norm_num) h600
  rwa [Real.log_exp] at this

private lemma log_5_le_four : Real.log 5 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by
    calc (5 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.log_le_log (by norm_num) h5
  rwa [Real.log_exp] at this

private lemma stage1_van_small {L L₂ L₃ M : ℝ} {k : ℕ}
    (hL_pos : 0 < L) (hL2_pos : 0 < L₂) (hL3_pos : 0 < L₃)
    (hL2_def : L₂ = Real.log L) (hL3_def : L₃ = Real.log L₂)
    (hL3_sq : L₃ ^ 2 ≤ L₂) (hL3_big : (10 ^ 8 : ℝ) ≤ L₃)
    (hM_pos : 0 < M) (hM_ge : L / L₂ ^ 2 ≤ M) (h4M : 4 * M ≤ L)
    (hk_ge20 : (20 : ℝ) ≤ (k : ℝ)) (hk_ge : 4 * L / (M * L₂) ≤ (k : ℝ))
    (hk_le_L2 : (k : ℝ) ≤ (1 / 32 : ℝ) * (L₂ / L₃)) :
    (L₂ ^ 3) ^ (k * (k + 1) / 2) *
      (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) < 1 := by
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hfac := main_term_div_factorial_le hL_pos hM_pos hk1
  let step : ℝ := L₂ ^ 3
  have hstep_pos : 0 < step := by positivity
  have hLHS : step ^ (k * (k + 1) / 2) *
        (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) ≤
      step ^ (k * (k + 1) / 2) * (4 * M) * Real.exp (L / M) *
        (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by
    have heq : step ^ (k * (k + 1) / 2) *
          (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) =
        step ^ (k * (k + 1) / 2) * (4 * M) * Real.exp (L / M) *
          (((3 / 2 : ℝ) * L / M ^ 2) ^ k / (k.factorial : ℝ)) := by ring
    rw [heq]; gcongr
  refine lt_of_le_of_lt hLHS ?_
  have hprod_pos : 0 < step ^ (k * (k + 1) / 2) * (4 * M) * Real.exp (L / M) *
      (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by positivity
  rw [← Real.exp_zero, ← Real.exp_log hprod_pos]
  refine Real.exp_lt_exp.mpr ?_
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow step, Real.log_pow (5 * L / ((k : ℝ) * M ^ 2)) k, Real.log_exp]
  have hlog_step : Real.log step = 3 * L₃ := by
    dsimp only [step]; rw [Real.log_pow, ← hL3_def]; norm_num
  have hterm1 : ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log step ≤ (1 / 8 : ℝ) * (k : ℝ) * L₂ := by
    rw [hlog_step]
    have hdiv_le : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have h := Nat.div_mul_le_self (k * (k + 1)) 2
      have hR : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((k * (k + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR; linarith
    have hk1_le : (k : ℝ) + 1 ≤ (21 / 20 : ℝ) * (k : ℝ) := by linarith
    have hkl : (k : ℝ) * (3 * L₃) ≤ (3 / 32 : ℝ) * L₂ := by
      have := mul_le_mul_of_nonneg_right hk_le_L2 (by positivity : 0 ≤ 3 * L₃)
      have hEq : (1 / 32 : ℝ) * (L₂ / L₃) * (3 * L₃) = (3 / 32 : ℝ) * L₂ := by
        field_simp [hL3_pos.ne']
      linarith
    have h1 : ((k * (k + 1) / 2 : ℕ) : ℝ) * (3 * L₃) ≤
        ((21 / 40 : ℝ) * (k : ℝ)) * ((k : ℝ) * (3 * L₃)) := by
      have h2 : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (21 / 40 : ℝ) * (k : ℝ) * (k : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 3 * L₃)
      linarith
    have h2 : ((21 / 40 : ℝ) * (k : ℝ)) * ((k : ℝ) * (3 * L₃)) ≤
        ((21 / 40 : ℝ) * (k : ℝ)) * ((3 / 32 : ℝ) * L₂) :=
      mul_le_mul_of_nonneg_left hkl (by positivity)
    nlinarith [show 0 < (k : ℝ) * L₂ by positivity]
  have hterm2 : Real.log (4 * M) ≤ (1 / 20 : ℝ) * (k : ℝ) * L₂ := by
    have h1 : Real.log (4 * M) ≤ L₂ := by rw [hL2_def]; exact Real.log_le_log (by positivity) h4M
    nlinarith
  have hterm3 : L / M ≤ (1 / 4 : ℝ) * (k : ℝ) * L₂ := by
    have h := (div_le_iff₀ (by positivity : 0 < M * L₂)).mp hk_ge
    rw [div_le_iff₀ hM_pos]; nlinarith
  have hterm4 : Real.log (5 * L / ((k : ℝ) * M ^ 2)) ≤ -((1 / 2 : ℝ) * L₂) := by
    rw [Real.log_div (by positivity) (by positivity)]
    have hlow : L / (5 * L₂ ^ 4) ≤ (k : ℝ) * M ^ 2 / (5 * L) := by
      have hM2 : (L / L₂ ^ 2) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge 2
      have hkM2 : L ^ 2 / L₂ ^ 4 ≤ (k : ℝ) * M ^ 2 := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
        calc L ^ 2 / L₂ ^ 4 = 1 * (L / L₂ ^ 2) ^ 2 := by ring
          _ ≤ (k : ℝ) * M ^ 2 := mul_le_mul hk1R hM2 (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hkM2 (by positivity : 0 ≤ 5 * L)
      have heq : L ^ 2 / L₂ ^ 4 / (5 * L) = L / (5 * L₂ ^ 4) := by field_simp [hL_pos.ne']
      linarith
    have hlog_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log ((k : ℝ) * M ^ 2 / (5 * L)) := by
      have h1 := Real.log_le_log (by positivity) hlow
      rw [Real.log_div hL_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, ← hL2_def, ← hL3_def] at h1
      have h4L3 : 4 * L₃ + 4 ≤ (1 / 2 : ℝ) * L₂ := by nlinarith
      push_cast at h1; linarith [log_5_le_four]
    rw [Real.log_div (by positivity) (by positivity)] at hlog_ge
    linarith
  have hk_term4 : (k : ℝ) * Real.log (5 * L / ((k : ℝ) * M ^ 2)) ≤
      -((1 / 2 : ℝ) * (k : ℝ) * L₂) := by
    have := mul_le_mul_of_nonneg_left hterm4 (Nat.cast_nonneg k)
    linarith
  nlinarith [show 0 < (k : ℝ) * L₂ by positivity]

/-- **Stage 1 Dyadic Block Bound (Vandermonde)**: on `[M, 2M]` with `M₁ ≤ M ≤ M₀`, the number of
left-half solutions `(n, m)` is at most `5 * L / L₂^4 + L₂`. -/
private lemma stage1_dyadic_bound {t : ℕ} {M : ℝ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hM_lo : 160 * Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
      (Real.log (Real.log (t : ℝ))) ^ 2 ≤ M)
    (hM_hi : M ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)) :
    ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      5 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ 4 +
        Real.log (Real.log (t : ℝ)) := by
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩ :=
    large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  change 160 * L * L₃ / L₂ ^ 2 ≤ M at hM_lo
  change M ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3) at hM_hi
  change ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
    5 * L / L₂ ^ 4 + L₂
  have hM_ge_L_L2sq : L / L₂ ^ 2 ≤ M := by
    refine le_trans ?_ hM_lo
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_L_L2sq
  have hM_ge200 : 200 ≤ M := by
    have : (200 : ℝ) ≤ L / L₂ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : L₂ ^ 3 ≤ L :=
        (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hL_ge
      have h3 : L₂ ^ 3 = L₂ * L₂ ^ 2 := by ring
      nlinarith [sq_pos_of_pos hL2_pos]
    linarith
  have h300M : 300 * M ≤ L := by
    have hL2_43 : (10000 : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) := by
      have h1 : L₂ ^ (1 : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1; linarith
    have h1 : 32 * L / L₂ ^ ((4 : ℝ) / 3) ≤ L / 300 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  let k : ℕ := Nat.ceil (4 * L / (M * L₂))
  have hk_lo_val : (20 : ℝ) ≤ 4 * L / (M * L₂) := by
    have hL2_13 : (160 : ℝ) ≤ L₂ ^ ((1 : ℝ) / 3) := by
      have h1 : (160 : ℝ) ^ 3 ≤ L₂ := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h3 : ((160 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 160 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hM_L2 : M * L₂ ≤ 32 * L / L₂ ^ ((1 : ℝ) / 3) := by
      have hmul := mul_le_mul_of_nonneg_right hM_hi hL2_pos.le
      have hEq : 32 * L / L₂ ^ ((4 : ℝ) / 3) * L₂ = 32 * L / L₂ ^ ((1 : ℝ) / 3) := by
        have hsplit : L₂ ^ ((4 : ℝ) / 3) = L₂ ^ ((1 : ℝ) / 3) * L₂ := by
          rw [← Real.rpow_add_one hL2_pos.ne']; congr 1; norm_num
        rw [hsplit, ← div_div]
        exact div_mul_cancel₀ _ hL2_pos.ne'
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 : 20 * (32 * L / L₂ ^ ((1 : ℝ) / 3)) ≤ 4 * L := by
      have hmul : 640 * L ≤ 4 * L * L₂ ^ ((1 : ℝ) / 3) := by nlinarith
      have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)).mpr hmul
      linarith [show 20 * (32 * L / L₂ ^ ((1 : ℝ) / 3)) = 640 * L / L₂ ^ ((1 : ℝ) / 3) by ring]
    nlinarith
  have hk_ge : 4 * L / (M * L₂) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := hk_lo_val.trans hk_ge
  have hk_le : (k : ℝ) ≤ 5 * L / (M * L₂) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L / (M * L₂))
    have h4 : 4 * L / (M * L₂) = 4 * (L / (M * L₂)) := by ring
    have h5 : 5 * L / (M * L₂) = 5 * (L / (M * L₂)) := by ring
    linarith
  have hk_le_L2 : (k : ℝ) ≤ (1 / 32 : ℝ) * (L₂ / L₃) := by
    have h1 : 5 * L / (M * L₂) ≤ (1 / 32 : ℝ) * (L₂ / L₃) := by
      have hmul : 160 * L * L₃ ≤ M * L₂ ^ 2 := (div_le_iff₀ (by positivity)).mp hM_lo
      rw [div_le_iff₀ (by positivity)]
      have h2 : (1 / 32 : ℝ) * (L₂ / L₃) * (M * L₂) = M * L₂ ^ 2 / (32 * L₃) := by ring
      rw [h2, le_div_iff₀ (by positivity)]
      linarith
    exact hk_le.trans h1
  have hk_le_L2_raw : (k : ℝ) ≤ L₂ := by
    refine hk_le_L2.trans ?_
    have : L₂ / L₃ ≤ L₂ := div_le_self hL2_pos.le (by linarith)
    linarith
  have hk_small : 1200 * (k : ℝ) * M ≤ L := by
    have h1 : (k : ℝ) * M ≤ 5 * L / L₂ := by
      have h := (le_div_iff₀ (by positivity : 0 < M * L₂)).mp hk_le
      rw [le_div_iff₀ hL2_pos]; nlinarith
    have h2 : 1200 * (5 * L / L₂) ≤ L := by
      rw [show 1200 * (5 * L / L₂) = 6000 * L / L₂ by ring, div_le_iff₀ hL2_pos]
      nlinarith
    linarith
  have hk_err : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (L / (3 * M)) := by
    have hfac_pow : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h1 : 600 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤ 600 * (4 * (k : ℝ)) ^ k := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h4k_ne : (4 * (k : ℝ)) ^ k ≠ 0 := by positivity
    have hlog_le : Real.log (600 * (4 * (k : ℝ)) ^ k) ≤ L / (3 * M) := by
      rw [Real.log_mul (by norm_num) h4k_ne, Real.log_pow]
      have hlog4k : Real.log (4 * (k : ℝ)) ≤ L₃ + 2 := by
        have h4k : 4 * (k : ℝ) ≤ 4 * L₂ := by linarith
        have h := Real.log_le_log (by positivity) h4k
        rw [Real.log_mul (by norm_num) hL2_pos.ne'] at h
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith [log_two_le_one]
        linarith
      have hk_term : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (1 / 4 : ℝ) * (L / M) := by
        have h2 : (k : ℝ) * (L₃ + 2) ≤ (5 * L / (M * L₂)) * (2 * L₃) :=
          mul_le_mul hk_le (by linarith) (by positivity) (by positivity)
        have h3 : (5 * L / (M * L₂)) * (2 * L₃) = (10 * L₃ / L₂) * (L / M) := by ring
        have h4 : 10 * L₃ / L₂ ≤ 1 / 4 := by rw [div_le_iff₀ hL2_pos]; nlinarith
        have h4' : (10 * L₃ / L₂) * (L / M) ≤ (1 / 4 : ℝ) * (L / M) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h5 : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (k : ℝ) * (L₃ + 2) :=
          mul_le_mul_of_nonneg_left hlog4k (Nat.cast_nonneg k)
        linarith
      have h10_le : (10 : ℝ) ≤ (1 / 12 : ℝ) * (L / M) := by
        have : 300 ≤ L / M := (le_div_iff₀ hM_pos).mpr h300M
        linarith
      linarith [log_600_le_ten,
        show L / (3 * M) = (1 / 4 : ℝ) * (L / M) + (1 / 12 : ℝ) * (L / M) by ring]
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp_le
    linarith
  obtain ⟨hU_open, hU_sub, hdiff, hne0, hB_bound⟩ :=
    curve_deriv_on_dyadic ht16 hM_ge200 h300M hk_small hk_err
  let step : ℝ := L₂ ^ 3
  have hstep_pos : 0 < step := by positivity
  let B : ℝ := 4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)
  have hB_nn : 0 ≤ B := by positivity
  have hvan_small : step ^ (k * (k + 1) / 2) * B / (k.factorial : ℝ) < 1 :=
    stage1_van_small hL_pos hL2_pos hL3_pos rfl rfl hL3_sq hL3 hM_pos hM_ge_L_L2sq
      (by linarith) hk_ge20 hk_ge hk_le_L2
  obtain ⟨hSfin, hband_le, hS_props⟩ := leftHalfSet_band_ncard_eq_intSet (A := M) (B := 2 * M)
    (by omega : 2 ≤ t) (by linarith)
  have hS_card : ({m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
      ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}.ncard : ℝ) ≤ (M / step + 1) * (k : ℝ) := by
    refine ncard_le_of_subinterval_cover hM_pos hstep_pos hSfin
      (fun m hm => ⟨hm.1, hm.2.1⟩) (fun a b ha hb hab => ?_)
    by_cases hle : a ≤ b
    · have hsub_ab : Set.Icc a b ⊆ Set.Ioo (M / 2) (3 * M) :=
        (Set.Icc_subset_Icc ha hb).trans hU_sub
      have hsmall_ab : (b - a) ^ (k * (k + 1) / 2) * B / (k.factorial : ℝ) < 1 := by
        have hpow : (b - a) ^ (k * (k + 1) / 2) ≤ step ^ (k * (k + 1) / 2) :=
          pow_le_pow_left₀ (by linarith) hab _
        exact lt_of_le_of_lt (by gcongr) hvan_small
      exact ncard_int_points_le_of_vandermonde hU_open hsub_ab hdiff
        (fun x hx => hne0 x ⟨ha.trans hx.1, hx.2.trans hb⟩)
        (fun x hx => hB_bound x ⟨ha.trans hx.1, hx.2.trans hb⟩)
        hB_nn hsmall_ab (hSfin.subset Set.inter_subset_left)
        (fun m hm => ⟨hm.2.1, hm.2.2, (hS_props m hm.1).2.2⟩)
    · have hemp : ({m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
          ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t} ∩
          {m : ℤ | a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b}) = ∅ := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨_, h1, h2⟩; linarith
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le k
  have hfinal : (M / step + 1) * (k : ℝ) ≤ 5 * L / L₂ ^ 4 + L₂ := by
    have h1 : (M / step) * (k : ℝ) ≤ 5 * L / L₂ ^ 4 := by
      calc (M / step) * (k : ℝ) ≤ (M / L₂ ^ 3) * (5 * L / (M * L₂)) :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = 5 * L / L₂ ^ 4 := by field_simp [hM_pos.ne', hL2_pos.ne']
    linarith
  have hbandR : ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      ({m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
        ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}.ncard : ℝ) := by exact_mod_cast hband_le
  exact (hbandR.trans hS_card).trans hfinal

private lemma stage2_fac_small {L L₂ L₃ M : ℝ} {k R : ℕ}
    (hL_pos : 0 < L) (hL2_pos : 0 < L₂) (hL3_pos : 0 < L₃)
    (hL2_def : L₂ = Real.log L) (hL3_def : L₃ = Real.log L₂)
    (hL3_sq : L₃ ^ 2 ≤ L₂) (hL3_big : (10 ^ 8 : ℝ) ≤ L₃)
    (hM_pos : 0 < M) (hM_ge : L / L₂ ^ 3 ≤ M) (h4M : 4 * M ≤ L)
    (hk_ge20 : (20 : ℝ) ≤ (k : ℝ)) (hk_ge : 8 * L / (M * L₂) ≤ (k : ℝ))
    (hk_le_L2sq : (k : ℝ) ≤ L₂ ^ 2)
    (hR_pos : (0 : ℝ) < (R : ℝ)) (hR_le : (R : ℝ) ≤ L₂ / (16 * L₃)) :
    ((R * k).factorial : ℝ) *
      (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) < 1 := by
  let D : ℕ := R * k
  have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; push_cast; positivity
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hfac := main_term_div_factorial_le hL_pos hM_pos hk1
  have hDfac : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast Nat.factorial_le_pow D
  have hLHS : (D.factorial : ℝ) *
        (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) ≤
      (D : ℝ) ^ D * (4 * M) * Real.exp (L / M) * (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by
    have heq : (D.factorial : ℝ) *
          (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) =
        (D.factorial : ℝ) * (4 * M) * Real.exp (L / M) *
          (((3 / 2 : ℝ) * L / M ^ 2) ^ k / (k.factorial : ℝ)) := by ring
    rw [heq]; gcongr
  refine lt_of_le_of_lt hLHS ?_
  have hprod_pos : 0 < (D : ℝ) ^ D * (4 * M) * Real.exp (L / M) *
      (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by positivity
  rw [← Real.exp_zero, ← Real.exp_log hprod_pos]
  refine Real.exp_lt_exp.mpr ?_
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow (D : ℝ) D, Real.log_pow (5 * L / ((k : ℝ) * M ^ 2)) k, Real.log_exp]
  have hD_le_L2cube : (D : ℝ) ≤ L₂ ^ 3 := by
    dsimp only [D]; push_cast
    have hR_le_L2 : (R : ℝ) ≤ L₂ := hR_le.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    calc (R : ℝ) * (k : ℝ) ≤ L₂ * L₂ ^ 2 :=
          mul_le_mul hR_le_L2 hk_le_L2sq (by positivity) (by positivity)
      _ = L₂ ^ 3 := by ring
  have hlogD : Real.log (D : ℝ) ≤ 3 * L₃ := by
    have h := Real.log_le_log hD_pos hD_le_L2cube
    rw [Real.log_pow, ← hL3_def] at h; push_cast at h; exact h
  have hterm1 : (D : ℝ) * Real.log (D : ℝ) ≤ (3 / 16 : ℝ) * (k : ℝ) * L₂ := by
    have hDeq : (D : ℝ) = (R : ℝ) * (k : ℝ) := by dsimp only [D]; push_cast; rfl
    have h1 : (D : ℝ) * Real.log (D : ℝ) ≤ ((R : ℝ) * (k : ℝ)) * (3 * L₃) := by
      rw [← hDeq]; exact mul_le_mul_of_nonneg_left hlogD hD_pos.le
    have h2 : (R : ℝ) * (3 * L₃) ≤ (3 / 16 : ℝ) * L₂ := by
      have := mul_le_mul_of_nonneg_right hR_le (by positivity : 0 ≤ 3 * L₃)
      have hEq : L₂ / (16 * L₃) * (3 * L₃) = (3 / 16 : ℝ) * L₂ := by
        field_simp [hL3_pos.ne']
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm2 : Real.log (4 * M) ≤ (1 / 20 : ℝ) * (k : ℝ) * L₂ := by
    have h1 : Real.log (4 * M) ≤ L₂ := by rw [hL2_def]; exact Real.log_le_log (by positivity) h4M
    nlinarith
  have hterm3 : L / M ≤ (1 / 8 : ℝ) * (k : ℝ) * L₂ := by
    have h := (div_le_iff₀ (by positivity : 0 < M * L₂)).mp hk_ge
    rw [div_le_iff₀ hM_pos]; nlinarith
  have hterm4 : Real.log (5 * L / ((k : ℝ) * M ^ 2)) ≤ -((1 / 2 : ℝ) * L₂) := by
    rw [Real.log_div (by positivity) (by positivity)]
    have hlow : L / (5 * L₂ ^ 6) ≤ (k : ℝ) * M ^ 2 / (5 * L) := by
      have hM2 : (L / L₂ ^ 3) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hM_ge 2
      have hkM2 : L ^ 2 / L₂ ^ 6 ≤ (k : ℝ) * M ^ 2 := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by linarith
        calc L ^ 2 / L₂ ^ 6 = 1 * (L / L₂ ^ 3) ^ 2 := by ring
          _ ≤ (k : ℝ) * M ^ 2 := mul_le_mul hk1R hM2 (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hkM2 (by positivity : 0 ≤ 5 * L)
      have heq : L ^ 2 / L₂ ^ 6 / (5 * L) = L / (5 * L₂ ^ 6) := by field_simp [hL_pos.ne']
      linarith
    have hlog_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log ((k : ℝ) * M ^ 2 / (5 * L)) := by
      have h1 := Real.log_le_log (by positivity) hlow
      rw [Real.log_div hL_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, ← hL2_def, ← hL3_def] at h1
      have h6L3 : 6 * L₃ + 4 ≤ (1 / 2 : ℝ) * L₂ := by nlinarith
      push_cast at h1; linarith [log_5_le_four]
    rw [Real.log_div (by positivity) (by positivity)] at hlog_ge
    linarith
  have hk_term4 : (k : ℝ) * Real.log (5 * L / ((k : ℝ) * M ^ 2)) ≤
      -((1 / 2 : ℝ) * (k : ℝ) * L₂) := by
    have := mul_le_mul_of_nonneg_left hterm4 (Nat.cast_nonneg k)
    linarith
  nlinarith [show 0 < (k : ℝ) * L₂ by positivity]

/-- **Stage 2 Dyadic Block Bound (Factorial `D!`)**: on `[M, 2M]` with `M₂ ≤ M ≤ M₁`, the number of
left-half solutions `(n, m)` is at most `32 * M * L₃ / L₂ + L₂^2`. -/
private lemma stage2_dyadic_bound {t : ℕ} {M : ℝ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hM_lo : Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
      (Real.log (Real.log (t : ℝ))) ^ 3 ≤ M)
    (hM_hi : M ≤ 160 * Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
      (Real.log (Real.log (t : ℝ))) ^ 2) :
    ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      32 * M * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ)) +
        (Real.log (Real.log (t : ℝ))) ^ 2 := by
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩ :=
    large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  change L * L₃ ^ 2 / L₂ ^ 3 ≤ M at hM_lo
  change M ≤ 160 * L * L₃ / L₂ ^ 2 at hM_hi
  change ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
    32 * M * L₃ / L₂ + L₂ ^ 2
  have hM_ge_L_L2cube : L / L₂ ^ 3 ≤ M := by
    refine le_trans ?_ hM_lo
    have h1 : (1 : ℝ) ≤ L₃ ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_L_L2cube
  have hM_ge200 : 200 ≤ M := by
    have h1 : (200 : ℝ) ≤ L / L₂ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : L₂ ^ 4 ≤ L :=
        (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hL_ge
      have h4 : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
      nlinarith [pow_pos hL2_pos 3]
    linarith
  have h300M : 300 * M ≤ L := by
    have h1 : 160 * L * L₃ / L₂ ^ 2 ≤ L / 300 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hcoef : 48000 * L₃ ≤ L₂ ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hcoef hL_pos.le
      linarith
    linarith
  let k : ℕ := Nat.ceil (8 * L / (M * L₂))
  have hk_lo_val : (20 : ℝ) ≤ 8 * L / (M * L₂) := by
    have hML2 : M * L₂ ≤ 160 * L * L₃ / L₂ := by
      have hmul := mul_le_mul_of_nonneg_right hM_hi hL2_pos.le
      have hEq : 160 * L * L₃ / L₂ ^ 2 * L₂ = 160 * L * L₃ / L₂ := by field_simp [hL2_pos.ne']
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h1 : 20 * (160 * L * L₃ / L₂) ≤ 8 * L := by
      have hcoef : 3200 * L₃ ≤ 8 * L₂ := by nlinarith
      have h2 : 3200 * L * L₃ ≤ 8 * L * L₂ := by
        have := mul_le_mul_of_nonneg_left hcoef hL_pos.le; linarith
      have h3 := (div_le_iff₀ hL2_pos).mpr h2
      linarith [show 20 * (160 * L * L₃ / L₂) = 3200 * L * L₃ / L₂ by ring]
    linarith
  have hk_ge : 8 * L / (M * L₂) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := hk_lo_val.trans hk_ge
  have hk_le : (k : ℝ) ≤ 9 * L / (M * L₂) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * L / (M * L₂))
    have h8 : 8 * L / (M * L₂) = 8 * (L / (M * L₂)) := by ring
    have h9 : 9 * L / (M * L₂) = 9 * (L / (M * L₂)) := by ring
    linarith
  have hk_le_L2sq : (k : ℝ) ≤ L₂ ^ 2 := by
    have h1 : 9 * L / (M * L₂) ≤ 9 * L₂ ^ 2 / L₃ ^ 2 := by
      have hmul : L * L₃ ^ 2 ≤ M * L₂ ^ 3 := (div_le_iff₀ (by positivity)).mp hM_lo
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA : 9 * L * L₃ ^ 2 = 9 * (L * L₃ ^ 2) := by ring
      have hB : 9 * L₂ ^ 2 * (M * L₂) = 9 * (M * L₂ ^ 3) := by ring
      linarith
    have h2 : 9 * L₂ ^ 2 / L₃ ^ 2 ≤ L₂ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h9 : (9 : ℝ) ≤ L₃ ^ 2 := by nlinarith only [hL3]
      exact (mul_le_mul_of_nonneg_right h9 (sq_nonneg L₂)).trans (by ring_nf; rfl)
    exact (hk_le.trans h1).trans h2
  let R : ℕ := Nat.floor (L₂ / (16 * L₃))
  have hR_le : (R : ℝ) ≤ L₂ / (16 * L₃) := Nat.floor_le (by positivity)
  have hR_ge : L₂ / (32 * L₃) ≤ (R : ℝ) := by
    have hlt : L₂ / (16 * L₃) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ L₂ / (32 * L₃) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hL3_sq, hL3]
    linarith [show L₂ / (16 * L₃) = L₂ / (32 * L₃) + L₂ / (32 * L₃) by ring]
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_ge
  let D : ℕ := R * k
  have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp only [D]; push_cast; positivity
  have hk_small : 1200 * (k : ℝ) * M ≤ L := by
    have h1 : (k : ℝ) * M ≤ 9 * L / L₂ := by
      have h := (le_div_iff₀ (by positivity : 0 < M * L₂)).mp hk_le
      rw [le_div_iff₀ hL2_pos]; linarith [show (k : ℝ) * M * L₂ = (k : ℝ) * (M * L₂) by ring]
    have h2 : 1200 * (9 * L / L₂) ≤ L := by
      rw [show 1200 * (9 * L / L₂) = 10800 * L / L₂ by ring, div_le_iff₀ hL2_pos]
      nlinarith only [hL_pos, hL2_large]
    linarith
  have hk_err : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (L / (3 * M)) := by
    have hfac_pow : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h1 : 600 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤ 600 * (4 * (k : ℝ)) ^ k := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have h4k_ne : (4 * (k : ℝ)) ^ k ≠ 0 := by positivity
    have hlog_le : Real.log (600 * (4 * (k : ℝ)) ^ k) ≤ L / (3 * M) := by
      rw [Real.log_mul (by norm_num) h4k_ne, Real.log_pow]
      have hlog4k : Real.log (4 * (k : ℝ)) ≤ 3 * L₃ := by
        have h4k : 4 * (k : ℝ) ≤ L₂ ^ 3 := by
          have h4L : 4 * L₂ ^ 2 ≤ L₂ ^ 3 := by
            have h3 : L₂ ^ 3 = L₂ * L₂ ^ 2 := by ring
            have h4 : (4 : ℝ) ≤ L₂ := by linarith
            rw [h3]; exact mul_le_mul_of_nonneg_right h4 (sq_nonneg L₂)
          linarith
        have h := Real.log_le_log (by positivity) h4k
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hk_term : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (1 / 4 : ℝ) * (L / M) := by
        have h2 : (k : ℝ) * (3 * L₃) ≤ (9 * L / (M * L₂)) * (3 * L₃) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have h3 : (9 * L / (M * L₂)) * (3 * L₃) = (27 * L₃ / L₂) * (L / M) := by ring
        have h4 : 27 * L₃ / L₂ ≤ 1 / 4 := by
          rw [div_le_iff₀ hL2_pos]; nlinarith only [hL3_sq, hL3]
        have h4' : (27 * L₃ / L₂) * (L / M) ≤ (1 / 4 : ℝ) * (L / M) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h5 : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (k : ℝ) * (3 * L₃) :=
          mul_le_mul_of_nonneg_left hlog4k (Nat.cast_nonneg k)
        linarith
      have h10_le : (10 : ℝ) ≤ (1 / 12 : ℝ) * (L / M) := by
        have : 300 ≤ L / M := (le_div_iff₀ hM_pos).mpr h300M
        linarith
      linarith [log_600_le_ten,
        show L / (3 * M) = (1 / 4 : ℝ) * (L / M) + (1 / 12 : ℝ) * (L / M) by ring]
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp_le
    linarith
  obtain ⟨hU_open, hU_sub, hdiff, hne0, hB_bound⟩ :=
    curve_deriv_on_dyadic ht16 hM_ge200 h300M hk_small hk_err
  let B : ℝ := 4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)
  have hfac_small : (D.factorial : ℝ) * B / (k.factorial : ℝ) < 1 :=
    stage2_fac_small hL_pos hL2_pos hL3_pos rfl rfl hL3_sq hL3 hM_pos hM_ge_L_L2cube
      (by linarith) hk_ge20 hk_ge hk_le_L2sq hR_pos hR_le
  obtain ⟨hSfin, hband_le, hS_props⟩ := leftHalfSet_band_ncard_eq_intSet (A := M) (B := 2 * M)
    (by omega : 2 ≤ t) (by linarith)
  have hS_card : ({m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
      ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}.ncard : ℝ) ≤ (M / (D : ℝ) + 1) * (k : ℝ) := by
    refine ncard_le_of_subinterval_cover hM_pos hD_pos hSfin
      (fun m hm => ⟨hm.1, hm.2.1⟩) (fun a b ha hb hab => ?_)
    have hsub_ab : Set.Icc a b ⊆ Set.Ioo (M / 2) (3 * M) :=
      (Set.Icc_subset_Icc ha hb).trans hU_sub
    exact ncard_int_points_le_of_factorial hU_open hsub_ab hdiff
      (fun x hx => hne0 x ⟨ha.trans hx.1, hx.2.trans hb⟩)
      (fun x hx => hB_bound x ⟨ha.trans hx.1, hx.2.trans hb⟩)
      hab hfac_small (hSfin.subset Set.inter_subset_left)
      (fun m hm => ⟨hm.2.1, hm.2.2, (hS_props m hm.1).2.2⟩)
  have hfinal : (M / (D : ℝ) + 1) * (k : ℝ) ≤ 32 * M * L₃ / L₂ + L₂ ^ 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have h1 : (M / (D : ℝ)) * (k : ℝ) = M / (R : ℝ) := by
      have hDeq : (D : ℝ) = (R : ℝ) * (k : ℝ) := by dsimp only [D]; push_cast; rfl
      rw [hDeq]; field_simp [hR_pos.ne', hk_ne]
    have h2 : M / (R : ℝ) ≤ 32 * M * L₃ / L₂ := by
      calc M / (R : ℝ) ≤ M / (L₂ / (32 * L₃)) :=
            div_le_div_of_nonneg_left hM_pos.le (by positivity) hR_ge
        _ = 32 * M * L₃ / L₂ := by field_simp [hL2_pos.ne', hL3_pos.ne']
    linarith
  have hbandR : ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      ({m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧
        ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}.ncard : ℝ) := by exact_mod_cast hband_le
  exact (hbandR.trans hS_card).trans hfinal

/-- Dyadic decomposition helper: covering `[A, B]` (`0 < A ≤ B`) by `J = Nat.log 2 ⌊B/A⌋₊ + 1`
blocks `[A * 2^j, 2 * (A * 2^j)]`. -/
private lemma leftHalfSet_dyadic_sum {t : ℕ} {A B : ℝ} (ht : 2 ≤ t) (hA : 0 < A) (hAB : A ≤ B)
    (F : ℝ → ℝ)
    (hblock : ∀ M : ℝ, A ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤ F M) :
    let J : ℕ := Nat.log 2 (Nat.floor (B / A)) + 1
    ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, F (A * (2 : ℝ) ^ j) := by
  intro J
  have hq_ge1 : 1 ≤ Nat.floor (B / A) :=
    Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hAB)
  have h2J_gt : B / A < (2 : ℝ) ^ J := by
    have h1 : B / A < ((Nat.floor (B / A) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (B / A)
    have h2 : Nat.floor (B / A) + 1 ≤ 2 ^ J :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.floor (B / A)))
    have h2R : ((Nat.floor (B / A) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast h2
    exact lt_of_lt_of_le h1 h2R
  have h2Jm1_le : (2 : ℝ) ^ (J - 1) ≤ B / A := by
    have h1 : 2 ^ (J - 1) ≤ Nat.floor (B / A) := by
      have : J - 1 = Nat.log 2 (Nat.floor (B / A)) := by dsimp only [J]; omega
      rw [this]
      exact Nat.pow_log_le_self 2 (by omega)
    have h1R : (2 : ℝ) ^ (J - 1) ≤ (Nat.floor (B / A) : ℝ) := by exact_mod_cast h1
    exact h1R.trans (Nat.floor_le (div_nonneg (by linarith) hA.le))
  let blk : ℕ → Set (ℕ × ℕ) := fun j =>
    {p ∈ leftHalfSet t | A * (2 : ℝ) ^ j ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (A * (2 : ℝ) ^ j)}
  have hcover : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      ⋃ j ∈ Finset.range J, blk j := by
    intro p ⟨hp, hpA, hpB⟩
    let r : ℕ := Nat.floor ((p.2 : ℝ) / A)
    have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hpA)
    let j : ℕ := Nat.log 2 r
    have hj_lt : j < J := by
      have hr_le : r ≤ Nat.floor (B / A) :=
        Nat.floor_mono (div_le_div_of_nonneg_right hpB hA.le)
      have hlog_le : j ≤ Nat.log 2 (Nat.floor (B / A)) := Nat.log_mono_right hr_le
      dsimp only [J]; omega
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hp, ?_, ?_⟩
    · have h1 : (2 : ℝ) ^ j ≤ (r : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (r : ℝ) ≤ (p.2 : ℝ) / A := Nat.floor_le (by positivity)
      have h3 := (le_div_iff₀ hA).mp (h1.trans h2)
      linarith
    · have h1 : (p.2 : ℝ) / A < ((r + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : r + 1 ≤ 2 ^ (j + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r)
      have h2R : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h2
      have h3 : (p.2 : ℝ) / A ≤ 2 * (2 : ℝ) ^ j := by
        have := (h1.le.trans h2R)
        rwa [pow_succ'] at this
      have h4 := (div_le_iff₀ hA).mp h3
      linarith
  have hfinU : (⋃ j ∈ Finset.range J, blk j).Finite :=
    (Finset.finite_toSet _).biUnion (fun j _ => (leftHalfSet_finite ht).subset (fun _ hp => hp.1))
  have hcard1 : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard ≤
      (⋃ j ∈ Finset.range J, blk j).ncard := Set.ncard_le_ncard hcover hfinU
  have hcard2 : (⋃ j ∈ Finset.range J, blk j).ncard ≤ ∑ j ∈ Finset.range J, (blk j).ncard := by
    clear hcover hcard1 hfinU hblock
    induction J with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert,
        Finset.sum_insert Finset.notMem_range_self]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hcardR : ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, ((blk j).ncard : ℝ) := by
    have hnat := hcard1.trans hcard2
    exact_mod_cast hnat
  refine hcardR.trans (Finset.sum_le_sum (fun j hj => ?_))
  have hj_le : j ≤ J - 1 := by
    have := Finset.mem_range.mp hj; dsimp only [J] at this ⊢; omega
  have hMj_ge : A ≤ A * (2 : ℝ) ^ j := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hMj_le : A * (2 : ℝ) ^ j ≤ B := by
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J - 1) := pow_le_pow_right₀ (by norm_num) hj_le
    have h2 : (2 : ℝ) ^ j ≤ B / A := h1.trans h2Jm1_le
    have h3 := (le_div_iff₀ hA).mp h2
    linarith
  exact hblock (A * (2 : ℝ) ^ j) hMj_ge hMj_le

private lemma stage2_sum_bound {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ)
    let L₂ := Real.log L
    let L₃ := Real.log L₂
    ({p ∈ leftHalfSet t | L * L₃ ^ 2 / L₂ ^ 3 ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ 160 * L * L₃ / L₂ ^ 2}.ncard : ℝ) ≤
      10241 * (L * L₃ ^ 2 / L₂ ^ 3) := by
  intro L L₂ L₃
  have ht2 : 2 ≤ t := by omega
  obtain ⟨hL_pos, hL2_pos, hL3_pos, _, hL2_large, hL_ge, hL3_sq⟩ :=
    large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  let M₂ : ℝ := L * L₃ ^ 2 / L₂ ^ 3
  let M₁ : ℝ := 160 * L * L₃ / L₂ ^ 2
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₂_le_M₁ : M₂ ≤ M₁ := by
    dsimp only [M₂, M₁]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L₃ ≤ 160 * L₂ := by nlinarith only [hL3_sq, hL3]
    have h2 : L * L₃ ^ 2 * L₂ ^ 2 = (L * L₃ * L₂ ^ 2) * L₃ := by ring
    have h3 : 160 * L * L₃ * L₂ ^ 3 = (L * L₃ * L₂ ^ 2) * (160 * L₂) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  let J₂ : ℕ := Nat.log 2 (Nat.floor (M₁ / M₂)) + 1
  have hsum := leftHalfSet_dyadic_sum ht2 hM₂_pos hM₂_le_M₁
    (fun M => 32 * M * L₃ / L₂ + L₂ ^ 2)
    (fun M h1 h2 => stage2_dyadic_bound ht16 hL3 h1 h2)
  dsimp only at hsum
  have hJ₂_le : (J₂ : ℝ) ≤ L₂ := by
    have hlog_le : Nat.log 2 (Nat.floor (M₁ / M₂)) ≤ Nat.floor (M₁ / M₂) :=
      Nat.log_le_self 2 _
    have hJ2R : (J₂ : ℝ) ≤ (Nat.floor (M₁ / M₂) : ℝ) + 1 := by
      dsimp only [J₂]; exact_mod_cast Nat.add_le_add_right hlog_le 1
    have hEq : M₁ / M₂ = 160 * L₂ / L₃ := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hL2_ne : L₂ ≠ 0 := hL2_pos.ne'
      have hL3_ne : L₃ ≠ 0 := hL3_pos.ne'
      dsimp only [M₁, M₂]; field_simp [hL_ne, hL2_ne, hL3_ne]
    have hfl : (Nat.floor (M₁ / M₂) : ℝ) ≤ 160 * L₂ / L₃ :=
      (Nat.floor_le (by positivity)).trans (by rw [hEq])
    have h1 : 160 * L₂ / L₃ ≤ L₂ / 2 := by
      rw [div_le_div_iff₀ hL3_pos (by norm_num)]; nlinarith only [hL3, hL2_pos]
    linarith
  have h2J2_le : M₂ * (2 : ℝ) ^ J₂ ≤ 2 * M₁ := by
    have hfl1 : 1 ≤ Nat.floor (M₁ / M₂) :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hM₂_pos]; exact hM₂_le_M₁)
    have hpow : 2 ^ (J₂ - 1) ≤ Nat.floor (M₁ / M₂) := by
      have : J₂ - 1 = Nat.log 2 (Nat.floor (M₁ / M₂)) := by dsimp only [J₂]; omega
      rw [this]; exact Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ (J₂ - 1) ≤ M₁ / M₂ :=
      (by exact_mod_cast hpow : (2 : ℝ) ^ (J₂ - 1) ≤ (Nat.floor (M₁ / M₂) : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2J : (2 : ℝ) ^ J₂ = 2 * (2 : ℝ) ^ (J₂ - 1) := by
      have hpos : 1 ≤ J₂ := by dsimp only [J₂]; omega
      conv_lhs => rw [show J₂ = (J₂ - 1) + 1 by omega, pow_succ']
    rw [h2J]
    have hmul := (le_div_iff₀ hM₂_pos).mp hpowR
    linarith
  have hgeom : ∑ j ∈ Finset.range J₂, M₂ * (2 : ℝ) ^ j ≤ 2 * M₁ := by
    have hsum2 : ∑ j ∈ Finset.range J₂, (2 : ℝ) ^ j = (2 : ℝ) ^ J₂ - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) J₂; linarith
    rw [← Finset.mul_sum, hsum2]
    linarith [hM₂_pos]
  have hsplit : ∑ j ∈ Finset.range J₂, (32 * (M₂ * (2 : ℝ) ^ j) * L₃ / L₂ + L₂ ^ 2) =
      (32 * L₃ / L₂) * (∑ j ∈ Finset.range J₂, M₂ * (2 : ℝ) ^ j) + (J₂ : ℝ) * L₂ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hmain : (32 * L₃ / L₂) * (2 * M₁) = 10240 * M₂ := by
    dsimp only [M₁, M₂]; field_simp [hL2_pos.ne']; ring
  have herr : (J₂ : ℝ) * L₂ ^ 2 ≤ M₂ := by
    have h1 : (J₂ : ℝ) * L₂ ^ 2 ≤ L₂ ^ 3 := by
      have h3 : L₂ ^ 3 = L₂ * L₂ ^ 2 := by ring
      rw [h3]; exact mul_le_mul_of_nonneg_right hJ₂_le (sq_nonneg L₂)
    have h2 : L₂ ^ 3 ≤ M₂ := by
      dsimp only [M₂]; rw [le_div_iff₀ (by positivity)]
      have hL6 : L₂ ^ 6 ≤ L :=
        (pow_le_pow_right₀ (by linarith) (by norm_num : 6 ≤ 10)).trans hL_ge
      have hL3_1 : (1 : ℝ) ≤ L₃ ^ 2 := by nlinarith only [hL3]
      have h6eq : L₂ ^ 3 * L₂ ^ 3 = L₂ ^ 6 := by ring
      rw [h6eq]
      calc L₂ ^ 6 ≤ L := hL6
        _ = L * 1 := (mul_one L).symm
        _ ≤ L * L₃ ^ 2 := mul_le_mul_of_nonneg_left hL3_1 hL_pos.le
    linarith
  have hcomb : (32 * L₃ / L₂) * (∑ j ∈ Finset.range J₂, M₂ * (2 : ℝ) ^ j) + (J₂ : ℝ) * L₂ ^ 2 ≤
      10241 * M₂ := by
    have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 32 * L₃ / L₂)
    linarith
  exact hsum.trans (by rw [hsplit]; exact hcomb)

private lemma stage1_sum_bound {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ)
    let L₂ := Real.log L
    let L₃ := Real.log L₂
    ({p ∈ leftHalfSet t | 160 * L * L₃ / L₂ ^ 2 ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3)}.ncard : ℝ) ≤
      L * L₃ ^ 2 / L₂ ^ 3 := by
  intro L L₂ L₃
  have ht2 : 2 ≤ t := by omega
  obtain ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, hL3_sq⟩ :=
    large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  let M₂ : ℝ := L * L₃ ^ 2 / L₂ ^ 3
  let M₁ : ℝ := 160 * L * L₃ / L₂ ^ 2
  let M₀ : ℝ := 32 * L / L₂ ^ ((4 : ℝ) / 3)
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₁_le_M₀ : M₁ ≤ M₀ := by
    dsimp only [M₁, M₀]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : 5 * L₃ ≤ L₂ ^ ((2 : ℝ) / 3) := by
      have hcube : (5 * L₃) ^ 3 ≤ L₂ ^ 2 := by
        have h3 : L₃ ^ 3 ≤ L₂ :=
          (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hL2_ge
        have h125 : (125 : ℝ) ≤ L₂ := by linarith
        have hEq : (5 * L₃) ^ 3 = 125 * L₃ ^ 3 := by ring
        rw [hEq]
        calc (125 : ℝ) * L₃ ^ 3 ≤ L₂ * L₂ :=
              mul_le_mul h125 h3 (by positivity) hL2_pos.le
          _ = L₂ ^ 2 := by ring
      have h1 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : ((5 * L₃) ^ 3) ^ ((1 : ℝ) / 3) = 5 * L₃ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h3 : (L₂ ^ 2) ^ ((1 : ℝ) / 3) = L₂ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 32 * L * L₂ ^ ((4 : ℝ) / 3))
    have hL2_sq : L₂ ^ ((2 : ℝ) / 3) * L₂ ^ ((4 : ℝ) / 3) = L₂ ^ 2 := by
      rw [← Real.rpow_add hL2_pos]
      have : (2 : ℝ) / 3 + 4 / 3 = ((2 : ℕ) : ℝ) := by push_cast; norm_num
      rw [this, Real.rpow_natCast]
    have hEq1 : 5 * L₃ * (32 * L * L₂ ^ ((4 : ℝ) / 3)) =
        160 * L * L₃ * L₂ ^ ((4 : ℝ) / 3) := by ring
    have hEq2 : L₂ ^ ((2 : ℝ) / 3) * (32 * L * L₂ ^ ((4 : ℝ) / 3)) = 32 * L * L₂ ^ 2 := by
      rw [← hL2_sq]; ring
    linarith
  let J₁ : ℕ := Nat.log 2 (Nat.floor (M₀ / M₁)) + 1
  have hsum := leftHalfSet_dyadic_sum ht2 hM₁_pos hM₁_le_M₀
    (fun _ => 5 * L / L₂ ^ 4 + L₂)
    (fun M h1 h2 => stage1_dyadic_bound ht16 hL3 h1 h2)
  dsimp only at hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hratio : M₀ / M₁ ≤ L₂ := by
    have hEq : M₀ / M₁ = L₂ ^ ((2 : ℝ) / 3) / (5 * L₃) := by
      have hsplit : L₂ ^ 2 = L₂ ^ ((2 : ℝ) / 3) * L₂ ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_add hL2_pos]
        have : (2 : ℝ) / 3 + 4 / 3 = ((2 : ℕ) : ℝ) := by push_cast; norm_num
        rw [this, Real.rpow_natCast]
      rw [div_eq_div_iff hM₁_pos.ne' (by positivity)]
      dsimp only [M₀, M₁]
      rw [hsplit]
      have hL2_23 : L₂ ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL2_pos _).ne'
      have hEqL : 32 * L / L₂ ^ ((4 : ℝ) / 3) * (5 * L₃) =
          160 * L * L₃ / L₂ ^ ((4 : ℝ) / 3) := by ring
      have hEqR : L₂ ^ ((2 : ℝ) / 3) *
          (160 * L * L₃ / (L₂ ^ ((2 : ℝ) / 3) * L₂ ^ ((4 : ℝ) / 3))) =
          160 * L * L₃ / L₂ ^ ((4 : ℝ) / 3) := by
        rw [← div_div, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hL2_23]
      rw [hEqL, hEqR]
    rw [hEq, div_le_iff₀ (by positivity)]
    have h1 : L₂ ^ ((2 : ℝ) / 3) ≤ L₂ := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (2 : ℝ) / 3 ≤ 1)
    have h5 : (1 : ℝ) ≤ 5 * L₃ := by linarith
    calc L₂ ^ ((2 : ℝ) / 3) ≤ L₂ := h1
      _ = L₂ * 1 := (mul_one L₂).symm
      _ ≤ L₂ * (5 * L₃) := mul_le_mul_of_nonneg_left h5 hL2_pos.le
  have hJ1_le : (J₁ : ℝ) ≤ 4 * L₃ := by
    have hfl1 : 1 ≤ Nat.floor (M₀ / M₁) :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hM₁_pos]; exact hM₁_le_M₀)
    have hpow : 2 ^ (J₁ - 1) ≤ Nat.floor (M₀ / M₁) := by
      have : J₁ - 1 = Nat.log 2 (Nat.floor (M₀ / M₁)) := by dsimp only [J₁]; omega
      rw [this]; exact Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ (J₁ - 1) ≤ L₂ :=
      ((by exact_mod_cast hpow : (2 : ℝ) ^ (J₁ - 1) ≤ (Nat.floor (M₀ / M₁) : ℝ)).trans
        (Nat.floor_le (by positivity))).trans hratio
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hJ1_sub : ((J₁ - 1 : ℕ) : ℝ) = (J₁ : ℝ) - 1 := by
      have : 1 ≤ J₁ := by dsimp only [J₁]; omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hJ1_sub] at hlog
    have hmul : ((J₁ : ℝ) - 1) * (1 / 2 : ℝ) ≤ ((J₁ : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by
        have : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by dsimp only [J₁]; omega)
        linarith)
    linarith
  have hprod_le : (4 * L₃) * (5 * L / L₂ ^ 4 + L₂) ≤ M₂ := by
    have h1 : (4 * L₃) * (5 * L / L₂ ^ 4) ≤ (1 / 2 : ℝ) * M₂ := by
      dsimp only [M₂]
      have hEq : (4 * L₃) * (5 * L / L₂ ^ 4) = (20 / (L₂ * L₃)) * (L * L₃ ^ 2 / L₂ ^ 3) := by
        field_simp [hL2_pos.ne', hL3_pos.ne']; ring
      rw [hEq]
      have h20 : 20 / (L₂ * L₃) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hL2_large, hL3]
      exact mul_le_mul_of_nonneg_right h20 (by positivity)
    have h2 : (4 * L₃) * L₂ ≤ (1 / 2 : ℝ) * M₂ := by
      dsimp only [M₂]
      rw [show (1 / 2 : ℝ) * (L * L₃ ^ 2 / L₂ ^ 3) = L * L₃ ^ 2 / (2 * L₂ ^ 3) by ring,
        le_div_iff₀ (by positivity)]
      have hL5 : L₂ ^ 5 ≤ L :=
        (pow_le_pow_right₀ (by linarith) (by norm_num : 5 ≤ 10)).trans hL_ge
      have h8 : 8 * L₃ ≤ L₂ * L₃ ^ 2 := by
        have h1' : (8 : ℝ) ≤ L₂ * L₃ := by nlinarith only [hL2_large, hL3]
        calc (8 : ℝ) * L₃ ≤ (L₂ * L₃) * L₃ := mul_le_mul_of_nonneg_right h1' hL3_pos.le
          _ = L₂ * L₃ ^ 2 := by ring
      have hEqL : 4 * L₃ * L₂ * (2 * L₂ ^ 3) = (8 * L₃) * L₂ ^ 4 := by ring
      rw [hEqL]
      calc (8 * L₃) * L₂ ^ 4 ≤ (L₂ * L₃ ^ 2) * L₂ ^ 4 :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = L₂ ^ 5 * L₃ ^ 2 := by ring
        _ ≤ L * L₃ ^ 2 := mul_le_mul_of_nonneg_right hL5 (sq_nonneg L₃)
    linarith
  exact hsum.trans ((mul_le_mul_of_nonneg_right hJ1_le (by positivity)).trans hprod_le)

/-- **Flagship Unconditional Strong Global Bound (explicit constants)**:
there exist `C > 0` and `T ≥ 16` such that for all `t ≥ T`,
`N(t) ≤ C * log t * (log log log t)^2 / (log log t)^3`. -/
theorem multiplicity_le_strong_global_bound :
    ∃ C > 0, ∃ T ≥ 16, ∀ t ≥ T,
      (N t : ℝ) ≤ C * (Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
        (Real.log (Real.log (t : ℝ))) ^ 3) := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  have htend : Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨25000, by norm_num, max 16 (max T₁ T₂), le_max_left _ _, fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, hL3_pos, _, hL2_large, hL_ge, _⟩ := large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  let M₂ : ℝ := L * L₃ ^ 2 / L₂ ^ 3
  let M₁ : ℝ := 160 * L * L₃ / L₂ ^ 2
  let M₀ : ℝ := 32 * L / L₂ ^ ((4 : ℝ) / 3)
  have hM₂_pos : 0 < M₂ := by positivity
  let S₃ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | (p.2 : ℝ) ≤ M₂}
  let S₂ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | M₂ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ M₁}
  let S₁ : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | M₁ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ M₀}
  have houter_sub : outerLeftSet (1 / 12) t ⊆ (S₃ ∪ S₂) ∪ S₁ := by
    intro ⟨n, m⟩ hp
    have hlh : (n, m) ∈ leftHalfSet t := outerLeftSet_subset_leftHalfSet (1 / 12) t hp
    have hm0 : (m : ℝ) ≤ M₀ := outerLeftSet_snd_le_M0 ht16 hL3 hp
    rcases le_or_gt (m : ℝ) M₂ with h1 | h1
    · exact Or.inl (Or.inl ⟨hlh, h1⟩)
    · rcases le_or_gt (m : ℝ) M₁ with h2 | h2
      · exact Or.inl (Or.inr ⟨hlh, h1.le, h2⟩)
      · exact Or.inr ⟨hlh, h2.le, hm0⟩
  have hfin3 : S₃.Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have hfin2 : S₂.Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have hfin1 : S₁.Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have houter_le : outerLeftCount (1 / 12) t ≤ S₃.ncard + S₂.ncard + S₁.ncard := by
    dsimp only [outerLeftCount]
    have h1 := Set.ncard_le_ncard houter_sub ((hfin3.union hfin2).union hfin1)
    have h2 := Set.ncard_union_le (S₃ ∪ S₂) S₁
    have h3 := Set.ncard_union_le S₃ S₂
    omega
  have hS3_le : (S₃.ncard : ℝ) ≤ M₂ := by
    have hnat : S₃.ncard ≤ Nat.floor M₂ :=
      ncard_le_of_subset_leftHalfSet_of_snd_le ht2 (fun _ hp => hp.1)
        (fun p hp => Nat.le_floor hp.2)
    exact (by exact_mod_cast hnat : (S₃.ncard : ℝ) ≤ (Nat.floor M₂ : ℝ)).trans
      (Nat.floor_le hM₂_pos.le)
  have hS2_le : (S₂.ncard : ℝ) ≤ 10241 * M₂ := stage2_sum_bound ht16 hL3
  have hS1_le : (S₁.ncard : ℝ) ≤ M₂ := stage1_sum_bound ht16 hL3
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT₁ t htT₁
  have houterR : (outerLeftCount (1 / 12) t : ℝ) ≤
      (S₃.ncard : ℝ) + (S₂.ncard : ℝ) + (S₁.ncard : ℝ) := by exact_mod_cast houter_le
  have hM2_ge6 : (6 : ℝ) ≤ M₂ := by
    dsimp only [M₂]; rw [le_div_iff₀ (by positivity)]
    have hL4 : L₂ ^ 4 ≤ L := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hL_ge
    have hL3_1 : (1 : ℝ) ≤ L₃ ^ 2 := by nlinarith only [hL3]
    have h6 : 6 * L₂ ^ 3 ≤ L := by
      have h4eq : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
      have h6le : (6 : ℝ) ≤ L₂ := by linarith
      calc 6 * L₂ ^ 3 ≤ L₂ * L₂ ^ 3 := mul_le_mul_of_nonneg_right h6le (by positivity)
        _ = L₂ ^ 4 := h4eq.symm
        _ ≤ L := hL4
    calc 6 * L₂ ^ 3 ≤ L := h6
      _ = L * 1 := (mul_one L).symm
      _ ≤ L * L₃ ^ 2 := mul_le_mul_of_nonneg_left hL3_1 hL_pos.le
  linarith

/-- **Flagship Big-O Bound**:
`N(t) = O(log t · (log log log t)² / (log log t)³)` unconditionally! -/
theorem multiplicity_isBigO_log_mul_log3_sq_div_log2_cube :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
        (Real.log (Real.log (t : ℝ))) ^ 3) := by
  obtain ⟨C, hCpos, T, hT16, hbound⟩ := multiplicity_le_strong_global_bound
  have htend : Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (1 : ℝ))
  refine IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max T T₂, fun t ht => ?_⟩)
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htT2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
  have hL3 : (1 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) := hT₂ t htT2
  have ht16 : 16 ≤ t := le_trans hT16 htT
  have hL_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < Real.log (Real.log (t : ℝ)) := by
    have ht4 : Real.exp 2 < (t : ℝ) := by
      have h2 : Real.exp 2 < 9 := by
        have h := Real.exp_one_lt_three
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
      linarith
    have hL_gt2 : 2 < Real.log (t : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; exact ht4
    exact Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound t htT

/-- Corollary: unconditionally recovers (and strictly beats) Kane (2004)'s bound
`N(t) = O(log t · log log log t / (log log t)²)`. -/
theorem multiplicity_isBigO_kane2004 :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
        (Real.log (Real.log (t : ℝ))) ^ 2) := by
  refine multiplicity_isBigO_log_mul_log3_sq_div_log2_cube.trans ?_
  have htend : Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (1 : ℝ))
  refine IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨max 16 T, fun t ht => ?_⟩)
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have hL3 : (1 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    hT t (le_trans (le_max_right _ _) ht)
  set L : ℝ := Real.log (t : ℝ)
  set L₂ : ℝ := Real.log L
  set L₃ : ℝ := Real.log L₂
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < L₂ := by
    have ht4 : Real.exp 2 < (t : ℝ) := by
      have h2 : Real.exp 2 < 9 := by
        have h := Real.exp_one_lt_three
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
      linarith
    have hL_gt2 : 2 < L := by dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; exact ht4
    exact Real.log_pos (by linarith)
  have hL3_le_L2 : L₃ ≤ L₂ := by
    have := Real.log_le_sub_one_of_pos hL2_pos
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : L * L₃ ^ 2 * L₂ ^ 2 = (L * L₃ * L₂ ^ 2) * L₃ := by ring
  have h2 : L * L₃ * L₂ ^ 3 = (L * L₃ * L₂ ^ 2) * L₂ := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hL3_le_L2 (by positivity)

/-- Corollary: unconditionally doubles MRSTT's exponent `3/2` to `3`:
for every `δ > 0`, `N(t) = O(log t / (log log t)^(3 - δ))`. -/
theorem multiplicity_isBigO_log_div_loglog_three_sub (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (3 - δ)) := by
  refine multiplicity_isBigO_log_mul_log3_sq_div_log2_cube.trans ?_
  have htend : Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (3 : ℝ))
  let C : ℝ := (2 / δ) ^ 2
  refine IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max 16 T, fun t ht => ?_⟩)
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have hL2 : (3 : ℝ) ≤ Real.log (Real.log (t : ℝ)) := hT t (le_trans (le_max_right _ _) ht)
  set L : ℝ := Real.log (t : ℝ)
  set L₂ : ℝ := Real.log L
  set L₃ : ℝ := Real.log L₂
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < L₂ := by linarith
  have hL3_nn : 0 ≤ L₃ := Real.log_nonneg (by linarith)
  have hlog_bd : L₃ ≤ (2 / δ) * L₂ ^ (δ / 2) := by
    have h := Real.log_le_rpow_div hL2_pos.le (by positivity : 0 < δ / 2)
    have hEq : L₂ ^ (δ / 2) / (δ / 2) = (2 / δ) * L₂ ^ (δ / 2) := by
      field_simp [hδ.ne']
    linarith
  have hsq : L₃ ^ 2 ≤ C * L₂ ^ δ := by
    have h1 := pow_le_pow_left₀ hL3_nn hlog_bd 2
    have h2 : ((2 / δ) * L₂ ^ (δ / 2)) ^ 2 = C * L₂ ^ δ := by
      dsimp only [C]
      rw [mul_pow, ← Real.rpow_natCast (L₂ ^ (δ / 2)), ← Real.rpow_mul hL2_pos.le]
      congr 2; push_cast; ring
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow3 : L₂ ^ (3 : ℕ) = L₂ ^ (3 - δ) * L₂ ^ δ := by
    rw [← Real.rpow_add hL2_pos]
    have : (3 - δ) + δ = ((3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  calc L * L₃ ^ 2 / L₂ ^ 3
      ≤ L * (C * L₂ ^ δ) / L₂ ^ 3 := by gcongr
    _ = C * (L / L₂ ^ (3 - δ)) := by
        rw [hpow3]
        field_simp [(Real.rpow_pos_of_pos hL2_pos _).ne']

end SingmastersConjecture.Outer
