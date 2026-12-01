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
# Unconditional Global Multiplicity Bound `O(log t · (log₃ t)² / (log₂ t)³)`

Proves `N(t) = O(log t · (log₃ t)² / (log₂ t)³)` (and corollaries) via a `k`-th
divided-difference MVT, Vandermonde and factorial integer-point bounds on dyadic blocks,
and the derivative bounds from `ComplexCurve`.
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
      (xs : Fin (k + 1) → ℝ), StrictMono xs → (∀ i, xs i ∈ Set.Icc a b) → (∀ i, g (xs i) = 0) →
      (∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x) →
      ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last k)), iteratedDeriv k g ξ = 0
  | 0, _, _, _, _, _, _, xs, _, _, hzeros, _ =>
    ⟨xs 0, ⟨le_rfl, le_rfl⟩, by simpa [iteratedDeriv_zero] using hzeros 0⟩
  | k + 1, g, a, b, U, hU, hsub, xs, hxs, hmem, hzeros, hdiff => by
    have hstep : ∀ i : Fin (k + 1), ∃ y ∈ Set.Ioo (xs i.castSucc) (xs i.succ), deriv g y = 0 :=
      fun i => exists_deriv_eq_zero (hxs (Fin.castSucc_lt_succ (i := i))) (fun x hx => by
        have hd := hdiff 0 (by omega) x (hsub ⟨(hmem i.castSucc).1.trans hx.1,
          hx.2.trans (hmem i.succ).2⟩)
        rw [iteratedDeriv_zero] at hd; exact hd.continuousAt.continuousWithinAt)
        ((hzeros i.castSucc).trans (hzeros i.succ).symm)
    choose ys hys_mem hys_zero using hstep
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros k hU hsub ys
      (fun _ _ hij => (hys_mem _).2.trans ((hxs.monotone hij).trans_lt (hys_mem _).1))
      (fun i => ⟨(hmem _).1.trans (hys_mem i).1.le, (hys_mem i).2.le.trans (hmem _).2⟩)
      hys_zero fun j _ x hx => by simpa [← iteratedDeriv_succ'] using hdiff (j + 1) (by omega) x hx
    exact ⟨ξ, ⟨(hys_mem 0).1.le.trans hξ_mem.1,
      hξ_mem.2.trans (by simpa [Fin.succ_last] using (hys_mem (Fin.last k)).2.le)⟩,
      by rwa [iteratedDeriv_succ']⟩

open Classical in private lemma iteratedDeriv_linear_prod {ι : Type*} (c : ι → ℝ) :
    ∀ s : Finset ι, ContDiff ℝ ⊤ (fun x : ℝ => ∏ j ∈ s, (x - c j)) ∧
      (∀ n : ℕ, s.card < n → ∀ x : ℝ,
        iteratedDeriv n (fun u : ℝ => ∏ j ∈ s, (u - c j)) x = 0) ∧
      (∀ x : ℝ, iteratedDeriv s.card (fun u : ℝ => ∏ j ∈ s, (u - c j)) x =
        (s.card.factorial : ℝ)) := by
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using contDiff_const (c := (1 : ℝ)), fun n hn _ => by
      simp only [Finset.card_empty] at hn; simp [iteratedDeriv_const, show n ≠ 0 by omega],
      fun _ => by simp⟩
  | insert a s ha ih =>
    obtain ⟨hcdQ, hgtQ, heqQ⟩ := ih
    let L : ℝ → ℝ := fun u => u - c a; let Q : ℝ → ℝ := fun u => ∏ j ∈ s, (u - c j)
    have hcdL : ContDiff ℝ ⊤ L := contDiff_id.sub contDiff_const
    have hfun : (fun u : ℝ => ∏ j ∈ insert a s, (u - c j)) = L * Q := by
      ext u; simp [L, Q, Finset.prod_insert ha]
    have hdL : deriv L = fun _ => (1 : ℝ) := funext fun u => ((hasDerivAt_id u).sub_const _).deriv
    have hmul_form : ∀ (m : ℕ) (x : ℝ), iteratedDeriv (m + 1) (L * Q) x =
        L x * iteratedDeriv (m + 1) Q x + ((m + 1 : ℕ) : ℝ) * iteratedDeriv m Q x := fun m x => by
      rw [iteratedDeriv_mul (hcdL.of_le le_top).contDiffAt (hcdQ.of_le le_top).contDiffAt,
        Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero (fun r _ => by
          rw [iteratedDeriv_succ', hdL, iteratedDeriv_const, if_neg (by omega)]; ring), zero_add]
      simp [Q, iteratedDeriv_zero, iteratedDeriv_one, hdL, Nat.choose_one_right]; ring
    refine ⟨hfun ▸ hcdL.mul hcdQ, fun n hn x => ?_, fun x => ?_⟩
    · rw [Finset.card_insert_of_notMem ha] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hfun, hmul_form, hgtQ (m + 1) (by omega) x, hgtQ m (by omega) x]; ring
    · rw [Finset.card_insert_of_notMem ha, hfun, hmul_form, hgtQ (s.card + 1) (by omega) x,
        heqQ x, Nat.factorial_succ]; push_cast; ring

open Classical in private lemma iteratedDeriv_finset_sum_contDiff {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ⊤ (F i)) : ∀ k : ℕ, ∀ x : ℝ,
      iteratedDeriv k (fun u => ∑ i ∈ s, F i u) x = ∑ i ∈ s, iteratedDeriv k (F i) x := by
  induction s using Finset.induction_on with
  | empty => intro k _; rcases k with _ | k <;> simp
  | insert a s ha ih =>
    intro k x
    have hF' : ∀ i ∈ s, ContDiff ℝ ⊤ (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun u => ∑ i ∈ insert a s, F i u) = F a + (fun u => ∑ i ∈ s, F i u) by
        ext u; simp [Finset.sum_insert ha],
      iteratedDeriv_add ((hF a (Finset.mem_insert_self a s)).of_le le_top).contDiffAt
        ((ContDiff.sum hF').of_le le_top).contDiffAt, Finset.sum_insert ha, ih hF' k x]

private lemma contDiff_iteratedDeriv_top {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) :
    ∀ j : ℕ, ContDiff ℝ ⊤ (iteratedDeriv j P)
  | 0 => by simp [hP]
  | j + 1 => by
    rw [iteratedDeriv_succ]; exact ((contDiff_iteratedDeriv_top hP j).of_le le_top).deriv'

private lemma iteratedDeriv_sub_eq_on_open {f P : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hP : ContDiff ℝ ⊤ P) {k : ℕ}
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    ∀ j ≤ k, ∀ x ∈ U,
      iteratedDeriv j (fun u => f u - P u) x = iteratedDeriv j f x - iteratedDeriv j P x
  | 0, _, _, _ => by simp
  | j + 1, hjk, x, hx => by
    have hev : iteratedDeriv j (fun u => f u - P u) =ᶠ[𝓝 x]
        fun u => iteratedDeriv j f u - iteratedDeriv j P u :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun u hu =>
        iteratedDeriv_sub_eq_on_open hU hP hdiff j (by omega) u hu
    have hdP : HasDerivAt (iteratedDeriv j P) (iteratedDeriv (j + 1) P x) x := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_top hP j).differentiable (by simp) x).hasDerivAt
    rw [iteratedDeriv_succ]
    exact (((hdiff j (by omega) x hx).fun_sub hdP).congr_of_eventuallyEq hev).deriv

/-- **Divided-Difference Mean Value Theorem**: for `k + 1` strictly increasing nodes in
`[a, b] ⊆ U`, `divDiff f xs = iteratedDeriv k f ξ / k!` for some `ξ ∈ [xs 0, xs (Fin.last k)]`. -/
theorem divDiff_eq_iteratedDeriv_div_factorial {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U) (xs : Fin (k + 1) → ℝ) (hxs : StrictMono xs)
    (hmem : ∀ i, xs i ∈ Set.Icc a b)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    ∃ ξ ∈ Set.Icc (xs 0) (xs (Fin.last k)),
      divDiff f xs = iteratedDeriv k f ξ / (k.factorial : ℝ) := by
  let denom : Fin (k + 1) → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (xs i - xs j)
  let term : Fin (k + 1) → ℝ → ℝ := fun i u =>
    (f (xs i) / denom i) * ∏ j ∈ Finset.univ.erase i, (u - xs j)
  let P : ℝ → ℝ := fun u => ∑ i : Fin (k + 1), term i u
  have hterm_cd : ∀ i, ContDiff ℝ ⊤ (term i) :=
    fun i => contDiff_const.mul (iteratedDeriv_linear_prod xs (Finset.univ.erase i)).1
  have hP_cd : ContDiff ℝ ⊤ P := ContDiff.sum fun i _ => hterm_cd i
  have hP_val : ∀ m : Fin (k + 1), P (xs m) = f (xs m) := fun m => by
    dsimp only [P]; rw [Finset.sum_eq_single m]
    · exact div_mul_cancel₀ (f (xs m)) (Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hxs.injective h.symm))
    · intro i _ him; have h0 : ∏ j ∈ Finset.univ.erase i, (xs m - xs j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩) (sub_self _)
      simp [term, h0]
    · simp
  have hP_deriv : ∀ x : ℝ, iteratedDeriv k P x = (k.factorial : ℝ) * divDiff f xs := fun x => by
    dsimp only [P]
    rw [iteratedDeriv_finset_sum_contDiff Finset.univ term (fun i _ => hterm_cd i) k x]
    have htd : ∀ i, iteratedDeriv k (term i) x = (k.factorial : ℝ) * (f (xs i) / denom i) :=
      fun i => by
        have hd := (iteratedDeriv_linear_prod xs (Finset.univ.erase i)).2.2 x
        simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel] at hd
        dsimp only [term]; rw [iteratedDeriv_const_mul_field, hd]; ring
    simp_rw [htd, ← Finset.mul_sum]; rfl
  let g : ℝ → ℝ := fun u => f u - P u
  have hg_diff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x :=
    fun j hj x hx => by
      have hev : iteratedDeriv j g =ᶠ[𝓝 x] fun u => iteratedDeriv j f u - iteratedDeriv j P u :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun u hu =>
          iteratedDeriv_sub_eq_on_open hU hP_cd hdiff j (by omega) u hu
      have hdP : HasDerivAt (iteratedDeriv j P) (iteratedDeriv (j + 1) P x) x := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_top hP_cd j).differentiable (by simp) x).hasDerivAt
      rw [iteratedDeriv_sub_eq_on_open hU hP_cd hdiff (j + 1) (by omega) x hx]
      exact ((hdiff j hj x hx).fun_sub hdP).congr_of_eventuallyEq hev
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_iteratedDeriv_eq_zero_of_zeros k hU hsub xs
    hxs hmem (fun i => by simp [g, hP_val i]) hg_diff
  have hg_eq := iteratedDeriv_sub_eq_on_open hU hP_cd hdiff k le_rfl ξ
    (hsub ⟨(hmem 0).1.trans hξ_mem.1, hξ_mem.2.trans (hmem (Fin.last k)).2⟩)
  rw [show iteratedDeriv k g ξ = 0 from hξ_zero, hP_deriv ξ] at hg_eq
  exact ⟨ξ, hξ_mem, by rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]; linarith⟩

/-! ## Section 2: Vandermonde and Factorial Integer-Point Counting Lemmas -/

private lemma card_lt_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m * (m - 1) / 2 := by
  have hfib : ∀ j : Fin m,
      (Finset.univ.filter (fun i : Fin m => i < j)).card = (j : ℕ) := fun j => by
    rw [← Finset.card_range (j : ℕ)]
    exact Finset.card_bij (fun i _ => (i : ℕ)) (fun _ h => Finset.mem_range.mpr
        (Finset.mem_filter.mp h).2) (fun _ _ _ _ => Fin.ext)
      (fun r hr => ⟨⟨r, (Finset.mem_range.mp hr).trans j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
  rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range (fun r : ℕ => r)]
  simp_rw [← hfib]; rw [← Finset.card_sigma]
  exact Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) (fun _ h => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩)
    (fun _ _ _ _ h => Prod.ext (by simpa using congr_arg Sigma.snd h) (congr_arg Sigma.fst h))
    (fun ⟨j, i⟩ h => ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩)

private lemma finset_prod_Icc_one_eq_factorial : ∀ N : ℕ, ∏ x ∈ Finset.Icc 1 N, x = N.factorial
  | 0 => by simp
  | N + 1 => by
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext x; simp; omega,
      Finset.prod_insert (by simp), finset_prod_Icc_one_eq_factorial N, Nat.factorial_succ]

private lemma erase_split_lt_gt {n : ℕ} (i : Fin n) :
    let L : Finset (Fin n) := Finset.univ.filter (fun j => j < i)
    let R : Finset (Fin n) := Finset.univ.filter (fun j => i < j)
    Disjoint L R ∧ Finset.univ.erase i = L ∪ R :=
  ⟨Finset.disjoint_left.mpr fun _ h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2,
   by ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
     Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt⟩

private lemma pos_int_prod_dvd_factorial {ι : Type*} (S : Finset ι) (d : ι → ℤ) (w : ℕ)
    (hinj : Set.InjOn d (S : Set ι)) (hpos : ∀ j ∈ S, 0 < d j) (hle : ∀ j ∈ S, d j ≤ w) :
    ∏ j ∈ S, (d j).toNat ∣ w.factorial := by
  have heq : ∏ j ∈ S, (d j).toNat = ∏ x ∈ S.image (fun j => (d j).toNat), x :=
    (Finset.prod_image (f := id) fun j₁ h₁ j₂ h₂ h => hinj h₁ h₂ (by
      have := hpos j₁ h₁; have := hpos j₂ h₂
      have h' : ((d j₁).toNat : ℤ) = (d j₂).toNat := (by exact_mod_cast h); omega)).symm
  rw [heq, ← finset_prod_Icc_one_eq_factorial w]
  exact Finset.prod_dvd_prod_of_subset _ _ id fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; have := hpos j hj; have := hle j hj
    exact Finset.mem_Icc.mpr (by omega)

private lemma ncard_int_points_le_of_mul_divDiff_int {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B)
    (hdenom : ∀ (ms : Fin (k + 1) → ℤ), StrictMono ms →
      (∀ i, a ≤ (ms i : ℝ) ∧ (ms i : ℝ) ≤ b) → ∃ M : ℤ, 0 < M ∧
        (∀ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, (ms i - ms j)) ∣ M) ∧
        (M : ℝ) * B / (k.factorial : ℝ) < 1)
    {S : Set ℤ} (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) : S.ncard ≤ k := by
  by_contra hgt; push Not at hgt; let s : Finset ℤ := hSfin.toFinset
  have hscard : k + 1 ≤ s.card := by rw [← Set.ncard_coe_finset s]; simpa [s] using hgt
  let ms : Fin (k + 1) → ℤ := fun i => s.orderEmbOfFin rfl (Fin.castLE hscard i)
  have hms_mono : StrictMono ms := fun _ _ hij => (s.orderEmbOfFin rfl).strictMono hij
  have hms_Icc : ∀ i, a ≤ (ms i : ℝ) ∧ (ms i : ℝ) ≤ b := fun i =>
    let h := hS _ (hSfin.mem_toFinset.mp (s.orderEmbOfFin_mem rfl _)); ⟨h.1, h.2.1⟩
  choose ns hns using fun i => (hS _ (hSfin.mem_toFinset.mp (s.orderEmbOfFin_mem rfl _))).2.2
  obtain ⟨M, hMpos, hMdvd, hMlt⟩ := hdenom ms hms_mono hms_Icc
  let xs : Fin (k + 1) → ℝ := fun i => (ms i : ℝ)
  obtain ⟨ξ, hξ_mem, hdiv_eq⟩ := divDiff_eq_iteratedDeriv_div_factorial hU hsub xs
    (fun _ _ hij => Int.cast_lt.mpr (hms_mono hij)) hms_Icc hdiff
  have hξ_Icc : ξ ∈ Set.Icc a b :=
    ⟨(hms_Icc 0).1.trans hξ_mem.1, hξ_mem.2.trans (hms_Icc (Fin.last k)).2⟩
  choose qs hqs using hMdvd; let Z : ℤ := ∑ i : Fin (k + 1), ns i * qs i
  have hZ_eq : (Z : ℝ) = (M : ℝ) * divDiff f xs := by
    dsimp only [Z, divDiff]; rw [Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : (∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun j hj => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hms_mono.injective h.symm)
    have hMcast : (M : ℝ) = ((∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) : ℝ) * qs i := by
      exact_mod_cast hqs i
    rw [show ∏ j ∈ Finset.univ.erase i, (xs i - xs j) =
        ((∏ j ∈ Finset.univ.erase i, (ms i - ms j) : ℤ) : ℝ) by rw [Int.cast_prod]; simp [xs],
      hMcast, hns i]; field_simp [Int.cast_ne_zero.mpr hne]
  have hZ_ne0 : Z ≠ 0 := fun h0 => div_ne_zero (hne0 ξ hξ_Icc)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) <| by
      rw [← hdiv_eq]; exact (mul_eq_zero.mp (by rw [← hZ_eq, h0]; simp)).resolve_left
        (Int.cast_ne_zero.mpr hMpos.ne')
  have hZ_abs_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZ_ne0
  have hZ_abs_lt1 : |(Z : ℝ)| < 1 := by
    rw [hZ_eq, hdiv_eq, abs_mul, abs_of_pos (Int.cast_pos.mpr hMpos), abs_div,
      Nat.abs_cast k.factorial, ← mul_div_assoc]
    have : (0 : ℝ) ≤ M := by exact_mod_cast hMpos.le
    exact lt_of_le_of_lt (by gcongr; exact hB ξ hξ_Icc) hMlt
  linarith

/-- **Stage 1 Integer-Point Bound (Vandermonde denominator)**:
if `0 < |f^{(k)}| ≤ B` on `[a, b]` and `(b - a)^(k(k+1)/2) * B / k! < 1`, then `f` takes integer
values at most `k` times among integers in `[a, b]`. -/
theorem ncard_int_points_le_of_vandermonde {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B) (hB_nn : 0 ≤ B)
    (hsmall : (b - a) ^ (k * (k + 1) / 2) * B / (k.factorial : ℝ) < 1) {S : Set ℤ}
    (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) : S.ncard ≤ k := by
  refine ncard_int_points_le_of_mul_divDiff_int hU hsub hdiff hne0 hB
    (fun ms hms hms_Icc => ?_) hSfin hS
  let pairs := Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2)
  let V : ℤ := ∏ p ∈ pairs, (ms p.2 - ms p.1)
  refine ⟨V, Finset.prod_pos fun p hp => sub_pos.mpr (hms (Finset.mem_filter.mp hp).2),
    fun i => ?_, ?_⟩
  · obtain ⟨hdisj, hunion⟩ := erase_split_lt_gt i
    set L := Finset.univ.filter (fun j => j < i); set R := Finset.univ.filter (fun j => i < j)
    let Si := L.image (fun j => (j, i)) ∪ R.image (fun j => (i, j))
    have hSi_sub : Si ⊆ pairs := fun p hp => by
      simp only [Si, pairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, L, R] at hp ⊢
      rcases hp with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> assumption
    have hSi_disj : Disjoint (L.image (fun j => (j, i))) (R.image (fun j => (i, j))) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, L, R] at h1 h2
        rcases h1 with ⟨j₁, hj₁, rfl⟩; rcases h2 with ⟨j₂, _, heq⟩
        have h1 : i = j₁ := congr_arg Prod.fst heq; subst h1; exact lt_irrefl _ hj₁
    have hprod_Si : ∏ p ∈ Si, (ms p.2 - ms p.1) =
        (-1 : ℤ) ^ R.card * ∏ j ∈ Finset.univ.erase i, (ms i - ms j) := by
      rw [hunion, Finset.prod_union hdisj, Finset.prod_union hSi_disj,
        Finset.prod_image (fun _ _ _ _ h => congr_arg Prod.fst h),
        Finset.prod_image (fun _ _ _ _ h => congr_arg Prod.snd h),
        Finset.prod_congr rfl (fun j _ => show ms j - ms i = (-1 : ℤ) * (ms i - ms j) by ring),
        Finset.prod_mul_distrib, Finset.prod_const]; ring
    exact (dvd_mul_left _ _).trans (hprod_Si ▸ Finset.prod_dvd_prod_of_subset Si pairs _ hSi_sub)
  · have hV_le : (V : ℝ) ≤ (b - a) ^ (k * (k + 1) / 2) := by
      have hcard : pairs.card = k * (k + 1) / 2 := by
        simpa [pairs, Nat.mul_comm] using card_lt_pairs (k + 1)
      rw [show (V : ℝ) = ∏ p ∈ pairs, ((ms p.2 : ℝ) - ms p.1) by dsimp [V]; push_cast; rfl,
        ← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp => sub_nonneg.mpr (Int.cast_le.mpr
        (hms (Finset.mem_filter.mp hp).2).le))
        (fun p _ => by linarith [(hms_Icc p.2).2, (hms_Icc p.1).1])
    exact lt_of_le_of_lt (by gcongr) hsmall

/-- **Stage 2 Integer-Point Bound (Factorial `D!` denominator)**:
if `b - a ≤ D`, `0 < |f^{(k)}| ≤ B` on `[a, b]`, and `D! * B / k! < 1`, then `f` takes integer
values at most `k` times among integers in `[a, b]`. -/
theorem ncard_int_points_le_of_factorial {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} {k D : ℕ}
    {B : ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    (hdiff : ∀ j < k, ∀ x ∈ U, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hne0 : ∀ x ∈ Set.Icc a b, iteratedDeriv k f x ≠ 0)
    (hB : ∀ x ∈ Set.Icc a b, |iteratedDeriv k f x| ≤ B) (hlen : b - a ≤ (D : ℝ))
    (hsmall : (D.factorial : ℝ) * B / (k.factorial : ℝ) < 1) {S : Set ℤ} (hSfin : S.Finite)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, f (m : ℝ) = (n : ℝ)) : S.ncard ≤ k := by
  refine ncard_int_points_le_of_mul_divDiff_int hU hsub hdiff hne0 hB (fun ms hms hms_Icc =>
    ⟨(D.factorial : ℤ), Int.natCast_pos.mpr (Nat.factorial_pos D),
      fun i => ?_, by simpa using hsmall⟩) hSfin hS
  obtain ⟨hdisj, hunion⟩ := erase_split_lt_gt i
  set L := Finset.univ.filter (fun j => j < i); set R := Finset.univ.filter (fun j => i < j)
  let u : ℕ := (ms i - ms 0).toNat; let v : ℕ := (ms (Fin.last k) - ms i).toNat
  have hu_eq : (u : ℤ) = ms i - ms 0 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hms.monotone (Fin.zero_le i)))
  have hv_eq : (v : ℤ) = ms (Fin.last k) - ms i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hms.monotone (Fin.le_last i)))
  have huv_le : u + v ≤ D := by
    have : ((u + v : ℕ) : ℝ) = ms (Fin.last k) - ms 0 := by
      exact_mod_cast (show ((u + v : ℕ) : ℤ) = ms (Fin.last k) - ms 0 by push_cast; linarith)
    exact_mod_cast (by linarith [(hms_Icc (Fin.last k)).2, (hms_Icc 0).1] : ((u + v : ℕ) : ℝ) ≤ D)
  have hdvdZ : (((∏ j ∈ L, (ms i - ms j).toNat) * (∏ j ∈ R, (ms j - ms i).toNat) : ℕ) : ℤ) ∣
      (D.factorial : ℤ) := Int.ofNat_dvd.mpr ((mul_dvd_mul
    (pos_int_prod_dvd_factorial L (fun j => ms i - ms j) u
      (fun _ _ _ _ h => hms.injective (sub_right_inj.mp h))
      (fun j hj => sub_pos.mpr (hms (Finset.mem_filter.mp hj).2))
      (fun j _ => by have := hms.monotone (Fin.zero_le j); omega))
    (pos_int_prod_dvd_factorial R (fun j => ms j - ms i) v
      (fun _ _ _ _ h => hms.injective (sub_left_inj.mp h))
      (fun j hj => sub_pos.mpr (hms (Finset.mem_filter.mp hj).2))
      (fun j _ => by have := hms.monotone (Fin.le_last j); omega))).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add u v).trans
      (Nat.factorial_dvd_factorial huv_le)))
  have hcastL : ((∏ j ∈ L, (ms i - ms j).toNat : ℕ) : ℤ) = ∏ j ∈ L, (ms i - ms j) := by
    push_cast; exact Finset.prod_congr rfl fun j hj =>
      Int.toNat_of_nonneg (sub_nonneg.mpr (hms (Finset.mem_filter.mp hj).2).le)
  have hcastR : ((∏ j ∈ R, (ms j - ms i).toNat : ℕ) : ℤ) =
      (-1 : ℤ) ^ R.card * ∏ j ∈ R, (ms i - ms j) := by
    push_cast; rw [Finset.prod_congr rfl fun j hj =>
      show ((ms j - ms i).toNat : ℤ) = (-1 : ℤ) * (ms i - ms j) by
        have := hms (Finset.mem_filter.mp hj).2; rw [Int.toNat_of_nonneg (by omega)]; ring,
      Finset.prod_mul_distrib, Finset.prod_const]
  rw [Nat.cast_mul, hcastL, hcastR, show (∏ j ∈ L, (ms i - ms j)) * ((-1 : ℤ) ^ R.card *
    ∏ j ∈ R, (ms i - ms j)) = (-1 : ℤ) ^ R.card * ∏ j ∈ Finset.univ.erase i, (ms i - ms j) by
      rw [hunion, Finset.prod_union hdisj]; ring] at hdvdZ
  exact (dvd_mul_left _ _).trans hdvdZ

private lemma ncard_biUnion_range_le {α : Type*} (f : ℕ → Set α) :
    ∀ n : ℕ, (⋃ j ∈ Finset.range n, f j).ncard ≤ ∑ j ∈ Finset.range n, (f j).ncard
  | 0 => by simp
  | n + 1 => by
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_biUnion_range_le f n) _)

private lemma ncard_le_of_subinterval_cover {M step : ℝ} {k : ℕ} {S : Set ℤ} (hM : 0 < M)
    (hstep : 0 < step) (hSfin : S.Finite) (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hsub : ∀ a b : ℝ, M ≤ a → b ≤ 2 * M → b - a ≤ step →
      (S ∩ {m : ℤ | a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b}).ncard ≤ k) :
    (S.ncard : ℝ) ≤ (M / step + 1) * (k : ℝ) := by
  let q : ℕ := Nat.floor (M / step) + 1
  have hq_le : (q : ℝ) ≤ M / step + 1 := by
    dsimp [q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ M / step)]
  have hM_lt : M < (q : ℝ) * step :=
    (div_lt_iff₀ hstep).mp (by dsimp [q]; push_cast; exact Nat.lt_floor_add_one (M / step))
  let piece : ℕ → Set ℤ := fun j => S ∩ {m : ℤ | M + (j : ℝ) * step ≤ (m : ℝ) ∧
    (m : ℝ) ≤ min (2 * M) (M + ((j + 1 : ℕ) : ℝ) * step)}
  have hcover : S ⊆ ⋃ j ∈ Finset.range q, piece j := fun m hm => by
    obtain ⟨hm1, hm2⟩ := hS m hm; let j : ℕ := Nat.floor (((m : ℝ) - M) / step)
    have hfl : (j : ℝ) ≤ ((m : ℝ) - M) / step := Nat.floor_le (by positivity)
    have hlt : (j : ℝ) < q := lt_of_le_of_lt hfl ((div_lt_iff₀ hstep).mpr (by linarith))
    have hj_lt : j < q := by exact_mod_cast hlt
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hm,
      by linarith [(le_div_iff₀ hstep).mp hfl], le_min hm2 ?_⟩
    have : ((m : ℝ) - M) / step < ((j + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hstep).mp this]
  have hpiece_card : ∀ j ∈ Finset.range q, (piece j).ncard ≤ k := fun j _ =>
    hsub _ _ (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (min_le_left _ _) (by
      have h1 : min (2 * M) (M + ((j + 1 : ℕ) : ℝ) * step) ≤ M + ((j + 1 : ℕ) : ℝ) * step :=
        min_le_right _ _
      push_cast at h1 ⊢; linarith)
  have hcard_le : S.ncard ≤ q * k := by
    have hfinU : (⋃ j ∈ Finset.range q, piece j).Finite :=
      (Finset.finite_toSet _).biUnion fun _ _ => hSfin.subset Set.inter_subset_left
    simpa [Finset.sum_const, smul_eq_mul] using ((Set.ncard_le_ncard hcover hfinU).trans
      (ncard_biUnion_range_le piece q)).trans (Finset.sum_le_sum hpiece_card)
  exact (by exact_mod_cast hcard_le : (S.ncard : ℝ) ≤ (q : ℝ) * k).trans
    (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg k))

/-! ## Section 3: Asymptotic Helpers, Dyadic Counting, and Flagship Global Bounds -/

private lemma pow_le_exp_of_large {x : ℝ} (hx : 10 ^ 8 ≤ x) : x ^ 10 ≤ Real.exp x := by
  have hfac : ((11 : ℕ).factorial : ℝ) ≤ x := by
    have : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
    linarith
  have h2 : x ^ 10 ≤ x ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos 11)), pow_succ]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg (by linarith) 10)
  exact h2.trans (Real.pow_div_factorial_le_exp x (by linarith) 11)

private lemma log_pos_of_ge_16 {t : ℕ} (ht16 : 16 ≤ t) :
    0 < Real.log (t : ℝ) ∧ 0 < Real.log (Real.log (t : ℝ)) := by
  have hL : 2 < Real.log (t : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h1 := Real.exp_one_lt_three; have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht16
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  exact ⟨by linarith, Real.log_pos (by linarith)⟩

private lemma tendsto_log3_atTop :
    Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma log_le_of_le_two_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (h : a ≤ (2 : ℝ) ^ n) :
    Real.log a ≤ (n : ℝ) := by
  have hexp : a ≤ Real.exp n := h.trans ((pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) n).trans
    (by rw [← Real.exp_nat_mul, mul_one]))
  simpa using Real.log_le_log ha hexp

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
  simpa using Real.log_le_log (Real.exp_pos _) h2

private lemma le_rpow_div_three {A x : ℝ} {p : ℕ} (_hA : 0 ≤ A) (hx : 0 ≤ x)
    (h : A ^ 3 ≤ x ^ p) : A ≤ x ^ ((p : ℝ) / 3) := by
  by_contra hlt; push Not at hlt
  have h3 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx _) (by norm_num : 3 ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((p : ℝ) / 3) * (3 : ℕ) = ((p : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h3
  linarith

private lemma large_t_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ); let L₂ := Real.log L; let L₃ := Real.log L₂
    0 < L ∧ 0 < L₂ ∧ 0 < L₃ ∧ L₃ ^ 10 ≤ L₂ ∧ (10 ^ 8 : ℝ) ≤ L₂ ∧ L₂ ^ 10 ≤ L ∧
    L₃ ^ 2 ≤ L₂ ∧ 200 * L₂ ^ 3 ≤ L := by
  intro L L₂ L₃; obtain ⟨hL_pos, hL2_pos⟩ := log_pos_of_ge_16 ht16
  have hL2_ge : L₃ ^ 10 ≤ L₂ := by
    have h := pow_le_exp_of_large hL3; rwa [Real.exp_log hL2_pos] at h
  have hL2_large : (10 ^ 8 : ℝ) ≤ L₂ := (hL3.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ L₃) (by norm_num : 1 ≤ 10))).trans hL2_ge
  have hL_ge : L₂ ^ 10 ≤ L := by
    have h := pow_le_exp_of_large hL2_large; rwa [Real.exp_log hL_pos] at h
  have h200 : 200 * L₂ ^ 3 ≤ L := by
    have h7 : (200 : ℝ) ≤ L₂ ^ 7 := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ L₂) (by norm_num : 1 ≤ 7)
      rw [pow_one] at this; linarith
    exact (mul_le_mul_of_nonneg_right h7 (by positivity)).trans
      (by linarith [show L₂ ^ 10 = L₂ ^ 7 * L₂ ^ 3 by ring])
  exact ⟨hL_pos, hL2_pos, by linarith, hL2_ge, hL2_large, hL_ge,
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hL2_ge, h200⟩

private lemma outerLeftSet_snd_le_M0 {t n m : ℕ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hp : (n, m) ∈ outerLeftSet (1 / 12) t) :
    (m : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) := by
  obtain ⟨hL_pos, hL2_pos, _, _, _, _, hL3_sq, _⟩ := large_t_log_facts ht16 hL3
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  obtain ⟨hch, _, hm_lt, h2m⟩ := hp; have ht2 : 2 ≤ t := (by omega); have hmn : m ≤ n := (by omega)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_contra hgt; push Not at hgt
  have hlogm_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log m := by
    have h1 := Real.log_le_log (by positivity) hgt.le
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hL_pos.ne',
      Real.log_rpow hL2_pos] at h1
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32)]
  have hlog_div : Real.log ((n : ℝ) / m) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
    have hpow : ((n : ℝ) / m) ^ m ≤ t := by simpa [hch] using div_pow_le_choose hmn
    have hle1 : Real.log ((n : ℝ) / m) ≤ L / m := (le_div_iff₀ hmpos).mpr (by
      have h := Real.log_le_log (by positivity) hpow; rw [Real.log_pow] at h; linarith)
    refine hle1.trans ((div_le_div_iff₀ hmpos (by norm_num)).mpr ?_)
    linarith [(div_lt_iff₀ (by positivity : 0 < L₂ ^ ((4 : ℝ) / 3))).mp hgt]
  have hlogm_le : Real.log m ≤ L₂ + 1 := by
    have hm2L : (m : ℝ) ≤ 2 * L := (le_log_div_log_two_of_choose_eq ht2 hch h2m).trans
      (by rw [div_le_iff₀ (by linarith [half_le_log_two])]; nlinarith [half_le_log_two])
    have hlog := Real.log_le_log hmpos hm2L
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at hlog; linarith [log_two_le_one]
  have hlogn_le : Real.log n ≤ L₂ ^ ((4 : ℝ) / 3) / 16 := by
    have hsplit : Real.log n = Real.log m + Real.log ((n : ℝ) / m) := by
      rw [Real.log_div hnpos.ne' hmpos.ne']; ring
    have hpow_le : 32 * (L₂ + 1) ≤ L₂ ^ ((4 : ℝ) / 3) := le_rpow_div_three (by positivity)
      hL2_pos.le (by
        have h4 : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
        nlinarith [sq_nonneg L₂, pow_pos hL2_pos 3])
    linarith
  have hlogm_lt : Real.log m < Real.log n ^ ((3 : ℝ) / 4) := by
    have h := Real.log_lt_log hmpos hm_lt
    rwa [Real.log_exp, show (2 : ℝ) / 3 + 1 / 12 = 3 / 4 by norm_num] at h
  have hrpow_le : Real.log n ^ ((3 : ℝ) / 4) ≤ L₂ / 8 := by
    refine (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      hlogn_le (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hL2_pos.le,
      show ((4 : ℝ) / 3) * (3 / 4) = 1 by norm_num, Real.rpow_one,
      show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

private lemma dyadic_small_of_log_bounds {L L₂ L₃ M c W : ℝ} {p k : ℕ} (hL_pos : 0 < L)
    (hL2_pos : 0 < L₂) (hL2_def : L₂ = Real.log L) (hL3_def : L₃ = Real.log L₂)
    (hL3_sq : L₃ ^ 2 ≤ L₂) (hL3 : (10 ^ 8 : ℝ) ≤ L₃) (hc4 : 4 ≤ c) (hp3 : p ≤ 3)
    (hM_pos : 0 < M) (hM_ge : L / L₂ ^ p ≤ M) (h300M : 300 * M ≤ L) (hkpos : (0 : ℝ) < k)
    (hk20 : (20 : ℝ) ≤ k) (hk_ge : c * L / (M * L₂) ≤ k) (hWp : 0 < W)
    (hW : Real.log W ≤ (3 / 16 : ℝ) * k * L₂) :
    W * (4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)) / (k.factorial : ℝ) < 1 := by
  have hfac : ((3 / 2 : ℝ) * L / M ^ 2) ^ k / (k.factorial : ℝ) ≤
      (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by
    have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp k hkpos.le k
    have hmul := mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ ((3 / 2 : ℝ) * L / ((k : ℝ) * M ^ 2)) ^ k)
    refine (le_of_eq (by simp only [div_pow, mul_pow]; field_simp)).trans (hmul.trans ?_)
    · rw [← mul_pow, show (3 / 2 : ℝ) * L / ((k : ℝ) * M ^ 2) * Real.exp 1 =
        (3 / 2 * Real.exp 1) * L / ((k : ℝ) * M ^ 2) by ring]
      gcongr; nlinarith [Real.exp_one_lt_three]
  have h4M : Real.log (4 * M) ≤ (1 / 20 : ℝ) * k * L₂ := by
    nlinarith [hL2_def ▸ Real.log_le_log (by positivity : 0 < 4 * M) (by linarith : 4 * M ≤ L)]
  have hLM : L / M ≤ (1 / 4 : ℝ) * k * L₂ := (div_le_iff₀ hM_pos).mpr
    (by nlinarith [(div_le_iff₀ (by positivity : 0 < M * L₂)).mp (le_trans (by gcongr) hk_ge)])
  have ht4 : Real.log (5 * L / ((k : ℝ) * M ^ 2)) ≤ -((1 / 2 : ℝ) * L₂) := by
    have hkM2 : L ^ 2 / L₂ ^ (2 * p) ≤ (k : ℝ) * M ^ 2 := by
      simpa [div_pow, ← pow_mul, mul_comm p 2] using mul_le_mul (by linarith : (1 : ℝ) ≤ k)
        (pow_le_pow_left₀ (by positivity) hM_ge 2) (by positivity) (by positivity)
    have hup : 5 * L / ((k : ℝ) * M ^ 2) ≤ 5 * L₂ ^ (2 * p) / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have h1 := (div_le_iff₀ (by positivity : 0 < L₂ ^ (2 * p))).mp hkM2; nlinarith
    have h1 := Real.log_le_log (by positivity) hup
    rw [Real.log_div (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, ← hL2_def, ← hL3_def] at h1; push_cast at h1
    have hL3_sm : (2 * (p : ℝ)) * L₃ + 4 ≤ (1 / 2 : ℝ) * L₂ := by
      have hp3R : (p : ℝ) ≤ 3 := (by exact_mod_cast hp3); nlinarith only [hL3_sq, hL3, hp3R]
    linarith [show Real.log 5 ≤ 4 by
      simpa using log_le_of_le_two_pow (by norm_num) (by norm_num : (5 : ℝ) ≤ 2 ^ 4)]
  refine lt_of_le_of_lt ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ W * (4 * M) * Real.exp (L / M)))) ?_
  have h4M_pos : 0 < 4 * M := (by positivity); have hep := Real.exp_pos (L / M)
  have h5p : 0 < (5 * L / ((k : ℝ) * M ^ 2)) ^ k := by positivity
  rw [← Real.exp_zero, ← Real.exp_log (mul_pos (mul_pos (mul_pos hWp h4M_pos) hep) h5p)]
  refine Real.exp_lt_exp.mpr ?_
  rw [Real.log_mul (mul_pos (mul_pos hWp h4M_pos) hep).ne' h5p.ne',
    Real.log_mul (mul_pos hWp h4M_pos).ne' hep.ne', Real.log_mul hWp.ne' h4M_pos.ne',
    Real.log_pow, Real.log_exp]
  nlinarith [mul_le_mul_of_nonneg_left ht4 (Nat.cast_nonneg k), mul_pos hkpos hL2_pos]

private lemma dyadic_stage_band_bound {t : ℕ} {M step c : ℝ} {p k : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) (hc4 : 4 ≤ c) (hc8 : c ≤ 8)
    (hp3 : p ≤ 3) (hstep : 0 < step) (h300M : 300 * M ≤ Real.log (t : ℝ))
    (hk_def : k = Nat.ceil (c * Real.log (t : ℝ) / (M * Real.log (Real.log (t : ℝ)))))
    (hM_ge : Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ p ≤ M)
    (h20 : (20 : ℝ) ≤ c * Real.log (t : ℝ) / (M * Real.log (Real.log (t : ℝ))))
    (hk_L2sq : (k : ℝ) ≤ (Real.log (Real.log (t : ℝ))) ^ 2)
    (hsub : let L := Real.log (t : ℝ)
      let B := 4 * M * ((3 / 2 : ℝ) * L / M ^ 2) ^ k * Real.exp (L / M)
      (∀ W : ℝ, 0 < W → Real.log W ≤ (3 / 16 : ℝ) * k * Real.log L →
        W * B / (k.factorial : ℝ) < 1) →
      ∀ (a b : ℝ), Set.Icc a b ⊆ Set.Ioo (M / 2) (3 * M) →
        (∀ j < k, ∀ x ∈ Set.Ioo (M / 2) (3 * M), HasDerivAt
          (iteratedDeriv j (Analytic.curve (t : ℝ)))
          (iteratedDeriv (j + 1) (Analytic.curve (t : ℝ)) x) x) →
        (∀ x ∈ Set.Icc a b, iteratedDeriv k (Analytic.curve (t : ℝ)) x ≠ 0) →
        (∀ x ∈ Set.Icc a b, |iteratedDeriv k (Analytic.curve (t : ℝ)) x| ≤ B) →
        ∀ {S : Set ℤ}, S.Finite →
        (∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b ∧ ∃ n : ℤ, Analytic.curve (t : ℝ) (m : ℝ) = n) →
        a ≤ b → b - a ≤ step → S.ncard ≤ k) :
    ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤ (M / step + 1) * k := by
  obtain ⟨hL_pos, hL2_pos, _, _, _, _, hL3_sq, h200L2⟩ := large_t_log_facts ht16 hL3
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  have hL2_def : L₂ = Real.log L := rfl; have hL3_def : L₃ = Real.log L₂ := rfl
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  have ht2 : 2 ≤ t := (by omega); have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hM_lo : 200 ≤ M := ((le_div_iff₀ (by positivity)).mpr h200L2).trans
    ((div_le_div_of_nonneg_left hL_pos.le (by positivity)
      (pow_le_pow_right₀ (by linarith) hp3)).trans hM_ge)
  have hM_pos : 0 < M := by linarith
  have hk_ge : c * L / (M * L₂) ≤ (k : ℝ) := hk_def ▸ Nat.le_ceil _
  have hkpos : (0 : ℝ) < k := (by linarith : (0 : ℝ) < c * L / (M * L₂)).trans_le hk_ge
  have hk_le : (k : ℝ) ≤ 9 * L / (M * L₂) := by
    have h8 : c * L / (M * L₂) ≤ 8 * (L / (M * L₂)) := by rw [mul_div_assoc]; gcongr
    have h1 : 1 ≤ L / (M * L₂) := by linarith
    linarith [hk_def ▸ Nat.ceil_lt_add_one (show 0 ≤ c * L / (M * L₂) by positivity),
      show 9 * L / (M * L₂) = 8 * (L / (M * L₂)) + L / (M * L₂) by ring]
  have hlog4k : Real.log (4 * (k : ℝ)) ≤ 3 * L₃ := by
    have h := Real.log_le_log (by positivity) ((show L₂ ^ 3 = L₂ * L₂ ^ 2 by ring) ▸
      mul_le_mul (by linarith) hk_L2sq (by positivity) (by positivity) : 4 * (k : ℝ) ≤ L₂ ^ 3)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hk_small : 1200 * (k : ℝ) * M ≤ L := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < M * L₂)).mp hk_le,
      mul_le_mul_of_nonneg_left (by linarith : 10800 ≤ L₂) (mul_nonneg hkpos.le hM_pos.le)]
  have hk_err : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (L / (3 * M)) := by
    have h1 : 600 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤ 600 * (4 * (k : ℝ)) ^ k := by
      rw [mul_pow, ← mul_assoc]; gcongr; exact_mod_cast Nat.factorial_le_pow k
    have hlog_le : Real.log (600 * (4 * (k : ℝ)) ^ k) ≤ L / (3 * M) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h27 : 27 * L₃ / L₂ ≤ 1 / 4 := (div_le_iff₀ hL2_pos).mpr (by nlinarith)
      have hk_term : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (1 / 4 : ℝ) * (L / M) :=
        (mul_le_mul_of_nonneg_left hlog4k hkpos.le).trans ((mul_le_mul_of_nonneg_right hk_le
          (by linarith)).trans (by rw [show 9 * L / (M * L₂) * (3 * L₃) =
            (27 * L₃ / L₂) * (L / M) by ring]; gcongr))
      have h600 : Real.log 600 ≤ 10 := by
        simpa using log_le_of_le_two_pow (by norm_num) (by norm_num : (600 : ℝ) ≤ 2 ^ 10)
      rw [show L / (3 * M) = (1 / 4 : ℝ) * (L / M) + (1 / 12 : ℝ) * (L / M) by ring]
      linarith [h600, (le_div_iff₀ hM_pos).mpr h300M]
    have hexp := Real.exp_le_exp.mpr hlog_le; rw [Real.exp_log (by positivity)] at hexp; linarith
  let U : Set ℝ := Set.Ioo (M / 2) (3 * M)
  have hU_sub : Set.Icc M (2 * M) ⊆ U := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpt : ∀ x ∈ U, (∀ j ≤ k, HasDerivAt (iteratedDeriv j (Analytic.curve (t : ℝ)))
      (iteratedDeriv (j + 1) (Analytic.curve (t : ℝ)) x) x) ∧
      0 < (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve (t : ℝ)) x ∧
      |iteratedDeriv k (Analytic.curve (t : ℝ)) x| ≤
        2 * x * ((3 / 2 : ℝ) * L / x ^ 2) ^ k * Real.exp (L / x) := fun x hx =>
    curve_iteratedDeriv_bounds ht1 (by linarith [hx.1, hM_lo])
      (by rw [le_div_iff₀ (by linarith [hx.1])]; nlinarith [hx.2])
      (by nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) k])
      (hk_err.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left hL_pos.le (by linarith [hx.1]) hx.2.le)) (by norm_num)))
  let band := {p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}
  let S : Set ℤ := {m : ℤ | M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ ∃ n : ℕ, (n, m.toNat) ∈ leftHalfSet t}
  have hSfin : S.Finite := ((leftHalfSet_finite ht2).image (fun p : ℕ × ℕ => (p.2 : ℤ))).subset
    fun m ⟨_, _, n, hnm⟩ => ⟨(n, m.toNat), hnm,
      Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ m))⟩
  have hband_le : band.ncard ≤ S.ncard := Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (p.2 : ℤ))
    (fun ⟨n, m⟩ ⟨hnm, hmA, hmB⟩ => ⟨by exact_mod_cast hmA, by exact_mod_cast hmB, n, by simpa⟩)
    (fun _ h₁ _ h₂ heq => injOn_snd_leftHalfSet ht2 h₁.1 h₂.1 (Int.ofNat.inj heq)) hSfin
  refine (by exact_mod_cast hband_le : (band.ncard : ℝ) ≤ S.ncard).trans
    (ncard_le_of_subinterval_cover hM_pos hstep hSfin (fun _ hm => ⟨hm.1, hm.2.1⟩)
      fun a b ha hb hab => ?_)
  by_cases hle : a ≤ b
  · refine hsub (fun W hWp hW => dyadic_small_of_log_bounds hL_pos hL2_pos hL2_def hL3_def
      hL3_sq hL3 hc4 hp3 hM_pos hM_ge h300M hkpos (h20.trans hk_ge) hk_ge hWp hW)
      a b ((Set.Icc_subset_Icc ha hb).trans hU_sub)
      (fun j hj x hx => (hpt x hx).1 j hj.le)
      (fun x hx h0 => absurd (h0 ▸ (hpt x (hU_sub ⟨ha.trans hx.1, hx.2.trans hb⟩)).2.1) (by simp))
      (fun x hx => ((hpt x (hU_sub ⟨ha.trans hx.1, hx.2.trans hb⟩)).2.2).trans (by
        have h2x : 2 * x ≤ 4 * M := by linarith [hx.2, hb]
        have hx_ge : M ≤ x := ha.trans hx.1; have hx0 : 0 < x := (by linarith); gcongr))
      (hSfin.subset Set.inter_subset_left) (fun m ⟨⟨_, _, n, hnm⟩, hma, hmb⟩ => by
        have hcastR : ((m.toNat : ℕ) : ℝ) = m :=
          by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ m))
        refine ⟨hma, hmb, (n : ℤ), ?_⟩; rw [← hcastR]
        simpa using Analytic.curve_nat_eq ht2 (solution_bounds ht2 hnm.1).1
          (solution_bounds ht2 hnm.1).2.1.le hnm.1) hle hab
  · rw [show S ∩ {m : ℤ | a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ ⟨_, h1, h2⟩ => hle (h1.trans h2), Set.ncard_empty]; exact Nat.zero_le k

private lemma stage1_dyadic_bound {t : ℕ} {M : ℝ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hM_lo : 160 * Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
      (Real.log (Real.log (t : ℝ))) ^ 2 ≤ M)
    (hM_hi : M ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)) :
    ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      5 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ 4 + Real.log (Real.log (t : ℝ)) := by
  obtain ⟨hL_pos, hL2_pos, hL3_pos, _, _, _, _, _⟩ := large_t_log_facts ht16 hL3
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  have hM_sq : L / L₂ ^ 2 ≤ M :=
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hM_lo
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_sq
  have hpow : 160 * L₂ ≤ L₂ ^ ((4 : ℝ) / 3) := le_rpow_div_three (by positivity) hL2_pos.le
    (by have h4 : L₂ ^ 4 = L₂ * L₂ ^ 3 := (by ring); nlinarith [pow_pos hL2_pos 3])
  have h300M : 300 * M ≤ L := by
    linarith [show 32 * L / L₂ ^ ((4 : ℝ) / 3) ≤ L / 300 by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith]
  have h20 : (20 : ℝ) ≤ 4 * L / (M * L₂) := (le_div_iff₀ (by positivity)).mpr (by
    have hM4 := (le_div_iff₀ (by positivity : 0 < L₂ ^ ((4 : ℝ) / 3))).mp hM_hi
    nlinarith [mul_le_mul_of_nonneg_left hpow hM_pos.le])
  let k : ℕ := Nat.ceil (4 * L / (M * L₂))
  have hk_le : (k : ℝ) ≤ 5 * L / (M * L₂) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * L / (M * L₂) by positivity),
      (by linarith [show 4 * L / (M * L₂) = 4 * (L / (M * L₂)) by ring] : 1 ≤ L / (M * L₂)),
      show 5 * L / (M * L₂) = 4 * L / (M * L₂) + L / (M * L₂) by ring]
  have hk_L2 : (k : ℝ) ≤ (1 / 32 : ℝ) * (L₂ / L₃) := hk_le.trans ((div_le_iff₀ (by positivity)).mpr
    (by have hmul : 160 * L * L₃ ≤ M * L₂ ^ 2 := (div_le_iff₀ (by positivity)).mp hM_lo
        rw [show (1 / 32 : ℝ) * (L₂ / L₃) * (M * L₂) = M * L₂ ^ 2 / (32 * L₃) by ring,
          le_div_iff₀ (by positivity)]; linarith))
  have hkL2 : (k : ℝ) ≤ L₂ := hk_L2.trans
    (by nlinarith [div_le_self hL2_pos.le (by linarith : (1 : ℝ) ≤ L₃)])
  have hk_L2sq : (k : ℝ) ≤ L₂ ^ 2 := hkL2.trans (by nlinarith)
  let step : ℝ := L₂ ^ 3
  have hW : Real.log (step ^ (k * (k + 1) / 2)) ≤ (3 / 16 : ℝ) * k * L₂ := by
    dsimp [step]; rw [Real.log_pow, Real.log_pow]; push_cast
    have hR : ((k * (k + 1) / 2 : ℕ) : ℝ) * 2 ≤ k * (k + 1) := by
      exact_mod_cast Nat.div_mul_le_self (k * (k + 1)) 2
    have hdiv : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * k := by
      nlinarith [show (1 : ℝ) ≤ k by linarith [h20.trans (Nat.le_ceil (4 * L / (M * L₂)))]]
    have hkl : (k : ℝ) * (3 * L₃) ≤ (3 / 32 : ℝ) * L₂ :=
      (mul_le_mul_of_nonneg_right hk_L2 (by positivity : 0 ≤ 3 * L₃)).trans_eq
        (by field_simp [hL3_pos.ne'])
    nlinarith [mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 3 * L₃),
      mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (α := ℝ) k)]
  have hband := dyadic_stage_band_bound ht16 hL3 (by norm_num) (by norm_num) (by norm_num)
    (by positivity : 0 < step) h300M rfl hM_sq h20 hk_L2sq
    (fun hsmall _ _ hsub hdiff hne0 hB _ hSfin hS _ _ => ncard_int_points_le_of_vandermonde
      isOpen_Ioo hsub hdiff hne0 hB (by positivity) (lt_of_le_of_lt (by gcongr)
        (hsmall (step ^ (k * (k + 1) / 2)) (by positivity) hW)) hSfin hS)
  have h1 : (M / step) * (k : ℝ) ≤ 5 * L / L₂ ^ 4 := (mul_le_mul_of_nonneg_left hk_le
    (by positivity)).trans (by dsimp [step]; field_simp [hM_pos.ne', hL2_pos.ne']; rfl)
  exact hband.trans (by change (M / step + 1) * (k : ℝ) ≤ _; rw [add_mul, one_mul]; linarith)

private lemma stage2_dyadic_bound {t : ℕ} {M : ℝ}
    (ht16 : 16 ≤ t) (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hM_lo : Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
      (Real.log (Real.log (t : ℝ))) ^ 3 ≤ M)
    (hM_hi : M ≤ 160 * Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
      (Real.log (Real.log (t : ℝ))) ^ 2) :
    ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤
      32 * M * Real.log (Real.log (Real.log (t : ℝ))) / Real.log (Real.log (t : ℝ)) +
        (Real.log (Real.log (t : ℝ))) ^ 2 := by
  obtain ⟨hL_pos, hL2_pos, hL3_pos, _, _, _, hL3_sq, _⟩ := large_t_log_facts ht16 hL3
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  have hM_cube : L / L₂ ^ 3 ≤ M := (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hL_pos.le (by nlinarith only [hL3])) (by positivity)).trans hM_lo
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_cube
  have hM2 := (le_div_iff₀ (by positivity : 0 < L₂ ^ 2)).mp hM_hi
  have h300M : 300 * M ≤ L := le_of_mul_le_mul_right
    (by nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 48000 * L₃ ≤ L₂ ^ 2) hL_pos.le])
    (by positivity : 0 < L₂ ^ 2)
  have h20 : (20 : ℝ) ≤ 8 * L / (M * L₂) := (le_div_iff₀ (by positivity)).mpr
    (le_of_mul_le_mul_right (by
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 3200 * L₃ ≤ 8 * L₂) hL_pos.le])
      hL2_pos)
  let k : ℕ := Nat.ceil (8 * L / (M * L₂))
  have hk_le : (k : ℝ) ≤ 9 * L / (M * L₂) := by
    have h1 : 1 ≤ L / (M * L₂) := by
      linarith [show 8 * L / (M * L₂) = 8 * (L / (M * L₂)) by ring]
    rw [show 9 * L / (M * L₂) = 8 * L / (M * L₂) + L / (M * L₂) by ring]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 8 * L / (M * L₂) by positivity)).le.trans (by gcongr)
  have hk_L2sq : (k : ℝ) ≤ L₂ ^ 2 := hk_le.trans ((div_le_iff₀ (by positivity)).mpr (by
    have hmul : L * L₃ ^ 2 ≤ M * L₂ ^ 3 := (div_le_iff₀ (by positivity)).mp hM_lo
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith only [hL3] : (9 : ℝ) ≤ L₃ ^ 2) hL_pos.le]))
  let R : ℕ := Nat.floor (L₂ / (16 * L₃))
  have hR_le : (R : ℝ) ≤ L₂ / (16 * L₃) := Nat.floor_le (by positivity)
  have hR_ge : L₂ / (32 * L₃) ≤ (R : ℝ) := by
    linarith [Nat.lt_floor_add_one (L₂ / (16 * L₃)), (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [hL3_sq, hL3] : (1 : ℝ) * (32 * L₃) ≤ L₂),
      show L₂ / (16 * L₃) = L₂ / (32 * L₃) + L₂ / (32 * L₃) by ring]
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR_ge
  let D : ℕ := R * k; have hkpos : (0 : ℝ) < k := by linarith [h20.trans (Nat.le_ceil _)]
  have hD_pos : (0 : ℝ) < D := by dsimp [D]; push_cast; exact mul_pos hR_pos hkpos
  have hW : Real.log (D.factorial : ℝ) ≤ (3 / 16 : ℝ) * k * L₂ := by
    have hD_le : (D : ℝ) ≤ L₂ ^ 3 := by
      dsimp [D]; push_cast; rw [show L₂ ^ 3 = L₂ * L₂ ^ 2 by ring]
      exact mul_le_mul (hR_le.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith))
        hk_L2sq (by positivity) (by positivity)
    have hlogD : Real.log D ≤ 3 * L₃ := by
      have h := Real.log_le_log hD_pos hD_le; rw [Real.log_pow] at h; push_cast at h; exact h
    have hfacD : Real.log (D.factorial : ℝ) ≤ (D : ℝ) * Real.log D := by
      simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos D))
        (by exact_mod_cast Nat.factorial_le_pow D : (D.factorial : ℝ) ≤ (D : ℝ) ^ D)
    have hR3 : (R : ℝ) * (3 * L₃) ≤ (3 / 16 : ℝ) * L₂ := by
      nlinarith [(le_div_iff₀ (by positivity : 0 < 16 * L₃)).mp hR_le]
    nlinarith [mul_le_mul_of_nonneg_left hlogD hD_pos.le, mul_le_mul_of_nonneg_left hR3
      (Nat.cast_nonneg k), show (D : ℝ) = (R : ℝ) * k by dsimp [D]; push_cast; rfl]
  have hband := dyadic_stage_band_bound ht16 hL3 (by norm_num) le_rfl le_rfl hD_pos h300M
    rfl hM_cube h20 hk_L2sq (fun hsmall _ _ hsub hdiff hne0 hB _ hSfin hS _ hab =>
      ncard_int_points_le_of_factorial isOpen_Ioo hsub hdiff hne0 hB hab
        (hsmall (D.factorial : ℝ) (by positivity) hW) hSfin hS)
  have h1 : (M / (D : ℝ)) * (k : ℝ) = M / R := by dsimp [D]; push_cast; field_simp
  have h2 : M / R ≤ 32 * M * L₃ / L₂ := (div_le_div_of_nonneg_left hM_pos.le (by positivity)
    hR_ge).trans (by field_simp [hL2_pos.ne', hL3_pos.ne']; rfl)
  exact hband.trans (by linarith)

private lemma pow_two_log_floor_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (2 : ℝ) ^ Nat.log 2 (Nat.floor (B / A)) ≤ B / A := by
  have : 1 ≤ Nat.floor (B / A) := Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hAB)
  exact (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2
    (Nat.floor (B / A)) ≤ (Nat.floor (B / A) : ℝ)).trans
    (Nat.floor_le (div_nonneg (hA.le.trans hAB) hA.le))

private lemma leftHalfSet_dyadic_sum {t : ℕ} {A B : ℝ} (ht : 2 ≤ t) (hA : 0 < A) (hAB : A ≤ B)
    (F : ℝ → ℝ) (hblock : ∀ M : ℝ, A ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M}.ncard : ℝ) ≤ F M) :
    let J : ℕ := Nat.log 2 (Nat.floor (B / A)) + 1
    ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, F (A * (2 : ℝ) ^ j) := by
  intro J
  have h2Jm1_le : (2 : ℝ) ^ (J - 1) ≤ B / A := by simpa [J] using pow_two_log_floor_le hA hAB
  let blk : ℕ → Set (ℕ × ℕ) := fun j =>
    {p ∈ leftHalfSet t | A * (2 : ℝ) ^ j ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (A * (2 : ℝ) ^ j)}
  have hcover : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      ⋃ j ∈ Finset.range J, blk j := fun p ⟨hp, hpA, hpB⟩ => by
    let r : ℕ := Nat.floor ((p.2 : ℝ) / A); let j : ℕ := Nat.log 2 r
    have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, one_le_div hA]; exact hpA)
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by
      have := @Nat.log_mono_right 2 _ _ (Nat.floor_mono (div_le_div_of_nonneg_right hpB hA.le))
      dsimp [J, j, r] at this ⊢; omega), hp, ?_, ?_⟩
    · linarith [(le_div_iff₀ hA).mp ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
        (2 : ℝ) ^ j ≤ r).trans (Nat.floor_le (by positivity)))]
    · have h2R : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r)
      rw [pow_succ'] at h2R; have hlt : (p.2 : ℝ) / A < ((r + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      linarith [(div_le_iff₀ hA).mp (hlt.le.trans h2R)]
  have hfinU : (⋃ j ∈ Finset.range J, blk j).Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ => (leftHalfSet_finite ht).subset fun _ hp => hp.1
  refine (by exact_mod_cast (Set.ncard_le_ncard hcover hfinU).trans (ncard_biUnion_range_le blk J) :
      ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
        ∑ j ∈ Finset.range J, ((blk j).ncard : ℝ)).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj_le : j ≤ J - 1 := by have := Finset.mem_range.mp hj; dsimp [J] at this ⊢; omega
  exact hblock (A * (2 : ℝ) ^ j) (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)])
    (by linarith [(le_div_iff₀ hA).mp ((pow_le_pow_right₀ (by norm_num) hj_le).trans h2Jm1_le)])

private lemma stage2_sum_bound {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ); let L₂ := Real.log L; let L₃ := Real.log L₂
    ({p ∈ leftHalfSet t | L * L₃ ^ 2 / L₂ ^ 3 ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ 160 * L * L₃ / L₂ ^ 2}.ncard : ℝ) ≤ 10241 * (L * L₃ ^ 2 / L₂ ^ 3) := by
  intro L L₂ L₃
  obtain ⟨hL_pos, hL2_pos, hL3_pos, _, _, hL_ge, hL3_sq, _⟩ := large_t_log_facts ht16 hL3
  change 0 < L at hL_pos; change 0 < L₂ at hL2_pos; change 0 < L₃ at hL3_pos
  change L₂ ^ 10 ≤ L at hL_ge; change L₃ ^ 2 ≤ L₂ at hL3_sq; change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  let M₂ := L * L₃ ^ 2 / L₂ ^ 3; let M₁ := 160 * L * L₃ / L₂ ^ 2
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₂_le_M₁ : M₂ ≤ M₁ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith only [hL3_sq, hL3] : L₃ ≤ 160 * L₂)
      (by positivity : 0 ≤ L * L₃ * L₂ ^ 2)]
  let J₂ : ℕ := Nat.log 2 (Nat.floor (M₁ / M₂)) + 1
  have hJ₂_le : (J₂ : ℝ) ≤ L₂ := by
    have h1 : (J₂ : ℝ) ≤ (Nat.floor (M₁ / M₂) : ℝ) + 1 := by
      dsimp [J₂]; exact_mod_cast Nat.add_le_add_right (Nat.log_le_self 2 _) 1
    have h2 : (Nat.floor (M₁ / M₂) : ℝ) ≤ 160 * L₂ / L₃ := (Nat.floor_le (by positivity)).trans_eq
      (by dsimp [M₁, M₂]; field_simp [hL_pos.ne', hL2_pos.ne', hL3_pos.ne'])
    linarith [(div_le_div_iff₀ hL3_pos (by norm_num : (0 : ℝ) < 2)).mpr
      (by nlinarith only [hL3, hL2_pos] : 160 * L₂ * 2 ≤ L₂ * L₃)]
  have hgeom : ∑ j ∈ Finset.range J₂, M₂ * (2 : ℝ) ^ j ≤ 2 * M₁ := by
    have h2J : (2 : ℝ) ^ J₂ = 2 * (2 : ℝ) ^ (J₂ - 1) := by dsimp [J₂]; rw [pow_succ']
    rw [← Finset.mul_sum, show ∑ j ∈ Finset.range J₂, (2 : ℝ) ^ j = (2 : ℝ) ^ J₂ - 1 by
      linarith [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) J₂], h2J]
    linarith [(le_div_iff₀ hM₂_pos).mp (by
      simpa [J₂] using pow_two_log_floor_le hM₂_pos hM₂_le_M₁ : (2 : ℝ) ^ (J₂ - 1) ≤ M₁ / M₂)]
  have hsplit : ∑ j ∈ Finset.range J₂, (32 * (M₂ * (2 : ℝ) ^ j) * L₃ / L₂ + L₂ ^ 2) =
      (32 * L₃ / L₂) * (∑ j ∈ Finset.range J₂, M₂ * (2 : ℝ) ^ j) + (J₂ : ℝ) * L₂ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hmain : (32 * L₃ / L₂) * (2 * M₁) = 10240 * M₂ := by
    dsimp [M₁, M₂]; field_simp [hL2_pos.ne']; ring
  have herr : (J₂ : ℝ) * L₂ ^ 2 ≤ M₂ := by
    have hL6 := (pow_le_pow_right₀ (by linarith : 1 ≤ L₂) (by norm_num : 6 ≤ 10)).trans hL_ge
    have h2 : L₂ ^ 3 ≤ M₂ := by
      dsimp [M₂]; rw [le_div_iff₀ (by positivity)]
      exact (show L₂ ^ 3 * L₂ ^ 3 = L₂ ^ 6 by ring).trans_le
        (hL6.trans (le_mul_of_one_le_right hL_pos.le (by nlinarith only [hL3])))
    nlinarith [sq_nonneg L₂]
  exact (leftHalfSet_dyadic_sum (by omega : 2 ≤ t) hM₂_pos hM₂_le_M₁
    (fun M => 32 * M * L₃ / L₂ + L₂ ^ 2) (fun _ h1 h2 => stage2_dyadic_bound ht16 hL3 h1 h2)).trans
    (by rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 32 * L₃ / L₂)])

private lemma stage1_sum_bound {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ); let L₂ := Real.log L; let L₃ := Real.log L₂
    ({p ∈ leftHalfSet t | 160 * L * L₃ / L₂ ^ 2 ≤ (p.2 : ℝ) ∧
      (p.2 : ℝ) ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3)}.ncard : ℝ) ≤ L * L₃ ^ 2 / L₂ ^ 3 := by
  intro L L₂ L₃
  obtain ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge, _, _⟩ := large_t_log_facts ht16 hL3
  change 0 < L at hL_pos; change 0 < L₂ at hL2_pos; change 0 < L₃ at hL3_pos
  change L₃ ^ 10 ≤ L₂ at hL2_ge; change (10 ^ 8 : ℝ) ≤ L₂ at hL2_large
  change L₂ ^ 10 ≤ L at hL_ge; change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  let M₂ := L * L₃ ^ 2 / L₂ ^ 3; let M₁ := 160 * L * L₃ / L₂ ^ 2
  let M₀ := 32 * L / L₂ ^ ((4 : ℝ) / 3); have hM₁_pos : 0 < M₁ := (by positivity)
  have hL2_sq : L₂ ^ ((2 : ℝ) / 3) * L₂ ^ ((4 : ℝ) / 3) = L₂ ^ 2 := by
    rw [← Real.rpow_add hL2_pos, show (2 : ℝ) / 3 + 4 / 3 = ((2 : ℕ) : ℝ) by push_cast; norm_num,
      Real.rpow_natCast]
  have hM₁_le_M₀ : M₁ ≤ M₀ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : 5 * L₃ ≤ L₂ ^ ((2 : ℝ) / 3) := le_rpow_div_three (by positivity) hL2_pos.le (by
      nlinarith [(pow_le_pow_right₀ (by linarith : 1 ≤ L₃) (by norm_num : 3 ≤ 10)).trans hL2_ge])
    linarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 32 * L * L₂ ^ ((4 : ℝ) / 3)),
      show 5 * L₃ * (32 * L * L₂ ^ ((4 : ℝ) / 3)) = 160 * L * L₃ * L₂ ^ ((4 : ℝ) / 3) by ring,
      show L₂ ^ ((2 : ℝ) / 3) * (32 * L * L₂ ^ ((4 : ℝ) / 3)) = 32 * L * L₂ ^ 2 by
        rw [← hL2_sq]; ring]
  let J₁ : ℕ := Nat.log 2 (Nat.floor (M₀ / M₁)) + 1
  have hsum := leftHalfSet_dyadic_sum (by omega : 2 ≤ t) hM₁_pos hM₁_le_M₀
    (fun _ => 5 * L / L₂ ^ 4 + L₂) (fun _ h1 h2 => stage1_dyadic_bound ht16 hL3 h1 h2)
  dsimp only at hsum; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hratio : M₀ / M₁ ≤ L₂ := by
    have hEq : M₀ / M₁ = L₂ ^ ((2 : ℝ) / 3) / (5 * L₃) := by
      have hL2_23 : L₂ ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL2_pos _).ne'
      rw [div_eq_div_iff hM₁_pos.ne' (by positivity)]; dsimp [M₀, M₁]
      rw [← hL2_sq, ← div_div, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hL2_23]; ring
    rw [hEq, div_le_iff₀ (by positivity)]
    have h1 : L₂ ^ ((2 : ℝ) / 3) ≤ L₂ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L₂)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
    exact h1.trans (le_mul_of_one_le_right hL2_pos.le (by linarith : (1 : ℝ) ≤ 5 * L₃))
  have hJ1_le : (J₁ : ℝ) ≤ 4 * L₃ := by
    have hp2 : (2 : ℝ) ^ (J₁ - 1) ≤ M₀ / M₁ := by
      simpa [J₁] using pow_two_log_floor_le hM₁_pos hM₁_le_M₀
    have hlog := Real.log_le_log (by positivity) (hp2.trans hratio)
    rw [Real.log_pow, Nat.cast_sub (by dsimp [J₁]; omega), Nat.cast_one] at hlog
    nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) (J₁ - 1)]
  have hprod_le : (4 * L₃) * (5 * L / L₂ ^ 4 + L₂) ≤ M₂ := by
    have h1 : (4 * L₃) * (5 * L / L₂ ^ 4) ≤ (1 / 2 : ℝ) * M₂ := by
      rw [show (4 * L₃) * (5 * L / L₂ ^ 4) = (20 / (L₂ * L₃)) * M₂ by
        dsimp [M₂]; field_simp [hL2_pos.ne', hL3_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_right
        (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hL2_large, hL3]) (by positivity)
    have h2 : (4 * L₃) * L₂ ≤ (1 / 2 : ℝ) * M₂ := by
      dsimp [M₂]; rw [show (1 / 2 : ℝ) * (L * L₃ ^ 2 / L₂ ^ 3) = L * L₃ ^ 2 / (2 * L₂ ^ 3) by ring,
        le_div_iff₀ (by positivity)]
      have hL5 := (pow_le_pow_right₀ (by linarith : 1 ≤ L₂) (by norm_num : 5 ≤ 10)).trans hL_ge
      nlinarith [mul_le_mul_of_nonneg_right (by nlinarith only [hL2_large, hL3] : 8 ≤ L₂ * L₃)
        (by positivity : 0 ≤ L₂ ^ 4 * L₃), mul_le_mul_of_nonneg_right hL5 (sq_nonneg L₃)]
    linarith
  exact hsum.trans ((mul_le_mul_of_nonneg_right hJ1_le (by positivity)).trans hprod_le)

/-- **Flagship Unconditional Strong Global Bound (explicit constants)**:
`N(t) ≤ C * log t * (log log log t)^2 / (log log t)^3` for all `t ≥ T`. -/
theorem multiplicity_le_strong_global_bound :
    ∃ C > 0, ∃ T ≥ 16, ∀ t ≥ T,
      (N t : ℝ) ≤ C * (Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
        (Real.log (Real.log (t : ℝ))) ^ 3) := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
    (tendsto_log3_atTop.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨25000, by norm_num, max 16 (max T₁ T₂), le_max_left _ _, fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht; have ht2 : 2 ≤ t := (by omega)
  have hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  obtain ⟨hL_pos, hL2_pos, _, _, _, hL_ge, _, _⟩ := large_t_log_facts ht16 hL3
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  let M₂ := L * L₃ ^ 2 / L₂ ^ 3; let M₁ := 160 * L * L₃ / L₂ ^ 2
  let M₀ := 32 * L / L₂ ^ ((4 : ℝ) / 3); let S₃ := {p ∈ leftHalfSet t | (p.2 : ℝ) ≤ M₂}
  let S₂ := {p ∈ leftHalfSet t | M₂ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ M₁}
  let S₁ := {p ∈ leftHalfSet t | M₁ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ M₀}
  have houter_sub : outerLeftSet (1 / 12) t ⊆ (S₃ ∪ S₂) ∪ S₁ := fun ⟨_, m⟩ hp => by
    have hlh := outerLeftSet_subset_leftHalfSet (1 / 12) t hp
    exact (le_or_gt (m : ℝ) M₂).elim (fun h => Or.inl (Or.inl ⟨hlh, h⟩)) fun h1 =>
      (le_or_gt (m : ℝ) M₁).elim (fun h2 => Or.inl (Or.inr ⟨hlh, h1.le, h2⟩))
        fun h2 => Or.inr ⟨hlh, h2.le, outerLeftSet_snd_le_M0 ht16 hL3 hp⟩
  have houter_le : outerLeftCount (1 / 12) t ≤ S₃.ncard + S₂.ncard + S₁.ncard := by
    have hf := leftHalfSet_finite ht2; have := Set.ncard_le_ncard houter_sub
      (((hf.subset fun _ h => h.1).union (hf.subset fun _ h => h.1)).union
        (hf.subset fun _ h => h.1))
    dsimp [outerLeftCount]; linarith [Set.ncard_union_le (S₃ ∪ S₂) S₁, Set.ncard_union_le S₃ S₂]
  have hS3_le : (S₃.ncard : ℝ) ≤ M₂ := (Nat.cast_le.mpr (ncard_le_of_subset_leftHalfSet_of_snd_le
    ht2 (fun _ hp => hp.1) (fun _ hp => Nat.le_floor hp.2))).trans (Nat.floor_le (by positivity))
  have hS2_le := stage2_sum_bound ht16 hL3; have hS1_le := stage1_sum_bound ht16 hL3
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hM2_ge6 : (6 : ℝ) ≤ M₂ := by
    dsimp [M₂]; rw [le_div_iff₀ (by positivity)]
    have hL4 := (pow_le_pow_right₀ (by linarith : 1 ≤ L₂) (by norm_num : 4 ≤ 10)).trans hL_ge
    exact (by nlinarith [pow_pos hL2_pos 3, show L₂ ^ 4 = L₂ * L₂ ^ 3 by ring] :
      6 * L₂ ^ 3 ≤ L).trans (le_mul_of_one_le_right hL_pos.le (by nlinarith only [hL3]))
  linarith [show (outerLeftCount (1 / 12) t : ℝ) ≤ S₃.ncard + S₂.ncard + S₁.ncard by
    exact_mod_cast houter_le]

/-- **Flagship Big-O Bound**: `N(t) = O(log t · (log₃ t)² / (log₂ t)³)` unconditionally. -/
theorem multiplicity_isBigO_log_mul_log3_sq_div_log2_cube :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) * (Real.log (Real.log (Real.log (t : ℝ)))) ^ 2 /
        (Real.log (Real.log (t : ℝ))) ^ 3) := by
  obtain ⟨C, _, T, hT16, hbound⟩ := multiplicity_le_strong_global_bound
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (tendsto_log3_atTop.eventually_ge_atTop (1 : ℝ))
  refine IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max T T₂, fun t ht => ?_⟩)
  have hL3 : (1 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    hT₂ t (le_trans (le_max_right _ _) ht)
  obtain ⟨_, _⟩ := log_pos_of_ge_16 (le_trans hT16 (le_trans (le_max_left _ _) ht))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound t (le_trans (le_max_left _ _) ht)

/-- Corollary: unconditionally recovers Kane (2004)'s bound `O(log t · log₃ t / (log₂ t)²)`. -/
theorem multiplicity_isBigO_kane2004 :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) * Real.log (Real.log (Real.log (t : ℝ))) /
        (Real.log (Real.log (t : ℝ))) ^ 2) := by
  refine multiplicity_isBigO_log_mul_log3_sq_div_log2_cube.trans ?_
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (tendsto_log3_atTop.eventually_ge_atTop (1 : ℝ))
  refine IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨max 16 T, fun t ht => ?_⟩)
  have hL3 : (1 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))) :=
    hT t (le_trans (le_max_right _ _) ht)
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  obtain ⟨_, hL2_pos⟩ := log_pos_of_ge_16 (le_trans (le_max_left _ _) ht)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),
    show L * L₃ ^ 2 * L₂ ^ 2 = (L * L₃ * L₂ ^ 2) * L₃ by ring,
    show L * L₃ * L₂ ^ 3 = (L * L₃ * L₂ ^ 2) * L₂ by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hL2_pos]) (by positivity)

/-- Corollary: unconditionally gives `N(t) = O(log t / (log log t)^(3 - δ))` for every `δ > 0`. -/
theorem multiplicity_isBigO_log_div_loglog_three_sub (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ (3 - δ)) := by
  refine multiplicity_isBigO_log_mul_log3_sq_div_log2_cube.trans ?_
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (3 : ℝ))
  refine IsBigO.of_bound ((2 / δ) ^ 2) (Filter.eventually_atTop.mpr ⟨max 16 T, fun t ht => ?_⟩)
  have hL2 : (3 : ℝ) ≤ Real.log (Real.log (t : ℝ)) := hT t (le_trans (le_max_right _ _) ht)
  set L := Real.log (t : ℝ); set L₂ := Real.log L; set L₃ := Real.log L₂
  have hL_pos := (log_pos_of_ge_16 (le_trans (le_max_left _ _) ht)).1
  have hL2_pos : 0 < L₂ := (by linarith)
  have hlog_bd : L₃ ≤ (2 / δ) * L₂ ^ (δ / 2) := (Real.log_le_rpow_div hL2_pos.le
    (by positivity : 0 < δ / 2)).trans_eq (by field_simp [hδ.ne'])
  have hsq : L₃ ^ 2 ≤ (2 / δ) ^ 2 * L₂ ^ δ := (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    hlog_bd 2).trans_eq (by rw [mul_pow, ← Real.rpow_natCast (L₂ ^ (δ / 2)),
      ← Real.rpow_mul hL2_pos.le]; congr 2; push_cast; ring)
  have hpow3 : L₂ ^ (3 : ℕ) = L₂ ^ (3 - δ) * L₂ ^ δ := by rw [← Real.rpow_add hL2_pos,
    show (3 - δ) + δ = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc L * L₃ ^ 2 / L₂ ^ 3 ≤ L * ((2 / δ) ^ 2 * L₂ ^ δ) / L₂ ^ 3 := by gcongr
    _ = (2 / δ) ^ 2 * (L / L₂ ^ (3 - δ)) := by rw [hpow3]; field_simp
        [(Real.rpow_pos_of_pos hL2_pos _).ne']

end SingmastersConjecture.Outer
