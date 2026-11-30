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

public import SingmastersConjecture.Equidistribution.WeylBound
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Proposition 4.2: Exponential Sums Over Integers

This module proves **Proposition 4.2** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335, `main.tex` lines 846–891): for `X ≥ 2`, `2 ≤ j ≤ C_j √(log X)`,
`|N|, |M| ≤ K exp((log X)^(3/2 - ε))`, and `[a, b] ⊆ [X, X + X / (log X)^100]`,
$$
  \left\|\sum_{n \in [a, b]} e\left(\frac{N}{n} + \frac{M}{n^j}\right)\right\|
  \le C X \left( (1 + F)^{-1/40} (\log X)^{150 A + 1} + (\log X)^{-A} \right)
$$
where `F = |N| / X + |M| / X ^ j`, assuming `VinogradovExpSum` for `F ≥ X^4` and using
our proved `weyl_fifth_deriv` (`k = 5`) for `F < X^4`.
-/

@[expose] public section

open Real Finset Filter
open scoped BigOperators Topology

namespace SingmastersConjecture.Equidistribution

/-! ## Part 1: Iterated Derivatives of `t ↦ N / t + M / t ^ j` -/

lemma contDiffAt_inv_pow {k : ℕ} {t : ℝ} (ht : t ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ => (s ^ k)⁻¹) t :=
  (contDiffAt_id.pow k).inv (pow_ne_zero k ht)

lemma contDiffAt_phase {N M : ℝ} {j : ℕ} {t : ℝ} (ht : t ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ => N / s + M / s ^ j) t := by
  have h1 : ContDiffAt ℝ n (fun s : ℝ => N / s) t :=
    contDiffAt_const.div contDiffAt_id ht
  have h2 : ContDiffAt ℝ n (fun s : ℝ => M / s ^ j) t :=
    contDiffAt_const.div (contDiffAt_id.pow j) (pow_ne_zero j ht)
  exact h1.add h2

private lemma choose_mul_step (r k : ℕ) (hk : 1 ≤ k) :
    r.factorial * (r + k - 1).choose (k - 1) * (r + k) =
      (r + 1).factorial * (r + k).choose (k - 1) := by
  have hsym1 : (r + k - 1).choose (k - 1) = (r + k - 1).choose r := by
    have h := Nat.choose_symm (n := r + k - 1) (k := k - 1) (by omega)
    have hsub : r + k - 1 - (k - 1) = r := by omega
    rw [hsub] at h
    exact h.symm
  have hsym2 : (r + k).choose (k - 1) = (r + k).choose (r + 1) := by
    have h := Nat.choose_symm (n := r + k) (k := k - 1) (by omega)
    have hsub : r + k - (k - 1) = r + 1 := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsym1, hsym2, Nat.factorial_succ]
  have hch := Nat.add_one_mul_choose_eq (r + k - 1) r
  have hadd : r + k - 1 + 1 = r + k := by omega
  rw [hadd] at hch
  calc r.factorial * (r + k - 1).choose r * (r + k)
      = r.factorial * ((r + k) * (r + k - 1).choose r) := by ring
    _ = r.factorial * ((r + k).choose (r + 1) * (r + 1)) := by rw [← hch]
    _ = (r + 1) * r.factorial * (r + k).choose (r + 1) := by ring

lemma iteratedDeriv_inv_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∀ t : ℝ, 0 < t →
      iteratedDeriv r (fun s : ℝ => (s ^ k)⁻¹) t =
        (-1 : ℝ) ^ r * (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ) /
          t ^ (r + k) := by
  induction r with
  | zero =>
    intro t _
    simp [Nat.choose_self]
  | succ r ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r (fun s : ℝ => (s ^ k)⁻¹) =ᶠ[𝓝 t]
        fun s : ℝ =>
          ((-1 : ℝ) ^ r * (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ)) /
            s ^ (r + k) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih s hs
    rw [hev.deriv_eq]
    set C : ℝ := (-1 : ℝ) ^ r * (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ)
    have hderiv : HasDerivAt (fun s : ℝ => C / s ^ (r + k))
        (-C * ((r + k : ℕ) : ℝ) / t ^ (r + 1 + k)) t := by
      refine ((hasDerivAt_const t C).div (hasDerivAt_pow (r + k) t)
        (pow_ne_zero (r + k) ht.ne')).congr_deriv ?_
      have hpow : t ^ (r + k) * t ^ (r + k) = t ^ (r + k - 1) * t ^ (r + 1 + k) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      field_simp [ht.ne']
      simp only [zero_mul, zero_sub]
      calc -(C * ((r + k : ℕ) : ℝ) * t ^ (r + k - 1)) * t ^ (r + 1 + k)
          = -(C * ((r + k : ℕ) : ℝ)) * (t ^ (r + k - 1) * t ^ (r + 1 + k)) := by ring
        _ = -(C * ((r + k : ℕ) : ℝ)) * (t ^ (r + k) * t ^ (r + k)) := by rw [hpow]
        _ = -((t ^ (r + k)) ^ 2 * C * ((r + k : ℕ) : ℝ)) := by ring
    rw [hderiv.deriv]
    have hcomb : (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ) * ((r + k : ℕ) : ℝ) =
        ((r + 1).factorial : ℝ) * (((r + 1 + k - 1).choose (k - 1) : ℕ) : ℝ) := by
      have hsub : r + 1 + k - 1 = r + k := by omega
      rw [hsub]
      exact_mod_cast choose_mul_step r k hk
    simp only [C]
    rw [pow_succ]
    field_simp [ht.ne']
    nlinarith

lemma iteratedDeriv_phase {N M : ℝ} {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (fun s : ℝ => N / s + M / s ^ j) t =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        (N / t ^ (r + 1) + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (r + j)) := by
  have hfun : (fun s : ℝ => N / s + M / s ^ j) =
      (fun s : ℝ => N * (s ^ 1)⁻¹) + (fun s : ℝ => M * (s ^ j)⁻¹) := by
    ext s; simp [div_eq_mul_inv]
  rw [hfun]
  have hcd1 : ContDiffAt ℝ r (fun s : ℝ => N * (s ^ 1)⁻¹) t :=
    contDiffAt_const.mul (contDiffAt_inv_pow ht.ne' r)
  have hcd2 : ContDiffAt ℝ r (fun s : ℝ => M * (s ^ j)⁻¹) t :=
    contDiffAt_const.mul (contDiffAt_inv_pow ht.ne' r)
  rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_pow le_rfl r t ht, iteratedDeriv_inv_pow hj r t ht]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  ring

lemma scaled_iteratedDeriv_phase {N M : ℝ} {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r (fun s : ℝ => N / s + M / s ^ j) t| =
      (1 / t) * |N + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (j - 1)| := by
  rw [iteratedDeriv_phase hj r ht]
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hrew :
      (-1 : ℝ) ^ r * (r.factorial : ℝ) *
        (N / t ^ (r + 1) + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (r + j)) =
      ((-1 : ℝ) ^ r * (r.factorial : ℝ) / t ^ r) *
        ((1 / t) * (N + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (j - 1))) := by
    have hp1 : t ^ (r + 1) = t ^ r * t := pow_succ t r
    have hpj : t ^ (r + j) = t ^ r * (t * t ^ (j - 1)) := by
      have : r + j = r + (1 + (j - 1)) := by omega
      rw [this, pow_add, pow_add, pow_one]
    rw [hp1, hpj]
    field_simp [ht.ne']
  rw [hrew, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hfac, abs_of_pos (pow_pos ht r), abs_mul, abs_of_pos (one_div_pos.mpr ht)]
  field_simp [hfac.ne', ht.ne']

lemma choose_add_sub_bounds (r j : ℕ) (hj : 1 ≤ j) :
    1 ≤ (r + j - 1).choose (j - 1) ∧
    (((r + j - 1).choose (j - 1) : ℕ) : ℝ) ≤ ((r + j : ℕ) : ℝ) ^ r := by
  constructor
  · exact Nat.choose_pos (by omega)
  · have hsym : (r + j - 1).choose (j - 1) = (r + j - 1).choose r := by
      have h := Nat.choose_symm (n := r + j - 1) (k := j - 1) (by omega)
      have hsub : r + j - 1 - (j - 1) = r := by omega
      rw [hsub] at h
      exact h.symm
    rw [hsym]
    have hnat : (r + j - 1).choose r ≤ (r + j) ^ r := by
      calc (r + j - 1).choose r ≤ (r + j - 1) ^ r := Nat.choose_le_pow (r + j - 1) r
        _ ≤ (r + j) ^ r := Nat.pow_le_pow_left (by omega) r
    exact_mod_cast hnat

/-! ## Part 2: Finite Open-Interval Excision -/

/-- Remove the open interval `(u, v)` from a single closed interval `(p, q)`. -/
noncomputable def cutInterval (u v : ℝ) (pq : ℝ × ℝ) : List (ℝ × ℝ) :=
  let (p, q) := pq
  if q ≤ u ∨ v ≤ p then [(p, q)]
  else if p ≤ u ∧ v ≤ q then [(p, u), (v, q)]
  else if p ≤ u then [(p, u)]
  else if v ≤ q then [(v, q)]
  else []

private lemma cutInterval_valid {u v a b : ℝ} (huv : u < v) {pq : ℝ × ℝ}
    (hpq : a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b) :
    ∀ x ∈ cutInterval u v pq,
      a ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ b ∧ pq.1 ≤ x.1 ∧ x.2 ≤ pq.2 ∧
      (∀ t ∈ Set.Icc x.1 x.2, t ≤ u ∨ v ≤ t) := by
  rcases pq with ⟨p, q⟩
  simp only at hpq
  simp only [cutInterval]
  split_ifs with h1 h2 h3 h4
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    refine ⟨hpq.1, hpq.2.1, hpq.2.2, le_rfl, le_rfl, fun t ht => ?_⟩
    rcases h1 with hqu | hvp
    · left; exact ht.2.trans hqu
    · right; exact hvp.trans ht.1
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hpq.1, h2.1, by linarith, le_rfl, by linarith, fun t ht => Or.inl ht.2⟩
    · exact ⟨by linarith, h2.2, hpq.2.2, by linarith, le_rfl, fun t ht => Or.inr ht.1⟩
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    push Not at h1 h2
    exact ⟨hpq.1, h3, by linarith, le_rfl, by linarith, fun t ht => Or.inl ht.2⟩
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    push Not at h1 h2 h3
    exact ⟨by linarith, h4, hpq.2.2, by linarith, le_rfl, fun t ht => Or.inr ht.1⟩
  · intro x hx; simp at hx

private lemma cutInterval_pairwise {u v : ℝ} (huv : u < v) (pq : ℝ × ℝ) :
    (cutInterval u v pq).Pairwise (fun x y => x.2 < y.1) := by
  rcases pq with ⟨p, q⟩
  simp only [cutInterval]
  split_ifs <;> simp [huv]

private lemma cutInterval_covers {u v : ℝ} {pq : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc pq.1 pq.2) (havoid : t ≤ u ∨ v ≤ t) :
    ∃ x ∈ cutInterval u v pq, t ∈ Set.Icc x.1 x.2 := by
  rcases pq with ⟨p, q⟩
  simp only [cutInterval]
  split_ifs with h1 h2 h3 h4
  · exact ⟨(p, q), by simp, ht⟩
  · rcases havoid with htu | hvt
    · exact ⟨(p, u), by simp, ⟨ht.1, htu⟩⟩
    · exact ⟨(v, q), by simp, ⟨hvt, ht.2⟩⟩
  · rcases havoid with htu | hvt
    · exact ⟨(p, u), by simp, ⟨ht.1, htu⟩⟩
    · exfalso; push Not at h1 h2; have := h2 h3; linarith [ht.2]
  · rcases havoid with htu | hvt
    · exfalso; push Not at h1 h2 h3; linarith [ht.1]
    · exact ⟨(v, q), by simp, ⟨hvt, ht.2⟩⟩
  · exfalso; push Not at h1 h2 h3 h4
    rcases havoid with htu | hvt
    · linarith [ht.1]
    · linarith [ht.2]

private lemma flatMap_cutInterval_pairwise {u v : ℝ} (huv : u < v) {a b : ℝ}
    {G : List (ℝ × ℝ)}
    (hG_valid : ∀ pq ∈ G, a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b)
    (hG_pw : G.Pairwise (fun x y => x.2 < y.1)) :
    (G.flatMap (cutInterval u v)).Pairwise (fun x y => x.2 < y.1) := by
  induction G with
  | nil => simp
  | cons pq rest ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hG_pw
    have hpq_valid := hG_valid pq List.mem_cons_self
    refine ⟨cutInterval_pairwise huv pq,
      ih (fun x hx => hG_valid x (List.mem_cons_of_mem pq hx)) hG_pw.2, ?_⟩
    intro x hx y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨pq', hpq', hy'⟩ := hy
    have hlt : pq.2 < pq'.1 := hG_pw.1 pq' hpq'
    have hx_sub := cutInterval_valid huv hpq_valid x hx
    have hy_sub := cutInterval_valid huv (hG_valid pq' (List.mem_cons_of_mem pq hpq')) y hy'
    linarith [hx_sub.2.2.2.2.1, hy_sub.2.2.2.1]

private lemma flatMap_cutInterval_length {u v : ℝ} (_huv : u < v)
    {G : List (ℝ × ℝ)} (hG_pw : G.Pairwise (fun x y => x.2 < y.1)) :
    (G.flatMap (cutInterval u v)).length ≤ G.length + 1 := by
  induction G with
  | nil => simp
  | cons pq rest ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    rw [List.pairwise_cons] at hG_pw
    by_cases hsplit : ¬(pq.2 ≤ u ∨ v ≤ pq.1) ∧ (pq.1 ≤ u ∧ v ≤ pq.2)
    · -- `pq` splits into 2, and no element of `rest` has `x.1 ≤ u` (since `v ≤ pq.2 < x.1`).
      have hlen1 : (cutInterval u v pq).length = 2 := by
        rcases pq with ⟨p, q⟩
        simp only [cutInterval, if_neg hsplit.1, if_pos hsplit.2, List.length_cons, List.length_nil]
      have hlen_rest : (rest.flatMap (cutInterval u v)).length ≤ rest.length := by
        have hkeep : ∀ x ∈ rest, (cutInterval u v x).length ≤ 1 := by
          intro x hx
          have hlt : pq.2 < x.1 := hG_pw.1 x hx
          have hvp : v ≤ x.1 := by linarith [hsplit.2.2]
          rcases x with ⟨px, qx⟩
          simp only [cutInterval, if_pos (Or.inr hvp), List.length_cons, List.length_nil, le_rfl]
        clear ih hlen1 hsplit hG_pw
        induction rest with
        | nil => simp
        | cons x xs ihx =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hkeep x List.mem_cons_self
          have h2 := ihx (fun y hy => hkeep y (List.mem_cons_of_mem x hy))
          omega
      omega
    · have hlen1 : (cutInterval u v pq).length ≤ 1 := by
        rcases pq with ⟨p, q⟩
        simp only [cutInterval]
        split_ifs with h1 h2 h3 h4
        · simp
        · exfalso; exact hsplit ⟨h1, h2⟩
        · simp
        · simp
        · simp
      have h2 := ih hG_pw.2
      omega

/-- Excising a list of open intervals `(u, v)` of length `≤ Δ` from `[a, b]` yields at most
`bad.length + 1` strictly disjoint closed subintervals avoiding all `(u, v) ∈ bad`, with at most
`bad.length * (Δ + 1)` integers excised. -/
theorem excise_open_intervals {a b Δ : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (_hΔ : 0 ≤ Δ)
    (bad : List (ℝ × ℝ))
    (hbad : ∀ uv ∈ bad, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ) :
    ∃ good : List (ℝ × ℝ),
      good.length ≤ bad.length + 1 ∧
      good.Pairwise (fun x y => x.2 < y.1) ∧
      (∀ pq ∈ good, a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b) ∧
      (∀ pq ∈ good, ∀ uv ∈ bad, ∀ t ∈ Set.Icc pq.1 pq.2, t ≤ uv.1 ∨ uv.2 ≤ t) ∧
      (∀ t ∈ Set.Icc a b, (∀ uv ∈ bad, t ≤ uv.1 ∨ uv.2 ≤ t) →
        ∃ pq ∈ good, t ∈ Set.Icc pq.1 pq.2) := by
  induction bad with
  | nil =>
    refine ⟨[(a, b)], by simp, by simp, ?_, by simp, ?_⟩
    · intro pq hpq; simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨le_rfl, hab, le_rfl⟩
    · intro t ht _; exact ⟨(a, b), by simp, ht⟩
  | cons uv rest ih =>
    have huv := hbad uv List.mem_cons_self
    obtain ⟨G, hG_len, hG_pw, hG_valid, hG_avoid, hG_cov⟩ :=
      ih (fun x hx => hbad x (List.mem_cons_of_mem uv hx))
    refine ⟨G.flatMap (cutInterval uv.1 uv.2), ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := flatMap_cutInterval_length huv.1 hG_pw
      rw [List.length_cons]; omega
    · exact flatMap_cutInterval_pairwise huv.1 hG_valid hG_pw
    · intro pq hpq
      rw [List.mem_flatMap] at hpq
      obtain ⟨pq0, hpq0, hpq'⟩ := hpq
      have hv := cutInterval_valid huv.1 (hG_valid pq0 hpq0) pq hpq'
      exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
    · intro pq hpq uv' huv' t ht
      rw [List.mem_flatMap] at hpq
      obtain ⟨pq0, hpq0, hpq'⟩ := hpq
      have hv := cutInterval_valid huv.1 (hG_valid pq0 hpq0) pq hpq'
      rw [List.mem_cons] at huv'
      rcases huv' with rfl | hrest
      · exact hv.2.2.2.2.2 t ht
      · exact hG_avoid pq0 hpq0 uv' hrest t ⟨hv.2.2.2.1.trans ht.1, ht.2.trans hv.2.2.2.2.1⟩
    · intro t ht havoid
      have havoid_rest : ∀ uv' ∈ rest, t ≤ uv'.1 ∨ uv'.2 ≤ t :=
        fun uv' huv' => havoid uv' (List.mem_cons_of_mem uv huv')
      obtain ⟨pq0, hpq0, ht0⟩ := hG_cov t ht havoid_rest
      obtain ⟨pq, hpq, htpq⟩ := cutInterval_covers ht0 (havoid uv List.mem_cons_self)
      exact ⟨pq, List.mem_flatMap.mpr ⟨pq0, hpq0, hpq⟩, htpq⟩

lemma norm_sum_Icc_le_excised {a b Δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (_hΔ : 0 ≤ Δ)
    (bad : List (ℝ × ℝ)) (hbad : ∀ uv ∈ bad, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ)
    (good : List (ℝ × ℝ))
    (hG_pw : good.Pairwise (fun x y => x.2 < y.1))
    (hG_valid : ∀ pq ∈ good, a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b)
    (hG_cov : ∀ t ∈ Set.Icc a b, (∀ uv ∈ bad, t ≤ uv.1 ∨ uv.2 ≤ t) →
      ∃ pq ∈ good, t ∈ Set.Icc pq.1 pq.2)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n‖ ≤
      (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, g n‖)).sum +
        (bad.length : ℝ) * (Δ + 1) := by
  have hmem_Icc : ∀ (p q : ℝ) (n : ℕ), 0 ≤ p → 0 ≤ q →
      (n ∈ Finset.Icc ⌈p⌉₊ ⌊q⌋₊ ↔ (n : ℝ) ∈ Set.Icc p q) := by
    intro p q n hp hq
    rw [Finset.mem_Icc, Set.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hq]
  -- Partition `Icc ⌈a⌉₊ ⌊b⌋₊` into the good pieces and the excised bad integers.
  let goodSet : List (Finset ℕ) := good.map (fun pq => Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊)
  have hdisj : goodSet.Pairwise Disjoint := by
    simp only [goodSet]
    rw [List.pairwise_map]
    refine hG_pw.imp_of_mem (fun {x y} hx hy hlt => ?_)
    rw [Finset.disjoint_left]
    intro n hnx hny
    have hx_valid := hG_valid x hx
    have hy_valid := hG_valid y hy
    rw [hmem_Icc x.1 x.2 n (ha.trans hx_valid.1) (ha.trans (hx_valid.1.trans hx_valid.2.1))] at hnx
    rw [hmem_Icc y.1 y.2 n (ha.trans hy_valid.1) (ha.trans (hy_valid.1.trans hy_valid.2.1))] at hny
    linarith [hnx.2, hny.1]
  let U : Finset ℕ := goodSet.foldr (· ∪ ·) ∅
  have hmem_U : ∀ n : ℕ, n ∈ U ↔ ∃ pq ∈ good, n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊ := by
    intro n
    simp only [U, goodSet]
    clear hdisj hG_pw hG_valid hG_cov
    induction good with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
        ih]
  have hU_sub : U ⊆ Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
    intro n hn
    obtain ⟨pq, hpq, hnpq⟩ := (hmem_U n).mp hn
    have hv := hG_valid pq hpq
    rw [hmem_Icc pq.1 pq.2 n (ha.trans hv.1) (ha.trans (hv.1.trans hv.2.1))] at hnpq
    rw [hmem_Icc a b n ha (ha.trans hab)]
    exact ⟨hv.1.trans hnpq.1, hnpq.2.trans hv.2.2⟩
  have hsum_U :
      ∑ n ∈ U, g n = (good.map (fun pq => ∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, g n)).sum := by
    simp only [U, goodSet] at hdisj ⊢
    clear hmem_U hU_sub hG_cov hG_valid hG_pw
    induction good with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [List.map_cons, List.pairwise_cons] at hdisj
      have hdisj_fold : Disjoint (Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊)
          ((rest.map (fun pq => Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊)).foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have hmem_fold : ∀ (L : List (Finset ℕ)), n ∈ L.foldr (· ∪ ·) ∅ → ∃ S ∈ L, n ∈ S := by
          intro L; induction L with
          | nil => simp
          | cons S Ss ihS =>
            simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
            rintro (h | h)
            · exact ⟨S, Or.inl rfl, h⟩
            · obtain ⟨T, hT, hnT⟩ := ihS h
              exact ⟨T, Or.inr hT, hnT⟩
        obtain ⟨S, hS, hnS⟩ := hmem_fold _ h2
        exact Finset.disjoint_left.mp (hdisj.1 S hS) h1 hnS
      rw [Finset.sum_union hdisj_fold, ih hdisj.2]
  have hnorm_U : ‖∑ n ∈ U, g n‖ ≤
      (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, g n‖)).sum := by
    rw [hsum_U]
    clear hsum_U hdisj hmem_U hU_sub hG_cov hG_valid hG_pw
    induction good with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  -- Bound the excised set `R = Icc ⌈a⌉₊ ⌊b⌋₊ \ U`.
  let R : Finset ℕ := Finset.Icc ⌈a⌉₊ ⌊b⌋₊ \ U
  let B_uv : ℝ × ℝ → Finset ℕ := fun uv =>
    (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter (fun n : ℕ => uv.1 < (n : ℝ) ∧ (n : ℝ) < uv.2)
  have hR_card : (R.card : ℝ) ≤ (bad.length : ℝ) * (Δ + 1) := by
    have hR_sub : R ⊆ bad.foldr (fun uv acc => B_uv uv ∪ acc) ∅ := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      have hn_Icc : (n : ℝ) ∈ Set.Icc a b := (hmem_Icc a b n ha (ha.trans hab)).mp hn.1
      have hbad_ex : ∃ uv ∈ bad, uv.1 < (n : ℝ) ∧ (n : ℝ) < uv.2 := by
        by_contra hnone
        push Not at hnone
        have havoid : ∀ uv ∈ bad, (n : ℝ) ≤ uv.1 ∨ uv.2 ≤ (n : ℝ) := by
          intro uv huv
          by_cases h1 : (n : ℝ) ≤ uv.1
          · exact Or.inl h1
          · push Not at h1; exact Or.inr (hnone uv huv h1)
        obtain ⟨pq, hpq, hnpq⟩ := hG_cov (n : ℝ) hn_Icc havoid
        have hv := hG_valid pq hpq
        have hn_pq : n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊ :=
          (hmem_Icc pq.1 pq.2 n (ha.trans hv.1) (ha.trans (hv.1.trans hv.2.1))).mpr hnpq
        exact hn.2 ((hmem_U n).mpr ⟨pq, hpq, hn_pq⟩)
      obtain ⟨uv, huv, huv_n⟩ := hbad_ex
      clear hG_cov hmem_U hU_sub hnorm_U hsum_U hdisj hG_pw hG_valid
      induction bad with
      | nil => simp at huv
      | cons uv0 rest ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rw [List.mem_cons] at huv
        rcases huv with rfl | hrest
        · left; exact Finset.mem_filter.mpr ⟨hn.1, huv_n⟩
        · right; exact ih (fun x hx => hbad x (List.mem_cons_of_mem uv0 hx)) hrest
    have hsingle : ∀ uv ∈ bad, ((B_uv uv).card : ℝ) ≤ Δ + 1 := by
      intro uv huv
      have ⟨huv_lt, huv_len⟩ := hbad uv huv
      by_cases hne : (B_uv uv).Nonempty
      · set S := B_uv uv
        set m1 := S.min' hne
        set m2 := S.max' hne
        have hm1 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
        have hm2 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
        have hm12 : m1 ≤ m2 := Finset.min'_le S m2 (Finset.max'_mem S hne)
        have hsub : S ⊆ Finset.Icc m1 m2 := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S n hn, Finset.le_max' S n hn⟩
        have hcard : S.card ≤ m2 - m1 + 1 := by
          calc S.card ≤ (Finset.Icc m1 m2).card := Finset.card_le_card hsub
            _ = m2 - m1 + 1 := by rw [Nat.card_Icc]; omega
        have hcard_r : (S.card : ℝ) ≤ (m2 : ℝ) - (m1 : ℝ) + 1 := by
          have : (S.card : ℝ) ≤ ((m2 - m1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_add, Nat.cast_sub hm12, Nat.cast_one] at this
          exact this
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, Nat.cast_zero]; linarith
    have hfold_card :
        ((bad.foldr (fun uv acc => B_uv uv ∪ acc) ∅).card : ℝ) ≤
        (bad.length : ℝ) * (Δ + 1) := by
      clear hR_sub hG_cov
      induction bad with
      | nil => simp
      | cons uv rest ih =>
        simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 : (((B_uv uv ∪ rest.foldr (fun uv acc => B_uv uv ∪ acc) ∅).card : ℕ) : ℝ) ≤
            ((B_uv uv).card : ℝ) +
              ((rest.foldr (fun uv acc => B_uv uv ∪ acc) ∅).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have h2 := hsingle uv List.mem_cons_self
        have h3 := ih (fun x hx => hbad x (List.mem_cons_of_mem uv hx))
          (fun x hx => hsingle x (List.mem_cons_of_mem uv hx))
        linarith
    exact (Nat.cast_le.mpr (Finset.card_le_card hR_sub)).trans hfold_card
  have hsplit : ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n = (∑ n ∈ U, g n) + ∑ n ∈ R, g n := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU_sub]
  rw [hsplit]
  have hnorm_R : ‖∑ n ∈ R, g n‖ ≤ (bad.length : ℝ) * (Δ + 1) := by
    calc ‖∑ n ∈ R, g n‖ ≤ ∑ n ∈ R, ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hg n)
      _ = (R.card : ℝ) := by simp
      _ ≤ (bad.length : ℝ) * (Δ + 1) := hR_card
  exact (norm_add_le _ _).trans (add_le_add hnorm_U hnorm_R)

/-! ## Part 3: Asymptotic Threshold Helpers -/

lemma exists_const_mul_log_rpow_le_rpow {C p q : ℝ} (hq : 0 < q) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → C * (Real.log X) ^ p ≤ X ^ q := by
  have ho := isLittleO_log_rpow_rpow_atTop p hq
  rw [Asymptotics.isLittleO_iff] at ho
  have hev := (ho (show (0 : ℝ) < 1 / (max |C| 1) by positivity)).and (eventually_ge_atTop (3 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max X₀ 3, le_max_right _ _, fun X hX => ?_⟩
  have ⟨h1, h3⟩ := hX₀ X (le_trans (le_max_left _ _) hX)
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_pos : 0 < X := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX_pos.le _)] at h1
  have hmax_pos : 0 < max |C| 1 := by positivity
  have hC_le : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  calc C * (Real.log X) ^ p ≤ max |C| 1 * (Real.log X) ^ p :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hlog_pos.le _)
    _ ≤ max |C| 1 * (1 / max |C| 1 * X ^ q) := mul_le_mul_of_nonneg_left h1 hmax_pos.le
    _ = X ^ q := by field_simp [hmax_pos.ne']

lemma exists_log_pow_le_exp_rpow {C p q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → C * (Real.log X) ^ p ≤ Real.exp (c * (Real.log X) ^ q) := by
  set M := max |C| 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  obtain ⟨U₀, hU₀3, hU₀⟩ := exists_const_mul_log_rpow_le_rpow
    (C := (Real.log M + |p| + 1) / c) (p := 1) (q := q) hq
  refine ⟨max (Real.exp (max U₀ (Real.exp 1))) 3, le_max_right _ _, fun X hX => ?_⟩
  set u := Real.log X
  have hu_ge : max U₀ (Real.exp 1) ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hX)
    rwa [Real.log_exp] at h1
  have hu_exp : Real.exp 1 ≤ u := (le_max_right _ _).trans hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu_exp
  have hlogu_ge1 : 1 ≤ Real.log u := by
    have h2 := Real.log_le_log (Real.exp_pos 1) hu_exp
    rwa [Real.log_exp] at h2
  have h1 := hU₀ u ((le_max_left _ _).trans hu_ge)
  rw [Real.rpow_one] at h1
  have h2 : (Real.log M + |p| + 1) * Real.log u ≤ c * u ^ q := by
    have := (div_le_iff₀ hc).mp (by
      calc (Real.log M + |p| + 1) * Real.log u / c
          = (Real.log M + |p| + 1) / c * Real.log u := by ring
        _ ≤ u ^ q := h1)
    linarith
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h3 : Real.log M + p * Real.log u ≤ c * u ^ q := by
    have h4 : Real.log M ≤ Real.log M * Real.log u := le_mul_of_one_le_right hlogM_nn hlogu_ge1
    have h5 : p * Real.log u ≤ |p| * Real.log u :=
      mul_le_mul_of_nonneg_right (le_abs_self p) (by linarith)
    nlinarith
  have h4 : M * u ^ p ≤ Real.exp (c * u ^ q) := by
    rw [← Real.exp_log (mul_pos hM_pos (Real.rpow_pos_of_pos hu_pos p)),
      Real.log_mul hM_pos.ne' (Real.rpow_pos_of_pos hu_pos p).ne',
      Real.log_rpow hu_pos]
    exact Real.exp_le_exp.mpr h3
  have hC_le : C ≤ M := (le_abs_self C).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hu_pos.le p)).trans h4

lemma exists_short_interval_pow_le_two {C_j : ℝ} (hCj : 0 < C_j) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ j : ℕ,
      (j : ℝ) ≤ C_j * Real.sqrt (Real.log X) →
      (1 + (Real.log X) ^ (-100 : ℤ)) ^ j ≤ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set U : ℝ := max (C_j / Real.log 2 + 1) 2
  refine ⟨max (Real.exp U) 3, le_max_right _ _, fun X hX j hj => ?_⟩
  set u := Real.log X
  have huU : U ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos U) ((le_max_left _ _).trans hX)
    rwa [Real.log_exp] at h1
  have hu2 : 2 ≤ u := (le_max_right _ _).trans huU
  have hu_pos : 0 < u := by linarith
  have hstep : (j : ℝ) * (u ^ (-100 : ℤ)) ≤ Real.log 2 := by
    have hsqrt_le : Real.sqrt u ≤ u := by
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      nlinarith [Real.sqrt_nonneg u]
    have h1 : (j : ℝ) ≤ C_j * u := hj.trans (mul_le_mul_of_nonneg_left hsqrt_le hCj.le)
    have hu_pow : u ^ (2 : ℕ) ≤ u ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by linarith : 1 ≤ u) (by norm_num)
    have h2 : u ^ (-100 : ℤ) = (u ^ (100 : ℕ))⁻¹ := by
      rw [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [h2]
    have hCj_u : C_j / Real.log 2 ≤ u := by
      have : C_j / Real.log 2 + 1 ≤ U := le_max_left _ _
      linarith
    have hmul : C_j ≤ Real.log 2 * u := by
      have h := (div_le_iff₀ hlog2_pos).mp hCj_u
      linarith
    calc (j : ℝ) * (u ^ (100 : ℕ))⁻¹
        ≤ (C_j * u) * (u ^ (2 : ℕ))⁻¹ := by gcongr
      _ = C_j / u := by field_simp [hu_pos.ne']
      _ ≤ Real.log 2 := (div_le_iff₀ hu_pos).mpr hmul
  have h1 : 1 + u ^ (-100 : ℤ) ≤ Real.exp (u ^ (-100 : ℤ)) := by
    linarith [Real.add_one_le_exp (u ^ (-100 : ℤ))]
  calc (1 + u ^ (-100 : ℤ)) ^ j
      ≤ (Real.exp (u ^ (-100 : ℤ))) ^ j := pow_le_pow_left₀ (by positivity) h1 j
    _ = Real.exp ((j : ℝ) * u ^ (-100 : ℤ)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hstep
    _ = 2 := Real.exp_log two_pos

/-! ## Part 4: Single-Derivative Bad Interval Construction -/

private lemma bad_interval_for_deriv {X a b N M_r τ : ℝ} {j : ℕ}
    (hX : 0 < X) (hXa : X ≤ a) (_hab : a ≤ b) (hb2X : b ≤ 2 * X) (hj : 2 ≤ j)
    (hpow2 : ∀ t ∈ Set.Icc a b, t ^ (j - 1) ≤ 2 * X ^ (j - 1))
    (hM_pos : 0 < |M_r|) (hτ : 0 < τ) :
    ∃ bad : List (ℝ × ℝ),
      bad.length ≤ 1 ∧
      (∀ uv ∈ bad, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ 16 * X ^ j * τ / |M_r|) ∧
      (∀ t ∈ Set.Icc a b, (∀ uv ∈ bad, t ≤ uv.1 ∨ uv.2 ≤ t) →
        τ ≤ |N + M_r / t ^ (j - 1)|) := by
  classical
  let h : ℝ → ℝ := fun t => N + M_r / t ^ (j - 1)
  by_cases hex : ∃ t₀ ∈ Set.Icc a b, |h t₀| < τ
  · obtain ⟨t₀, ht₀, hht₀⟩ := hex
    set R : ℝ := 8 * X ^ j * τ / |M_r|
    have hR_pos : 0 < R := by positivity
    refine ⟨[(t₀ - R, t₀ + R)], by simp, ?_, ?_⟩
    · intro uv huv
      simp only [List.mem_singleton] at huv; subst huv
      refine ⟨by linarith, ?_⟩
      simp only [R]; linarith [show 2 * (8 * X ^ j * τ / |M_r|) = 16 * X ^ j * τ / |M_r| by ring]
    · intro t ht havoid
      have hsep : t ≤ t₀ - R ∨ t₀ + R ≤ t := havoid (t₀ - R, t₀ + R) (by simp)
      have habs_sep : R ≤ |t - t₀| := by
        rcases hsep with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      by_contra hlt
      push Not at hlt
      -- By MVT on `h` on `[min t t₀, max t t₀]`, `|h t - h t₀| ≥ (|M_r| / (4 X^j)) * |t - t₀|`.
      have hne : t ≠ t₀ := by
        intro heq; subst heq; rw [sub_self, abs_zero] at habs_sep; linarith
      set u := min t t₀
      set v := max t t₀
      have huv : u < v := by
        simp only [u, v]
        rcases lt_or_gt_of_ne hne with h1 | h2
        · rw [min_eq_left h1.le, max_eq_right h1.le]; exact h1
        · rw [min_eq_right h2.le, max_eq_left h2.le]; exact h2
      have hsub : Set.Icc u v ⊆ Set.Icc a b := by
        intro s hs
        exact ⟨le_trans (le_min ht.1 ht₀.1) hs.1, le_trans hs.2 (max_le ht.2 ht₀.2)⟩
      let h' : ℝ → ℝ := fun s => -(((j - 1 : ℕ) : ℝ) * M_r) / s ^ j
      have hh_deriv : ∀ s ∈ Set.Icc u v, HasDerivAt h (h' s) s := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hX hXa) (hsub hs).1
        have h1 : HasDerivAt (fun _ : ℝ => N) 0 s := hasDerivAt_const s N
        have h2 : HasDerivAt (fun x : ℝ => M_r / x ^ (j - 1)) (h' s) s := by
          refine ((hasDerivAt_const s M_r).div (hasDerivAt_pow (j - 1) s)
            (pow_ne_zero (j - 1) hs_pos.ne')).congr_deriv ?_
          have hpow : s ^ (j - 1) * s ^ (j - 1) = s ^ (j - 1 - 1) * s ^ j := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          simp only [h']
          field_simp [hs_pos.ne']
          simp only [zero_mul, zero_sub]
          calc -(M_r * ((j - 1 : ℕ) : ℝ) * s ^ (j - 1 - 1)) * s ^ j
              = -(M_r * ((j - 1 : ℕ) : ℝ)) * (s ^ (j - 1 - 1) * s ^ j) := by ring
            _ = -(M_r * ((j - 1 : ℕ) : ℝ)) * (s ^ (j - 1) * s ^ (j - 1)) := by rw [hpow]
            _ = -((s ^ (j - 1)) ^ 2 * M_r * ((j - 1 : ℕ) : ℝ)) := by ring
        exact (h1.add h2).congr_deriv (by simp)
      have hh_cont : ContinuousOn h (Set.Icc u v) :=
        fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h h' huv hh_cont
        (fun s hs => hh_deriv s (Set.Ioo_subset_Icc_self hs))
      have hξ_Icc : ξ ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hξ)
      have hξ_pos : 0 < ξ := lt_of_lt_of_le (lt_of_lt_of_le hX hXa) hξ_Icc.1
      have hξ_pow : ξ ^ j ≤ 4 * X ^ j := by
        have h1 : ξ ^ (j - 1) ≤ 2 * X ^ (j - 1) := hpow2 ξ hξ_Icc
        have h2 : ξ ≤ 2 * X := hξ_Icc.2.trans hb2X
        have hj_eq : j = (j - 1) + 1 := by omega
        rw [hj_eq, pow_succ, pow_succ]
        nlinarith [pow_nonneg hX.le (j - 1)]
      have hh'_ge : |M_r| / (4 * X ^ j) ≤ |h' ξ| := by
        simp only [h', abs_div, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j - 1)),
          abs_of_pos (pow_pos hξ_pos j)]
        have hj1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
        calc |M_r| / (4 * X ^ j) ≤ |M_r| / ξ ^ j :=
              div_le_div_of_nonneg_left hM_pos.le (pow_pos hξ_pos j) hξ_pow
          _ ≤ (((j - 1 : ℕ) : ℝ) * |M_r|) / ξ ^ j := by
              gcongr; exact le_mul_of_one_le_left hM_pos.le hj1
      have hdiff_eq : |h t - h t₀| = |h' ξ| * |t - t₀| := by
        have hvu : |h v - h u| = |h t - h t₀| := by
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp only [u, v, min_eq_left h1.le, max_eq_right h1.le, abs_sub_comm]
          · simp only [u, v, min_eq_right h2.le, max_eq_left h2.le]
        have hvu_len : v - u = |t - t₀| := by
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp only [u, v, min_eq_left h1.le, max_eq_right h1.le,
              abs_of_neg (sub_neg.mpr h1)]; ring
          · simp only [u, v, min_eq_right h2.le, max_eq_left h2.le,
              abs_of_pos (sub_pos.mpr h2)]
        have hpos : 0 < v - u := sub_pos.mpr huv
        have heq := (eq_div_iff hpos.ne').mp hslope
        rw [← hvu, ← hvu_len, ← heq, abs_mul, abs_of_pos hpos]
      have hlo : 2 * τ ≤ |h t - h t₀| := by
        rw [hdiff_eq]
        calc 2 * τ = (|M_r| / (4 * X ^ j)) * R := by
              simp only [R]; field_simp [hX.ne', hM_pos.ne']; ring
          _ ≤ |h' ξ| * |t - t₀| :=
              mul_le_mul hh'_ge habs_sep hR_pos.le (abs_nonneg _)
      have hhi : |h t - h t₀| < 2 * τ := by
        calc |h t - h t₀| ≤ |h t| + |h t₀| := abs_sub _ _
          _ < τ + τ := add_lt_add hlt hht₀
          _ = 2 * τ := by ring
      linarith
  · push Not at hex
    exact ⟨[], by simp, by simp, fun t ht _ => hex t ht⟩

/-! ## Part 5: Proposition 4.2 (Exponential Sums Over Integers) -/

private lemma prop4_2_deriv_bad_interval {X a b N M A C_j : ℝ} {j r R_max : ℕ}
    (hA : 1 ≤ A) (hX_pos : 0 < X) (hlogX_ge1000 : 1000 ≤ Real.log X)
    (hCj_log : 4 * C_j ^ 2 ≤ Real.log X)
    (hXa : X ≤ a) (hab : a ≤ b) (hb2X : b ≤ 2 * X) (hj : 2 ≤ j)
    (hj_bd : (j : ℝ) ≤ C_j * Real.sqrt (Real.log X))
    (hpow2 : ∀ t ∈ Set.Icc a b, t ^ (j - 1) ≤ 2 * X ^ (j - 1))
    (hR_max_le : (R_max : ℝ) ≤ Real.log X) (hr1 : 1 ≤ r) (hr_max : r ≤ R_max) :
    let F : ℝ := |N| / X + |M| / X ^ j
    let α : ℝ := (Real.log X) ^ (4 * A)
    let f : ℝ → ℝ := fun s => N / s + M / s ^ j
    ∃ bad_r : List (ℝ × ℝ),
      bad_r.length ≤ 1 ∧
      (∀ uv ∈ bad_r, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ 16 * X * (Real.log X) ^ (-3 * A)) ∧
      (∀ t ∈ Set.Icc a b, (∀ uv ∈ bad_r, t ≤ uv.1 ∨ uv.2 ≤ t) →
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F) := by
  intro F α f
  have hlogX_pos : 0 < Real.log X := by linarith
  have hF_nn : 0 ≤ F := by positivity
  set c_r : ℝ := (((r + j - 1).choose (j - 1) : ℕ) : ℝ)
  set M_r : ℝ := c_r * M
  have ⟨hc_ge1_nat, hc_le_pow⟩ := choose_add_sub_bounds r j (by omega)
  have hc_ge1 : (1 : ℝ) ≤ c_r := by dsimp only [c_r]; exact_mod_cast hc_ge1_nat
  have hcr_le : c_r ≤ (Real.log X) ^ (2 * r) := by
    have hj_le : (j : ℝ) ≤ Real.log X := by
      have hsqrt_le : C_j * Real.sqrt (Real.log X) ≤ Real.log X := by
        have hsq : (C_j * Real.sqrt (Real.log X)) ^ 2 = C_j ^ 2 * Real.log X := by
          rw [mul_pow, Real.sq_sqrt hlogX_pos.le]
        have h1 : C_j ^ 2 * Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
        nlinarith [Real.sqrt_nonneg (Real.log X)]
      exact hj_bd.trans hsqrt_le
    have hrj : ((r + j : ℕ) : ℝ) ≤ (Real.log X) ^ (2 : ℕ) := by
      have hr_le : (r : ℝ) ≤ Real.log X := (Nat.cast_le.mpr hr_max).trans hR_max_le
      rw [Nat.cast_add]; nlinarith
    calc c_r ≤ ((r + j : ℕ) : ℝ) ^ r := hc_le_pow
      _ ≤ ((Real.log X) ^ (2 : ℕ)) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hrj r
      _ = (Real.log X) ^ (2 * r) := by rw [← pow_mul]
  have hpow_eq : X * X ^ (j - 1) = X ^ j := by
    have : j = (j - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hupper : ∀ t ∈ Set.Icc a b,
      (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hX_pos hXa) ht.1
    rw [scaled_iteratedDeriv_phase (by omega) r ht_pos]
    have hXt : X ≤ t := hXa.trans ht.1
    have h1 : (1 / t) * |N + M_r / t ^ (j - 1)| ≤ c_r * F := by
      have htri : |N + M_r / t ^ (j - 1)| ≤ |N| + c_r * |M| / X ^ (j - 1) := by
        have hMr_abs : |M_r| = c_r * |M| := by
          simp only [M_r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c_r)]
        calc |N + M_r / t ^ (j - 1)|
            ≤ |N| + |M_r / t ^ (j - 1)| := abs_add_le _ _
          _ = |N| + (c_r * |M|) / t ^ (j - 1) := by
              rw [abs_div, abs_of_pos (pow_pos ht_pos (j - 1)), hMr_abs]
          _ ≤ |N| + (c_r * |M|) / X ^ (j - 1) := by gcongr
      have hN_le : |N| / X ≤ c_r * (|N| / X) := le_mul_of_one_le_left (by positivity) hc_ge1
      calc (1 / t) * |N + M_r / t ^ (j - 1)|
          ≤ (1 / X) * (|N| + c_r * |M| / X ^ (j - 1)) := by gcongr
        _ = |N| / X + c_r * (|M| / (X * X ^ (j - 1))) := by ring
        _ = |N| / X + c_r * (|M| / X ^ j) := by rw [hpow_eq]
        _ ≤ c_r * (|N| / X) + c_r * (|M| / X ^ j) := by linarith
        _ = c_r * F := by simp only [F]; ring
    have hcr_α : c_r ≤ α ^ (r ^ 3 : ℕ) := by
      calc c_r ≤ (Real.log X) ^ (2 * r) := hcr_le
        _ = (Real.log X) ^ ((2 * r : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (Real.log X) ^ (4 * A * ((r ^ 3 : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            have hr3 : (r : ℝ) ≤ ((r ^ 3 : ℕ) : ℝ) := by
              have : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
              exact_mod_cast this
            rw [Nat.cast_mul, Nat.cast_ofNat]
            nlinarith
        _ = α ^ (r ^ 3 : ℕ) := by
            simp only [α]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]
    exact h1.trans (mul_le_mul_of_nonneg_right hcr_α hF_nn)
  have hα_neg_le : α ^ (-(r ^ 3 : ℤ)) ≤ (Real.log X) ^ (-4 * A) := by
    have h1 : α ^ (-(r ^ 3 : ℤ)) = (Real.log X) ^ (-(4 * A * ((r ^ 3 : ℕ) : ℝ))) := by
      rw [show (-(r ^ 3 : ℤ)) = -((r ^ 3 : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast]
      simp only [α, ← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le,
        Real.rpow_neg hlogX_pos.le]
    rw [h1]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hr3 : (1 : ℝ) ≤ ((r ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r (by omega)
      exact_mod_cast this
    nlinarith
  by_cases hcase : |M_r| ≤ |N| * X ^ (j - 1) / 2
  · refine ⟨[], by simp, by simp, fun t ht _ => ⟨?_, hupper t ht⟩⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hX_pos hXa) ht.1
    rw [scaled_iteratedDeriv_phase (by omega) r ht_pos]
    have ht_le : t ≤ 2 * X := ht.2.trans hb2X
    have hXt : X ≤ t := hXa.trans ht.1
    have hM_term : |M_r / t ^ (j - 1)| ≤ |N| / 2 := by
      rw [abs_div, abs_of_pos (pow_pos ht_pos (j - 1))]
      calc |M_r| / t ^ (j - 1) ≤ |M_r| / X ^ (j - 1) := by gcongr
        _ ≤ (|N| * X ^ (j - 1) / 2) / X ^ (j - 1) := by gcongr
        _ = |N| / 2 := by field_simp [hX_pos.ne']
    have htri : |N| / 2 ≤ |N + M_r / t ^ (j - 1)| := by
      have h := abs_add_le (N + M_r / t ^ (j - 1)) (-(M_r / t ^ (j - 1)))
      simp only [add_neg_cancel_right, abs_neg] at h
      linarith
    have hM_le_N : |M| / X ^ j ≤ |N| / (2 * X) := by
      have hM_le_Mr : |M| ≤ |M_r| := by
        simp only [M_r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c_r)]
        exact le_mul_of_one_le_left (abs_nonneg _) hc_ge1
      rw [← hpow_eq]
      calc |M| / (X * X ^ (j - 1)) ≤ (|N| * X ^ (j - 1) / 2) / (X * X ^ (j - 1)) := by
            gcongr; linarith
        _ = |N| / (2 * X) := by field_simp [hX_pos.ne']
    have hN_ge : 2 * F / 3 ≤ |N| / X := by
      have hhalf : |N| / (2 * X) = (|N| / X) / 2 := by ring
      simp only [F]; linarith
    have h6 : α ^ (-(r ^ 3 : ℤ)) ≤ 1 / 6 := by
      refine hα_neg_le.trans ?_
      have h4 : (Real.log X) ^ (-4 * A) ≤ (Real.log X) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      refine h4.trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc α ^ (-(r ^ 3 : ℤ)) * F ≤ (1 / 6) * F := mul_le_mul_of_nonneg_right h6 hF_nn
      _ ≤ (1 / 4) * (|N| / X) := by linarith
      _ = (1 / (2 * X)) * (|N| / 2) := by ring
      _ ≤ (1 / t) * |N + M_r / t ^ (j - 1)| := by gcongr
  · push Not at hcase
    have hMr_pos : 0 < |M_r| := lt_of_le_of_lt (by positivity) hcase
    set τ : ℝ := (|M_r| / X ^ (j - 1)) * (Real.log X) ^ (-3 * A)
    have hτ_pos : 0 < τ := by positivity
    obtain ⟨bad_r, hlen_r, hbad_r_spec, hbad_r_ge⟩ :=
      bad_interval_for_deriv (N := N) hX_pos hXa hab hb2X hj hpow2 hMr_pos hτ_pos
    have hlen_eq : 16 * X ^ j * τ / |M_r| = 16 * X * (Real.log X) ^ (-3 * A) := by
      simp only [τ, ← hpow_eq]
      field_simp [hX_pos.ne', hMr_pos.ne']
    refine ⟨bad_r, hlen_r, fun uv huv => ⟨(hbad_r_spec uv huv).1,
      (hbad_r_spec uv huv).2.trans hlen_eq.le⟩, fun t ht havoid => ⟨?_, hupper t ht⟩⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hX_pos hXa) ht.1
    rw [scaled_iteratedDeriv_phase (by omega) r ht_pos]
    have ht_le : t ≤ 2 * X := ht.2.trans hb2X
    have hMr_ge : F / 3 ≤ |M_r| / X ^ j := by
      have h1 : |N| / X ≤ 2 * (|M_r| / X ^ j) := by
        rw [← hpow_eq]
        have hdiv : |N| * X ^ (j - 1) / (2 * (X * X ^ (j - 1))) < |M_r| / (X * X ^ (j - 1)) := by
          have := div_lt_div_of_pos_right hcase (mul_pos hX_pos (pow_pos hX_pos (j - 1)))
          simpa [div_div] using this
        have hsimp : |N| * X ^ (j - 1) / (2 * (X * X ^ (j - 1))) = |N| / (2 * X) := by
          field_simp [hX_pos.ne']
        have hhalf : |N| / (2 * X) = (|N| / X) / 2 := by ring
        rw [hsimp, hhalf] at hdiv
        linarith
      have h2 : |M| / X ^ j ≤ |M_r| / X ^ j := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simp only [M_r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c_r)]
        exact le_mul_of_one_le_left (abs_nonneg _) hc_ge1
      simp only [F]; linarith
    have h6log : α ^ (-(r ^ 3 : ℤ)) ≤ (1 / 6) * (Real.log X) ^ (-3 * A) := by
      refine hα_neg_le.trans ?_
      have hsplit : (Real.log X) ^ (-4 * A) = (Real.log X) ^ (-A) * (Real.log X) ^ (-3 * A) := by
        rw [← Real.rpow_add hlogX_pos]; congr 1; ring
      rw [hsplit]
      gcongr
      have hle1 : (Real.log X) ^ (-A) ≤ (Real.log X) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      refine hle1.trans ?_
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    calc α ^ (-(r ^ 3 : ℤ)) * F
        ≤ ((1 / 6) * (Real.log X) ^ (-3 * A)) * F := mul_le_mul_of_nonneg_right h6log hF_nn
      _ = (1 / 2) * (F / 3) * (Real.log X) ^ (-3 * A) := by ring
      _ ≤ (1 / 2) * (|M_r| / X ^ j) * (Real.log X) ^ (-3 * A) := by gcongr
      _ = (1 / (2 * X)) * τ := by simp only [τ, ← hpow_eq]; field_simp [hX_pos.ne']
      _ ≤ (1 / t) * |N + M_r / t ^ (j - 1)| := by gcongr; exact hbad_r_ge t ht havoid

private lemma prop4_2_vinogradov_subinterval {C_vin ε' A X F p q : ℝ} {f : ℝ → ℝ}
    (hVin_bound : ∀ (X F α a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → X ^ (4 : ℕ) ≤ F → 1 ≤ α → X ≤ a → a ≤ b → b ≤ 2 * X →
      (∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
        ∀ t ∈ Set.Icc a b,
          α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
          (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F) →
      ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc a b) →
      Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤
        C_vin * α * X *
          Real.exp (-((2 : ℝ) ^ (-18 : ℤ)) * (Real.log X) ^ 3 / (Real.log F) ^ 2))
    (hC_vin_pos : 0 < C_vin) (hA : 1 ≤ A) (hX2 : 2 ≤ X) (hlogX_ge1000 : 1000 ≤ Real.log X)
    (hF_big : X ^ (4 : ℕ) ≤ F) (hlogF_le : Real.log F ≤ 2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε'))
    (hp_geX : X ≤ p) (hpq : p ≤ q) (hq_le2X : q ≤ 2 * X)
    (hU_bd : 16001 * A * Real.log (Real.log X) ≤ (Real.log X) ^ (2 * ε'))
    (hdecay : C_vin * (Real.log X) ^ (5 * A + 2) ≤
      Real.exp ((2 : ℝ) ^ (-20 : ℤ) * (Real.log X) ^ (2 * ε')))
    (hcd : ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc p q))
    (hderiv : ∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
      ∀ t ∈ Set.Icc p q,
        ((Real.log X) ^ (4 * A)) ^ (-(r ^ 3 : ℤ)) * F ≤
          (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤
          ((Real.log X) ^ (4 * A)) ^ (r ^ 3 : ℕ) * F) :
    ‖∑ n ∈ Finset.Icc ⌈p⌉₊ ⌊q⌋₊, eChar (f n)‖ ≤ 45 * X * (Real.log X) ^ (-A - 1) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  set α : ℝ := (Real.log X) ^ (4 * A)
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow (by linarith) (by positivity)
  have hlogF_pos : 0 < Real.log F := Real.log_pos (by
    have : (2 : ℝ) ^ (4 : ℕ) ≤ X ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hX2 4
    linarith)
  have hlogF_sq : (Real.log F) ^ 2 ≤ 4 * (Real.log X) ^ (3 - 2 * ε') := by
    calc (Real.log F) ^ 2 ≤ (2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε')) ^ 2 :=
          pow_le_pow_left₀ hlogF_pos.le hlogF_le 2
      _ = 4 * ((Real.log X) ^ ((3 : ℝ) / 2 - ε')) ^ (2 : ℕ) := by ring
      _ = 4 * (Real.log X) ^ (3 - 2 * ε') := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 2; ring
  have hvin_cond : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ) := by
    have hlogα : Real.log α = 4 * A * Real.log (Real.log X) := by
      simp only [α, Real.log_rpow hlogX_pos]
    have hloglog_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
    have hstrict : 16000 * A * Real.log (Real.log X) < (Real.log X) ^ (2 * ε') := by
      have : 0 < A * Real.log (Real.log X) := by positivity
      linarith
    have hpow_div : (Real.log X) ^ (3 - 2 * ε') / (Real.log X) ^ (3 : ℕ) =
        ((Real.log X) ^ (2 * ε'))⁻¹ := by
      rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_sub hlogX_pos,
        show (3 - 2 * ε') - ((3 : ℕ) : ℝ) = -(2 * ε') by push_cast; ring,
        Real.rpow_neg hlogX_pos.le]
    rw [hlogα]
    calc 4 * A * Real.log (Real.log X) * (Real.log F) ^ 2 / (Real.log X) ^ 3
        ≤ 4 * A * Real.log (Real.log X) * (4 * (Real.log X) ^ (3 - 2 * ε')) /
            (Real.log X) ^ 3 := by gcongr
      _ = 16 * A * Real.log (Real.log X) *
            ((Real.log X) ^ (3 - 2 * ε') / (Real.log X) ^ (3 : ℕ)) := by ring
      _ = 16 * A * Real.log (Real.log X) / (Real.log X) ^ (2 * ε') := by
          rw [hpow_div, div_eq_mul_inv]
      _ < (10 : ℝ) ^ (-3 : ℤ) := by
          rw [show (10 : ℝ) ^ (-3 : ℤ) = (1000 : ℝ)⁻¹ by norm_num,
            div_lt_iff₀ (Real.rpow_pos_of_pos hlogX_pos _)]
          linarith
  have hvin := hVin_bound X F α p q f hX2 hF_big hα_ge1 hp_geX hpq hq_le2X hderiv hcd hvin_cond
  have hexp_decay : Real.exp (-((2 : ℝ) ^ (-18 : ℤ)) * (Real.log X) ^ 3 / (Real.log F) ^ 2) ≤
      Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε')) := by
    refine Real.exp_le_exp.mpr ?_
    have hratio : (Real.log X) ^ (2 * ε') / 4 ≤ (Real.log X) ^ 3 / (Real.log F) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (pow_pos hlogF_pos 2)]
      calc (Real.log X) ^ (2 * ε') * (Real.log F) ^ 2
          ≤ (Real.log X) ^ (2 * ε') * (4 * (Real.log X) ^ (3 - 2 * ε')) := by gcongr
        _ = 4 * ((Real.log X) ^ (2 * ε') * (Real.log X) ^ (3 - 2 * ε')) := by ring
        _ = 4 * (Real.log X) ^ 3 := by
            rw [← Real.rpow_add hlogX_pos,
              show 2 * ε' + (3 - 2 * ε') = ((3 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
        _ = (Real.log X) ^ 3 * 4 := mul_comm _ _
    have h220 : (2 : ℝ) ^ (-20 : ℤ) = (2 : ℝ) ^ (-18 : ℤ) / 4 := by norm_num
    calc -((2 : ℝ) ^ (-18 : ℤ)) * (Real.log X) ^ 3 / (Real.log F) ^ 2
        = -((2 : ℝ) ^ (-18 : ℤ)) * ((Real.log X) ^ 3 / (Real.log F) ^ 2) := by ring
      _ ≤ -((2 : ℝ) ^ (-18 : ℤ)) * ((Real.log X) ^ (2 * ε') / 4) := by
          nlinarith [hratio, show (0 : ℝ) < (2 : ℝ) ^ (-18 : ℤ) by positivity]
      _ = -((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε') := by rw [h220]; ring
  have hCvin_decay :
      C_vin * α * Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε')) ≤
        (Real.log X) ^ (-A - 1) := by
    have h1 : C_vin * (Real.log X) ^ (5 * A + 1) ≤
        Real.exp ((2 : ℝ) ^ (-20 : ℤ) * (Real.log X) ^ (2 * ε')) := by
      refine le_trans ?_ hdecay
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC_vin_pos.le
    have hrew : C_vin * α = C_vin * (Real.log X) ^ (5 * A + 1) * (Real.log X) ^ (-A - 1) := by
      simp only [α]; rw [mul_assoc, ← Real.rpow_add hlogX_pos]; congr 2; ring
    rw [hrew, mul_assoc, mul_comm ((Real.log X) ^ (-A - 1)), ← mul_assoc]
    have hle1 : C_vin * (Real.log X) ^ (5 * A + 1) *
        Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε')) ≤ 1 := by
      rw [show -((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε') =
        -((2 : ℝ) ^ (-20 : ℤ) * (Real.log X) ^ (2 * ε')) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h1
    calc C_vin * (Real.log X) ^ (5 * A + 1) *
          Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε')) * (Real.log X) ^ (-A - 1)
        ≤ 1 * (Real.log X) ^ (-A - 1) := by gcongr
      _ = (Real.log X) ^ (-A - 1) := one_mul _
  calc ‖∑ n ∈ Finset.Icc ⌈p⌉₊ ⌊q⌋₊, eChar (f n)‖
      ≤ C_vin * α * X *
          Real.exp (-((2 : ℝ) ^ (-18 : ℤ)) * (Real.log X) ^ 3 / (Real.log F) ^ 2) := hvin
    _ ≤ C_vin * α * X *
          Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε')) := by gcongr
    _ = X * (C_vin * α *
          Real.exp (-((2 : ℝ) ^ (-20 : ℤ)) * (Real.log X) ^ (2 * ε'))) := by ring
    _ ≤ X * (Real.log X) ^ (-A - 1) := by gcongr
    _ ≤ 45 * X * (Real.log X) ^ (-A - 1) := by
        have : 0 ≤ X * (Real.log X) ^ (-A - 1) := by positivity
        linarith

private lemma prop4_2_weyl_subinterval {A X F p q : ℝ} {f : ℝ → ℝ}
    (hA : 1 ≤ A) (hX2 : 2 ≤ X) (hlogX_ge1000 : 1000 ≤ Real.log X)
    (hF_small : (Real.log X) ^ (6000 * A) ≤ F) (hF_lt : F < X ^ (4 : ℕ))
    (hp_geX : X ≤ p) (hpq : p ≤ q) (hq_le2X : q ≤ 2 * X)
    (hcard_pq : ((Finset.Icc ⌈p⌉₊ ⌊q⌋₊).card : ℝ) ≤ 2 * X)
    (hX4_bd : 100 * (Real.log X) ^ (129 * A + 2) ≤ X ^ ((1 : ℝ) / 40))
    (hf_cd : ∀ t ∈ Set.Icc p q, ContDiffAt ℝ 5 f t)
    (hf5 : ∀ t ∈ Set.Icc p q,
      ((Real.log X) ^ (4 * A)) ^ (-(5 ^ 3 : ℤ)) * F ≤
        (t ^ 5 / ((5 : ℕ).factorial : ℝ)) * |iteratedDeriv 5 f t| ∧
      (t ^ 5 / ((5 : ℕ).factorial : ℝ)) * |iteratedDeriv 5 f t| ≤
        ((Real.log X) ^ (4 * A)) ^ (5 ^ 3 : ℕ) * F) :
    ‖∑ n ∈ Finset.Icc ⌈p⌉₊ ⌊q⌋₊, eChar (f n)‖ ≤ 45 * X * (Real.log X) ^ (-A - 1) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  set α : ℝ := (Real.log X) ^ (4 * A)
  have hα_ge1 : 1 ≤ α := Real.one_le_rpow (by linarith) (by positivity)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF_small
  by_cases hne : ⌈p⌉₊ ≤ ⌊q⌋₊
  · set M_n := ⌈p⌉₊
    set N_n := ⌊q⌋₊
    have hsub_pq : Set.Icc (M_n : ℝ) (N_n : ℝ) ⊆ Set.Icc p q := fun t ht =>
      ⟨(Nat.le_ceil p).trans ht.1, ht.2.trans (Nat.floor_le (by linarith))⟩
    set lam₅ : ℝ := 15 / 4 * α ^ (-125 : ℤ) * (F / X ^ (5 : ℕ))
    set eta₅ : ℝ := 32 * α ^ (250 : ℕ)
    have hlam5_pos : 0 < lam₅ := by positivity
    have heta5_ge1 : 1 ≤ eta₅ := by
      have : 1 ≤ α ^ (250 : ℕ) := one_le_pow₀ hα_ge1
      simp only [eta₅]; linarith
    have hα_neg125 : α ^ (-125 : ℤ) = (α ^ (125 : ℕ))⁻¹ := by
      rw [show (-125 : ℤ) = -((125 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hf5_bounds : ∀ t ∈ Set.Icc (M_n : ℝ) (N_n : ℝ),
        lam₅ ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta₅ * lam₅ := by
      intro t ht
      have ht_pq : t ∈ Set.Icc p q := hsub_pq ht
      have h5 := hf5 t ht_pq
      have ht_geX : X ≤ t := hp_geX.trans ht_pq.1
      have ht_le2X : t ≤ 2 * X := ht_pq.2.trans hq_le2X
      have ht5_pos : 0 < t ^ (5 : ℕ) := pow_pos (lt_of_lt_of_le hX_pos ht_geX) 5
      have h5fac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
      rw [h5fac] at h5
      have h5lo : 120 * α ^ (-125 : ℤ) * F / t ^ (5 : ℕ) ≤ |iteratedDeriv 5 f t| := by
        rw [div_le_iff₀ ht5_pos]
        have hmul := h5.1
        have : t ^ 5 / 120 * |iteratedDeriv 5 f t| * 120 = |iteratedDeriv 5 f t| * t ^ 5 := by ring
        have h125 : -(5 ^ 3 : ℤ) = (-125 : ℤ) := by norm_num
        rw [h125] at hmul
        nlinarith
      have h5hi : |iteratedDeriv 5 f t| ≤ 120 * α ^ (125 : ℕ) * F / t ^ (5 : ℕ) := by
        rw [le_div_iff₀ ht5_pos]
        have hmul := h5.2
        have h125 : (5 : ℕ) ^ 3 = 125 := by norm_num
        rw [h125] at hmul
        nlinarith
      constructor
      · refine le_trans ?_ h5lo
        have ht5_le : t ^ (5 : ℕ) ≤ 32 * X ^ (5 : ℕ) := by
          calc t ^ (5 : ℕ) ≤ (2 * X) ^ (5 : ℕ) := pow_le_pow_left₀ (by linarith) ht_le2X 5
            _ = 32 * X ^ (5 : ℕ) := by ring
        calc lam₅ = 120 * α ^ (-125 : ℤ) * F / (32 * X ^ (5 : ℕ)) := by simp only [lam₅]; ring
          _ ≤ 120 * α ^ (-125 : ℤ) * F / t ^ (5 : ℕ) := by gcongr
      · refine h5hi.trans ?_
        have hX5_le : X ^ (5 : ℕ) ≤ t ^ (5 : ℕ) := pow_le_pow_left₀ hX_pos.le ht_geX 5
        calc 120 * α ^ (125 : ℕ) * F / t ^ (5 : ℕ)
            ≤ 120 * α ^ (125 : ℕ) * F / X ^ (5 : ℕ) := by gcongr
          _ = eta₅ * lam₅ := by
              simp only [eta₅, lam₅, hα_neg125]
              field_simp [hα_pos.ne', hX_pos.ne']
              ring
    have hweyl := weyl_fifth_deriv (M := M_n) (N := N_n) (L_max := 2 * X) hlam5_pos heta5_ge1
      (by linarith) hcard_pq (fun t ht => hf_cd t (hsub_pq ht)) hf5_bounds
    have heta_bd : eta₅ ^ ((1 : ℝ) / 8) ≤ 2 * α ^ (32 : ℕ) := by
      simp only [eta₅]
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast α 250,
        ← Real.rpow_mul hα_pos.le]
      have h32 : (32 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
        have h8 : ((32 : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) ≤ 2 ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) h8
      have hαpow : α ^ (((250 : ℕ) : ℝ) * (1 / 8)) ≤ α ^ (32 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hα_ge1 (by norm_num)
      exact mul_le_mul h32 hαpow (by positivity) (by norm_num)
    have hlam_bd : lam₅ ^ ((1 : ℝ) / 40) ≤ 2 * X ^ (-(1 : ℝ) / 40) := by
      have hlam_le : lam₅ ≤ 4 * X ^ (-1 : ℤ) := by
        have hαn : α ^ (-125 : ℤ) ≤ 1 := by
          rw [hα_neg125]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hα_ge1)
        have hFX : F / X ^ (5 : ℕ) ≤ X ^ (-1 : ℤ) := by
          rw [zpow_neg_one, div_le_iff₀ (pow_pos hX_pos 5)]
          have : X⁻¹ * X ^ (5 : ℕ) = X ^ (4 : ℕ) := by field_simp [hX_pos.ne']
          linarith
        calc lam₅ = 15 / 4 * α ^ (-125 : ℤ) * (F / X ^ (5 : ℕ)) := rfl
          _ ≤ 4 * 1 * X ^ (-1 : ℤ) := by gcongr; norm_num
          _ = 4 * X ^ (-1 : ℤ) := by ring
      calc lam₅ ^ ((1 : ℝ) / 40) ≤ (4 * X ^ (-1 : ℤ)) ^ ((1 : ℝ) / 40) :=
            Real.rpow_le_rpow hlam5_pos.le hlam_le (by norm_num)
        _ = 4 ^ ((1 : ℝ) / 40) * (X ^ (-1 : ℤ)) ^ ((1 : ℝ) / 40) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * X ^ (-(1 : ℝ) / 40) := by
            have h4 : (4 : ℝ) ^ ((1 : ℝ) / 40) ≤ 2 := by
              have h40 : ((4 : ℝ) ^ ((1 : ℝ) / 40)) ^ (40 : ℕ) ≤ 2 ^ (40 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              exact le_of_pow_le_pow_left₀ (by norm_num : 40 ≠ 0) (by norm_num) h40
            have hx : (X ^ (-1 : ℤ)) ^ ((1 : ℝ) / 40) = X ^ (-(1 : ℝ) / 40) := by
              rw [zpow_neg_one, ← Real.rpow_neg_one, ← Real.rpow_mul hX_pos.le]; congr 1; ring
            rw [hx]; gcongr
    have hF_bd : (lam₅ * (2 * X) ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) ≤
        α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40) := by
      have hprod : lam₅ * (2 * X) ^ (5 : ℕ) = 120 * α ^ (-125 : ℤ) * F := by
        simp only [lam₅]; field_simp [hX_pos.ne']; ring
      rw [hprod]
      have hge : α ^ (-125 : ℤ) * F ≤ 120 * α ^ (-125 : ℤ) * F := by
        have : 0 ≤ α ^ (-125 : ℤ) * F := by positivity
        linarith
      calc (120 * α ^ (-125 : ℤ) * F) ^ (-(1 : ℝ) / 40)
          ≤ (α ^ (-125 : ℤ) * F) ^ (-(1 : ℝ) / 40) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
        _ = (α ^ (-125 : ℤ)) ^ (-(1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) :=
            Real.mul_rpow (by positivity) hF_pos.le
        _ ≤ α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40) := by
            gcongr
            rw [hα_neg125, ← Real.rpow_natCast α 125, ← Real.rpow_neg hα_pos.le,
              ← Real.rpow_mul hα_pos.le, ← Real.rpow_natCast α 4]
            exact Real.rpow_le_rpow_of_exponent_le hα_ge1 (by norm_num)
    have hw1 : 10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (2 * X ^ (-(1 : ℝ) / 40)) ≤
        X * (Real.log X) ^ (-A - 1) := by
      have hα32 : α ^ (32 : ℕ) = (Real.log X) ^ (128 * A) := by
        simp only [α, ← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
      have h80 : 80 * (Real.log X) ^ (129 * A + 1) ≤ X ^ ((1 : ℝ) / 40) := by
        calc 80 * (Real.log X) ^ (129 * A + 1)
            ≤ 100 * (Real.log X) ^ (129 * A + 2) := by
              have h1 : (Real.log X) ^ (129 * A + 1) ≤ (Real.log X) ^ (129 * A + 2) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have hnn : 0 ≤ (Real.log X) ^ (129 * A + 1) := by positivity
              nlinarith
          _ ≤ X ^ ((1 : ℝ) / 40) := hX4_bd
      have hdiv : 80 * (Real.log X) ^ (128 * A) * X ^ (-(1 : ℝ) / 40) ≤
          (Real.log X) ^ (-A - 1) := by
        rw [show (-(1 : ℝ) / 40) = -((1 : ℝ) / 40) by ring, Real.rpow_neg hX_pos.le,
          ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]
        have hmul : 80 * (Real.log X) ^ (129 * A + 1) * (Real.log X) ^ (-A - 1) =
            80 * (Real.log X) ^ (128 * A) := by
          rw [mul_assoc, ← Real.rpow_add hlogX_pos]; congr 2; ring
        rw [← hmul, mul_comm ((Real.log X) ^ (-A - 1))]
        exact mul_le_mul_of_nonneg_right h80 (by positivity)
      calc 10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (2 * X ^ (-(1 : ℝ) / 40))
          = X * (80 * (Real.log X) ^ (128 * A) * X ^ (-(1 : ℝ) / 40)) := by rw [hα32]; ring
        _ ≤ X * (Real.log X) ^ (-A - 1) := by gcongr
    have hw2 : 10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40)) ≤
        40 * X * (Real.log X) ^ (-A - 1) := by
      have hα36 : α ^ (32 : ℕ) * α ^ (4 : ℕ) = (Real.log X) ^ (144 * A) := by
        rw [← pow_add]; simp only [α, ← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]
        congr 1; ring
      have hFpow : F ^ (-(1 : ℝ) / 40) ≤ (Real.log X) ^ (-150 * A) := by
        calc F ^ (-(1 : ℝ) / 40)
            ≤ ((Real.log X) ^ (6000 * A)) ^ (-(1 : ℝ) / 40) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hF_small (by norm_num)
          _ = (Real.log X) ^ (-150 * A) := by
              rw [← Real.rpow_mul hlogX_pos.le]; congr 1; ring
      have hprod : (Real.log X) ^ (144 * A) * (Real.log X) ^ (-150 * A) ≤
          (Real.log X) ^ (-A - 1) := by
        rw [← Real.rpow_add hlogX_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc 10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40))
          = 40 * X * ((α ^ (32 : ℕ) * α ^ (4 : ℕ)) * F ^ (-(1 : ℝ) / 40)) := by ring
        _ = 40 * X * ((Real.log X) ^ (144 * A) * F ^ (-(1 : ℝ) / 40)) := by rw [hα36]
        _ ≤ 40 * X * ((Real.log X) ^ (144 * A) * (Real.log X) ^ (-150 * A)) := by gcongr
        _ ≤ 40 * X * (Real.log X) ^ (-A - 1) := by gcongr
    calc ‖∑ n ∈ Finset.Icc M_n N_n, eChar (f n)‖
        ≤ 10 * eta₅ ^ ((1 : ℝ) / 8) * (2 * X) *
            (lam₅ ^ ((1 : ℝ) / 40) + (lam₅ * (2 * X) ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := hweyl
      _ ≤ 10 * (2 * α ^ (32 : ℕ)) * (2 * X) *
            (2 * X ^ (-(1 : ℝ) / 40) + α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40)) := by gcongr
      _ = 10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (2 * X ^ (-(1 : ℝ) / 40)) +
          10 * (2 * α ^ (32 : ℕ)) * (2 * X) * (α ^ (4 : ℕ) * F ^ (-(1 : ℝ) / 40)) := by ring
      _ ≤ X * (Real.log X) ^ (-A - 1) + 40 * X * (Real.log X) ^ (-A - 1) := add_le_add hw1 hw2
      _ ≤ 45 * X * (Real.log X) ^ (-A - 1) := by
          have : 0 ≤ X * (Real.log X) ^ (-A - 1) := by positivity
          linarith
  · rw [Finset.Icc_eq_empty hne, Finset.sum_empty, norm_zero]; positivity

/-- **Proposition 4.2** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335):
exponential sum bound for `e(N / n + M / n ^ j)` over short intervals
`[a, b] ⊆ [X, X + X / (log X)^100]`. -/
theorem proposition4_2 (hVin : VinogradovExpSum) :
    ∀ (ε A K C_j : ℝ), 0 < ε → 1 ≤ A → 0 < K → 0 < C_j →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X a b N M : ℝ) (j : ℕ),
          2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
          2 ≤ j → (j : ℝ) ≤ C_j * Real.sqrt (Real.log X) →
          |N| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
          |M| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
          let F := |N| / X + |M| / X ^ j
          ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
            C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
              (Real.log X) ^ (-A)) := by
  intro ε A K C_j hε hA hK hCj
  obtain ⟨C_vin, hC_vin_pos, hVin_bound⟩ := hVin
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  -- Collect all large-`X` thresholds depending only on `ε, A, K, C_j, C_vin`.
  obtain ⟨X₁, hX₁3, hX₁⟩ := exists_short_interval_pow_le_two hCj
  obtain ⟨X₂, hX₂3, hX₂⟩ := exists_log_pow_le_exp_rpow (C := max (2 * K) 1) (p := 0)
    (q := (3 : ℝ) / 2 - ε') (c := 1) (by linarith) one_pos
  obtain ⟨U_vin, hU_vin3, hU_vin⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 16001 * A) (p := 1) (q := 2 * ε') (by positivity)
  obtain ⟨X₃, hX₃3, hX₃⟩ := exists_log_pow_le_exp_rpow
    (C := C_vin) (p := 5 * A + 2) (q := 2 * ε') (c := (2 : ℝ) ^ (-20 : ℤ))
    (by positivity) (by positivity)
  obtain ⟨X₄, hX₄3, hX₄⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 100) (p := 129 * A + 2) (q := (1 : ℝ) / 40) (by norm_num)
  obtain ⟨X₅, hX₅3, hX₅⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 1) (p := 3 * A) (q := 1) one_pos
  set U₀ : ℝ := max (max U_vin (1000 + 4 * C_j ^ 2)) (Real.exp 2)
  set X₀ : ℝ := max (max (max X₁ X₂) (max X₃ X₄)) (max X₅ (Real.exp U₀))
  have hX₀3 : 3 ≤ X₀ := by
    exact le_trans hX₁3 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_small : ℝ := (1 / (Real.log 2) ^ (100 : ℕ) + 2) * (Real.log X₀) ^ A
  set C : ℝ := max 200 C_small
  refine ⟨C, by positivity, fun X a b N M j hX2 hXa hab hb hj hj_bd hN hM => ?_⟩
  intro F
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_nn : 0 ≤ F := by positivity
  -- Case 0: small `X < X₀` (trivial cardinality bound).
  by_cases hX_small : X < X₀
  · have hlog_le : Real.log X ≤ Real.log X₀ := Real.log_le_log hX_pos hX_small.le
    have hlog2_le : Real.log 2 ≤ Real.log X := Real.log_le_log two_pos hX2
    have hcard_le : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ (1 / (Real.log 2) ^ (100 : ℕ) + 2) * X := by
      by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
      · have h1 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
        have h2 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
        have h3 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
        have h4 : X / (Real.log X) ^ (100 : ℕ) ≤ X / (Real.log 2) ^ (100 : ℕ) := by
          gcongr
        rw [h1]
        have h5 : b - a ≤ X / (Real.log 2) ^ (100 : ℕ) := by linarith only [hXa, hb, h4]
        have h6 : X / (Real.log 2) ^ (100 : ℕ) = (1 / (Real.log 2) ^ (100 : ℕ)) * X := by ring
        linarith only [h2, h3, h5, h6, hX2]
      · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
    have htriv_small :
        ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
          (1 / (Real.log 2) ^ (100 : ℕ) + 2) * X := by
      calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖
          ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ‖eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ := norm_sum_le _ _
        _ = ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by simp [norm_eChar]
        _ ≤ (1 / (Real.log 2) ^ (100 : ℕ) + 2) * X := hcard_le
    have hlog_pow : (Real.log X) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le (by linarith)
    have hC_ge : C_small ≤ C := le_max_right _ _
    have hinv_ge : (1 : ℝ) ≤ (Real.log X₀) ^ A * (Real.log X) ^ (-A) := by
      rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hlogX_pos A)]
      exact hlog_pow
    have hfirst_nn : 0 ≤ (1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) := by positivity
    calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖
        ≤ (1 / (Real.log 2) ^ (100 : ℕ) + 2) * X := htriv_small
      _ ≤ (1 / (Real.log 2) ^ (100 : ℕ) + 2) * X * ((Real.log X₀) ^ A * (Real.log X) ^ (-A)) :=
          le_mul_of_one_le_right (by positivity) hinv_ge
      _ = C_small * X * (Real.log X) ^ (-A) := by simp only [C_small]; ring
      _ ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
            (Real.log X) ^ (-A)) := by
          have : C_small * X * (Real.log X) ^ (-A) ≤ C * X * (Real.log X) ^ (-A) := by gcongr
          have hnn : 0 ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1)) := by
            positivity
          linarith
  -- Now `X₀ ≤ X`.
  push Not at hX_small
  have hX_ge1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hX_small)
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hX_small)
  have hX_ge3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hX_small)
  have hX_ge4 : X₄ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hX_small)
  have hX_ge5 : X₅ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX_small)
  have hU_le : U₀ ≤ Real.log X := by
    have h1 : Real.exp U₀ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_small)
    have h2 := Real.log_le_log (Real.exp_pos U₀) h1
    rwa [Real.log_exp] at h2
  have hlogX_ge1000 : 1000 ≤ Real.log X := by
    have : (1000 : ℝ) ≤ 1000 + 4 * C_j ^ 2 := by nlinarith [sq_nonneg C_j]
    have : 1000 + 4 * C_j ^ 2 ≤ U₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hCj_log : 4 * C_j ^ 2 ≤ Real.log X := by
    have : 1000 + 4 * C_j ^ 2 ≤ U₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hlogX_ge_Uvin : U_vin ≤ Real.log X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU_le
  have hb2X : b ≤ 2 * X := by
    have h1 : 1 ≤ (Real.log X) ^ (100 : ℕ) := one_le_pow₀ (by linarith)
    have h2 : X / (Real.log X) ^ (100 : ℕ) ≤ X := div_le_self hX_pos.le h1
    linarith
  have hcard_le2X : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 2 * X := by
    by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have h1 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
        rw [Nat.card_Icc]
        have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
      have h2 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
      have h3 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      rw [h1]; linarith
    · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
  -- Case 1: small `F < (Real.log X) ^ (6000 * A)` (trivial bound beats first term of RHS).
  by_cases hF_small : F < (Real.log X) ^ (6000 * A)
  · have htriv : ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤ 2 * X := by
      calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖
          ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ‖eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ := norm_sum_le _ _
        _ = ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by simp [norm_eChar]
        _ ≤ 2 * X := hcard_le2X
    have h1F_le : 1 + F ≤ 2 * (Real.log X) ^ (6000 * A) := by
      have h1 : (1 : ℝ) ≤ (Real.log X) ^ (6000 * A) :=
        Real.one_le_rpow (by linarith) (by positivity)
      linarith
    have hpow_ge : (1 : ℝ) ≤ (1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) := by
      have h1 : (1 + F) ^ ((1 : ℝ) / 40) ≤ (Real.log X) ^ (150 * A + 1) := by
        calc (1 + F) ^ ((1 : ℝ) / 40)
            ≤ (2 * (Real.log X) ^ (6000 * A)) ^ ((1 : ℝ) / 40) :=
              Real.rpow_le_rpow (by positivity) h1F_le (by norm_num)
          _ = 2 ^ ((1 : ℝ) / 40) * ((Real.log X) ^ (6000 * A)) ^ ((1 : ℝ) / 40) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = 2 ^ ((1 : ℝ) / 40) * (Real.log X) ^ (150 * A) := by
              rw [← Real.rpow_mul hlogX_pos.le]; congr 2; ring
          _ ≤ Real.log X * (Real.log X) ^ (150 * A) := by
              gcongr
              have h2 : (2 : ℝ) ^ ((1 : ℝ) / 40) ≤ 2 := by
                calc (2 : ℝ) ^ ((1 : ℝ) / 40) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              linarith
          _ = (Real.log X) ^ (150 * A + 1) := by
              rw [Real.rpow_add hlogX_pos, Real.rpow_one, mul_comm]
      rw [show (-(1 : ℝ) / 40) = -((1 : ℝ) / 40) by ring, Real.rpow_neg (by positivity),
        inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
      exact h1
    have hC200 : (200 : ℝ) ≤ C := le_max_left _ _
    have hnn : 0 ≤ (Real.log X) ^ (-A) := by positivity
    calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖
        ≤ 2 * X := htriv
      _ ≤ 2 * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
            (Real.log X) ^ (-A)) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
            (Real.log X) ^ (-A)) := by gcongr; linarith
  -- Case 2 (Main Regime): `X ≥ X₀` and `F ≥ (Real.log X) ^ (6000 * A)`.
  push Not at hF_small
  have hF_ge1 : 1 ≤ F := le_trans (Real.one_le_rpow (by linarith) (by positivity)) hF_small
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF_ge1
  -- Upper bound on `log F`: `log F ≤ 2 * (Real.log X) ^ (3/2 - ε')`.
  have hF_hi : F ≤ 2 * K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε')) := by
    have hexp_le : Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) ≤
        Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε')) := by
      refine Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hX_ge1' : 1 ≤ X := by linarith
    have h1 : |N| / X ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε')) :=
      (div_le_self (abs_nonneg _) hX_ge1').trans (hN.trans (by gcongr))
    have h2 : |M| / X ^ j ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε')) :=
      (div_le_self (abs_nonneg _) (one_le_pow₀ hX_ge1')).trans (hM.trans (by gcongr))
    simp only [F]; linarith
  have hlogF_le : Real.log F ≤ 2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε') := by
    have h2K := hX₂ X hX_ge2
    rw [Real.rpow_zero, mul_one, one_mul] at h2K
    have h2K_le : 2 * K ≤ Real.exp ((Real.log X) ^ ((3 : ℝ) / 2 - ε')) :=
      (le_max_left _ _).trans h2K
    have hF_exp : F ≤ Real.exp (2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε')) := by
      calc F ≤ 2 * K * Real.exp ((Real.log X) ^ ((3 : ℝ) / 2 - ε')) := hF_hi
        _ ≤ Real.exp ((Real.log X) ^ ((3 : ℝ) / 2 - ε')) *
              Real.exp ((Real.log X) ^ ((3 : ℝ) / 2 - ε')) := by gcongr
        _ = Real.exp (2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε')) := by
            rw [← Real.exp_add]; congr 1; ring
    have hlog := Real.log_le_log hF_pos hF_exp
    rwa [Real.log_exp] at hlog
  -- Define `R_max = max 5 (10 * ⌈log F / log X⌉₊ + 1)` and check `R_max ≤ log X`.
  set R_vin : ℕ := 10 * ⌈Real.log F / Real.log X⌉₊ + 1
  set R_max : ℕ := max 5 R_vin
  have hR_max_le : (R_max : ℝ) ≤ Real.log X := by
    have hratio : Real.log F / Real.log X ≤ 2 * (Real.log X) ^ ((1 : ℝ) / 2) := by
      calc Real.log F / Real.log X
          ≤ (2 * (Real.log X) ^ ((3 : ℝ) / 2 - ε')) / Real.log X := by gcongr
        _ = 2 * ((Real.log X) ^ ((3 : ℝ) / 2 - ε') / (Real.log X) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * (Real.log X) ^ ((1 : ℝ) / 2 - ε') := by
            rw [← Real.rpow_sub hlogX_pos]; congr 2; ring
        _ ≤ 2 * (Real.log X) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
    have hceil : (⌈Real.log F / Real.log X⌉₊ : ℝ) ≤ 2 * (Real.log X) ^ ((1 : ℝ) / 2) + 1 := by
      have h0 : 0 ≤ Real.log F / Real.log X := div_nonneg (Real.log_nonneg hF_ge1) hlogX_pos.le
      exact (Nat.ceil_lt_add_one h0).le.trans (by linarith)
    have hRvin_le : (R_vin : ℝ) ≤ 20 * Real.sqrt (Real.log X) + 11 := by
      simp only [R_vin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [Real.sqrt_eq_rpow]
      linarith
    have hsqrt_le : 20 * Real.sqrt (Real.log X) + 11 ≤ Real.log X := by
      have hsq : Real.sqrt (Real.log X) ^ 2 = Real.log X := Real.sq_sqrt hlogX_pos.le
      have hge30 : 30 ≤ Real.sqrt (Real.log X) := by
        rw [Real.le_sqrt (by norm_num) hlogX_pos.le]; linarith only [hlogX_ge1000]
      nlinarith only [hsq, hge30]
    have hRmax_cast : (R_max : ℝ) = max (5 : ℝ) (R_vin : ℝ) := by
      simp only [R_max, Nat.cast_max, Nat.cast_ofNat]
    rw [hRmax_cast]
    exact max_le (by linarith only [hlogX_ge1000]) (hRvin_le.trans hsqrt_le)
  -- Check `t ^ (j - 1) ≤ 2 * X ^ (j - 1)` on `[a, b]`.
  have hpow2 : ∀ t ∈ Set.Icc a b, t ^ (j - 1) ≤ 2 * X ^ (j - 1) := by
    intro t ht
    have h1 : t ≤ X * (1 + (Real.log X) ^ (-100 : ℤ)) := by
      have hz : (Real.log X) ^ (-100 : ℤ) = ((Real.log X) ^ (100 : ℕ))⁻¹ := by
        rw [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      rw [hz]; have := ht.2.trans hb; rw [div_eq_mul_inv] at this; linarith
    have h2 : (1 + (Real.log X) ^ (-100 : ℤ)) ^ (j - 1) ≤ 2 := by
      have hj1 : ((j - 1 : ℕ) : ℝ) ≤ C_j * Real.sqrt (Real.log X) :=
        (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_bd
      exact hX₁ X hX_ge1 (j - 1) hj1
    calc t ^ (j - 1) ≤ (X * (1 + (Real.log X) ^ (-100 : ℤ))) ^ (j - 1) :=
          pow_le_pow_left₀ (by linarith [ht.1]) h1 (j - 1)
      _ = X ^ (j - 1) * (1 + (Real.log X) ^ (-100 : ℤ)) ^ (j - 1) := mul_pow _ _ _
      _ ≤ X ^ (j - 1) * 2 := by gcongr
      _ = 2 * X ^ (j - 1) := mul_comm _ _
  -- Set `α = (Real.log X) ^ (4 * A)` and build bad intervals for all `1 ≤ r ≤ R_max`.
  set α : ℝ := (Real.log X) ^ (4 * A)
  set f : ℝ → ℝ := fun s => N / s + M / s ^ j
  set Δ : ℝ := 16 * X * (Real.log X) ^ (-3 * A)
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hbad_each : ∀ r : ℕ, 1 ≤ r → r ≤ R_max →
      ∃ bad_r : List (ℝ × ℝ),
        bad_r.length ≤ 1 ∧
        (∀ uv ∈ bad_r, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ) ∧
        (∀ t ∈ Set.Icc a b, (∀ uv ∈ bad_r, t ≤ uv.1 ∨ uv.2 ≤ t) →
          α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
          (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F) :=
    fun r hr1 hr_max =>
      prop4_2_deriv_bad_interval hA hX_pos hlogX_ge1000 hCj_log hXa hab hb2X hj hj_bd hpow2
        hR_max_le hr1 hr_max
  -- Collect all bad intervals over `r ∈ [1, R_max]`.
  classical
  let badFor : ℕ → List (ℝ × ℝ) := fun r =>
    if h : 1 ≤ r ∧ r ≤ R_max then (hbad_each r h.1 h.2).choose else []
  let badAll : List (ℝ × ℝ) := (List.range' 1 R_max).flatMap badFor
  have hbadAll_len : badAll.length ≤ R_max := by
    have h1 : ∀ r ∈ List.range' 1 R_max, (badFor r).length ≤ 1 := by
      intro r hr
      rw [List.mem_range'] at hr
      simp only [badFor, dif_pos (show 1 ≤ r ∧ r ≤ R_max by omega)]
      exact (hbad_each r (by omega) (by omega)).choose_spec.1
    have hflat : ∀ (L : List ℕ), (∀ r ∈ L, (badFor r).length ≤ 1) →
        (L.flatMap badFor).length ≤ L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := hL x List.mem_cons_self
        have := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        omega
    exact (hflat _ h1).trans (by simp)
  have hbadAll_spec : ∀ uv ∈ badAll, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ := by
    intro uv huv
    rw [List.mem_flatMap] at huv
    obtain ⟨r, hr, huv_r⟩ := huv
    rw [List.mem_range'] at hr
    simp only [badFor, dif_pos (show 1 ≤ r ∧ r ≤ R_max by omega)] at huv_r
    exact (hbad_each r (by omega) (by omega)).choose_spec.2.1 uv huv_r
  -- Excise `badAll` from `[a, b]`.
  obtain ⟨good, hG_len, hG_pw, hG_valid, hG_avoid, hG_cov⟩ :=
    excise_open_intervals (by linarith) hab hΔ_nn badAll hbadAll_spec
  have hderiv_good : ∀ pq ∈ good, ∀ r : ℕ, 1 ≤ r → r ≤ R_max →
      ∀ t ∈ Set.Icc pq.1 pq.2,
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F := by
    intro pq hpq r hr1 hr_max t ht
    have hv := hG_valid pq hpq
    have ht_ab : t ∈ Set.Icc a b := ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩
    have hr_mem : r ∈ List.range' 1 R_max := List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩
    have havoid_r : ∀ uv ∈ badFor r, t ≤ uv.1 ∨ uv.2 ≤ t :=
      fun uv huv => hG_avoid pq hpq uv (List.mem_flatMap.mpr ⟨r, hr_mem, huv⟩) t ht
    have hbadFor_eq : badFor r = (hbad_each r hr1 hr_max).choose := dif_pos ⟨hr1, hr_max⟩
    rw [hbadFor_eq] at havoid_r
    exact (hbad_each r hr1 hr_max).choose_spec.2.2 t ht_ab havoid_r
  -- Bound each good subinterval `pq ∈ good` by `45 * X * (Real.log X) ^ (-A - 1)`.
  have hgood_bound : ∀ pq ∈ good,
      ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖ ≤
        45 * X * (Real.log X) ^ (-A - 1) := by
    intro pq hpq
    have hv := hG_valid pq hpq
    have hp_geX : X ≤ pq.1 := hXa.trans hv.1
    have hq_le2X : pq.2 ≤ 2 * X := hv.2.2.trans hb2X
    by_cases hF_big : X ^ (4 : ℕ) ≤ F
    · have hU_bd : 16001 * A * Real.log (Real.log X) ≤ (Real.log X) ^ (2 * ε') := by
        have h := hU_vin (Real.log X) hlogX_ge_Uvin
        rwa [Real.rpow_one] at h
      exact prop4_2_vinogradov_subinterval hVin_bound hC_vin_pos hA hX2 hlogX_ge1000 hF_big
        hlogF_le hp_geX hv.2.1 hq_le2X hU_bd (hX₃ X hX_ge3)
        (fun t ht => (contDiffAt_phase (by linarith [hp_geX, ht.1]) R_vin).contDiffWithinAt)
        (fun r hr1 hr_le t ht => hderiv_good pq hpq r hr1 (hr_le.trans (le_max_right 5 R_vin)) t ht)
    · push Not at hF_big
      have hcard_pq : ((Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊).card : ℝ) ≤ 2 * X := by
        have hsub_fin : Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊ ⊆ Finset.Icc ⌈a⌉₊ ⌊b⌋₊ :=
          Finset.Icc_subset_Icc (Nat.ceil_mono hv.1) (Nat.floor_mono hv.2.2)
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub_fin)).trans hcard_le2X
      exact prop4_2_weyl_subinterval hA hX2 hlogX_ge1000 hF_small hF_big hp_geX hv.2.1 hq_le2X
        hcard_pq (hX₄ X hX_ge4)
        (fun t ht => contDiffAt_phase (by linarith [hp_geX, ht.1]) 5)
        (fun t ht => hderiv_good pq hpq 5 (by norm_num) (le_max_left 5 R_vin) t ht)
  -- Assemble the excised sum bound over all `pq ∈ good` plus the excised integers.
  have hexc := norm_sum_Icc_le_excised (by linarith) hab hΔ_nn badAll hbadAll_spec good
    hG_pw hG_valid hG_cov (fun n => eChar (f n)) (fun n => (norm_eChar _).le)
  have hgood_sum :
      (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖)).sum ≤
        (good.length : ℝ) * (45 * X * (Real.log X) ^ (-A - 1)) := by
    have haux : ∀ (L : List (ℝ × ℝ)) (B : ℝ),
        (∀ x ∈ L, ‖∑ n ∈ Finset.Icc ⌈x.1⌉₊ ⌊x.2⌋₊, eChar (f n)‖ ≤ B) →
        (L.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖)).sum ≤
          (L.length : ℝ) * B := by
      intro L B hL
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := hL x List.mem_cons_self
        have h2 := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        linarith
    exact haux good _ hgood_bound
  have hgood_len_r : (good.length : ℝ) ≤ 2 * Real.log X := by
    have h1 : (good.length : ℝ) ≤ (R_max : ℝ) + 1 := by
      have : good.length ≤ R_max + 1 := hG_len.trans (Nat.add_le_add_right hbadAll_len 1)
      exact_mod_cast this
    linarith
  have hgood_final :
      (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖)).sum ≤
        90 * X * (Real.log X) ^ (-A) := by
    calc _ ≤ (good.length : ℝ) * (45 * X * (Real.log X) ^ (-A - 1)) := hgood_sum
      _ ≤ (2 * Real.log X) * (45 * X * (Real.log X) ^ (-A - 1)) := by gcongr
      _ = 90 * X * (Real.log X * (Real.log X) ^ (-A - 1)) := by ring
      _ = 90 * X * (Real.log X) ^ (-A) := by
          congr 1
          rw [← Real.rpow_one_add' hlogX_pos.le (by linarith)]
          congr 1; ring
  have hbad_final : (badAll.length : ℝ) * (Δ + 1) ≤ 17 * X * (Real.log X) ^ (-A) := by
    have h1_le : (1 : ℝ) ≤ X * (Real.log X) ^ (-3 * A) := by
      have h5 := hX₅ X hX_ge5
      rw [one_mul, Real.rpow_one] at h5
      rw [show (-3 * A) = -(3 * A) by ring, Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact h5
    have hbad_r : (badAll.length : ℝ) ≤ Real.log X :=
      (Nat.cast_le.mpr hbadAll_len).trans hR_max_le
    calc (badAll.length : ℝ) * (Δ + 1)
        ≤ Real.log X * (17 * X * (Real.log X) ^ (-3 * A)) := by
          have : Δ + 1 ≤ 17 * X * (Real.log X) ^ (-3 * A) := by simp only [Δ]; linarith
          exact mul_le_mul hbad_r this (by positivity) hlogX_pos.le
      _ = 17 * X * (Real.log X * (Real.log X) ^ (-3 * A)) := by ring
      _ = 17 * X * (Real.log X) ^ (1 - 3 * A) := by
          congr 1
          rw [show Real.log X * (Real.log X) ^ (-3 * A) =
            (Real.log X) ^ (1 : ℝ) * (Real.log X) ^ (-3 * A) by rw [Real.rpow_one],
            ← Real.rpow_add hlogX_pos]
          congr 1; ring
      _ ≤ 17 * X * (Real.log X) ^ (-A) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge1000])
              (by linarith only [hA])) (by positivity)
  have hC200 : (200 : ℝ) ≤ C := le_max_left _ _
  have hfirst_nn : 0 ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1)) := by
    positivity
  calc ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖
      ≤ (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖)).sum +
          (badAll.length : ℝ) * (Δ + 1) := hexc
    _ ≤ 90 * X * (Real.log X) ^ (-A) + 17 * X * (Real.log X) ^ (-A) :=
        add_le_add hgood_final hbad_final
    _ ≤ C * X * (Real.log X) ^ (-A) := by
        have hnn : 0 ≤ X * (Real.log X) ^ (-A) := by positivity
        nlinarith only [hC200, hnn]
    _ ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
          (Real.log X) ^ (-A)) := by linarith only [hfirst_nn]

/-- Difference between `Icc ⌈a⌉₊ ⌊b⌋₊` and `Ioc ⌊a⌋₊ ⌊b⌋₊` has norm at most `1` for any
unit-modulus summand. -/
lemma norm_sum_Ioc_sub_Icc_le_one {a b : ℝ} (ha : 0 ≤ a) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n) - ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n‖ ≤ 1 := by
  by_cases hInt : (⌊a⌋₊ : ℝ) = a
  · have hceil : ⌈a⌉₊ = ⌊a⌋₊ := by
      conv_lhs => rw [← hInt]
      exact Nat.ceil_natCast _
    rw [hceil]
    by_cases hle : ⌊a⌋₊ ≤ ⌊b⌋₊
    · have hIcc : Finset.Icc ⌊a⌋₊ ⌊b⌋₊ = insert ⌊a⌋₊ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simpa using hg ⌊a⌋₊
    · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.Icc_eq_empty hle]; simp
  · have hlt : (⌊a⌋₊ : ℝ) < a := lt_of_le_of_ne (Nat.floor_le ha) hInt
    have hceil : ⌈a⌉₊ = ⌊a⌋₊ + 1 := by
      have h1 : ⌊a⌋₊ < ⌈a⌉₊ := by
        by_contra hle; push Not at hle
        have h2 : a ≤ (⌊a⌋₊ : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hle)
        linarith
      have h2 : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := Nat.ceil_le.mpr (by
        rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one a).le)
      omega
    have heq : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc ⌈a⌉₊ ⌊b⌋₊ := by
      rw [hceil]; ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [heq, sub_self, norm_zero]; exact zero_le_one

/-- `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊` version of Proposition 4.2. -/
theorem proposition4_2_Ioc (hVin : VinogradovExpSum) :
    ∀ (ε A K C_j : ℝ), 0 < ε → 1 ≤ A → 0 < K → 0 < C_j →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X a b N M : ℝ) (j : ℕ),
          2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
          2 ≤ j → (j : ℝ) ≤ C_j * Real.sqrt (Real.log X) →
          |N| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
          |M| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
          let F := |N| / X + |M| / X ^ j
          ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
            C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
              (Real.log X) ^ (-A)) := by
  intro ε A K C_j hε hA hK hCj
  obtain ⟨C₁, hC₁, hprop⟩ := proposition4_2 hVin ε A K C_j hε hA hK hCj
  obtain ⟨X₁, hX₁3, hX₁⟩ := exists_const_mul_log_rpow_le_rpow (C := 1) (p := A) (q := 1) one_pos
  set C₂ : ℝ := max 1 ((Real.log X₁) ^ A / 2)
  refine ⟨C₁ + C₂, by positivity, fun X a b N M j hX2 hXa hab hb hj hj_bd hN hM => ?_⟩
  intro F
  have hmain := hprop X a b N M j hX2 hXa hab hb hj hj_bd hN hM
  have hdiff := norm_sum_Ioc_sub_Icc_le_one (b := b) (by linarith : 0 ≤ a)
    (fun n => eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) (fun _ => (norm_eChar _).le)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have h1_le : (1 : ℝ) ≤ C₂ * X * (Real.log X) ^ (-A) := by
    by_cases hX : X₁ ≤ X
    · have h := hX₁ X hX
      rw [one_mul, Real.rpow_one] at h
      have hinv : (1 : ℝ) ≤ X * (Real.log X) ^ (-A) := by
        rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos hlogX_pos A)]
        exact h
      calc (1 : ℝ) ≤ 1 * (X * (Real.log X) ^ (-A)) := by linarith
        _ ≤ C₂ * (X * (Real.log X) ^ (-A)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C₂ * X * (Real.log X) ^ (-A) := by ring
    · push Not at hX
      have hlog_le : (Real.log X) ^ A ≤ (Real.log X₁) ^ A :=
        Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log (by linarith) hX.le) (by linarith)
      have hinv : (1 : ℝ) ≤ (Real.log X₁) ^ A * (Real.log X) ^ (-A) := by
        rw [Real.rpow_neg hlogX_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos hlogX_pos A)]
        exact hlog_le
      have hC2 : (Real.log X₁) ^ A / 2 ≤ C₂ := le_max_right _ _
      calc (1 : ℝ) ≤ (Real.log X₁) ^ A * (Real.log X) ^ (-A) := hinv
        _ = ((Real.log X₁) ^ A / 2) * 2 * (Real.log X) ^ (-A) := by ring
        _ ≤ C₂ * X * (Real.log X) ^ (-A) := by gcongr
  have htri : ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
      ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ + 1 := by
    have := norm_add_le
      ((∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
        ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j))
      (∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j))
    rw [sub_add_cancel] at this
    linarith
  have hF_nn : 0 ≤ F := by positivity
  have hnn : 0 ≤ C₂ * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1)) := by
    positivity
  linarith

end SingmastersConjecture.Equidistribution
