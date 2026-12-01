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

@[expose] public section

open Real Finset Filter
open scoped BigOperators Topology

namespace SingmastersConjecture.Equidistribution

lemma contDiffAt_inv_pow {k : ℕ} {t : ℝ} (ht : t ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ => (s ^ k)⁻¹) t :=
  (contDiffAt_id.pow k).inv (pow_ne_zero k ht)
lemma contDiffAt_phase {N M : ℝ} {j : ℕ} {t : ℝ} (ht : t ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun s : ℝ => N / s + M / s ^ j) t :=
  (contDiffAt_const.div contDiffAt_id ht).add
    (contDiffAt_const.div (contDiffAt_id.pow j) (pow_ne_zero j ht))
private lemma choose_mul_step (r k : ℕ) (hk : 1 ≤ k) :
    r.factorial * (r + k - 1).choose (k - 1) * (r + k) =
      (r + 1).factorial * (r + k).choose (k - 1) := by
  rcases k with _ | m; · omega
  rw [show r + (m + 1) - 1 = r + m by omega, Nat.add_sub_cancel, ← Nat.choose_symm_add,
    show r + (m + 1) = (r + 1) + m by omega, ← Nat.choose_symm_add,
    show (r + 1) + m = r + m + 1 by omega, Nat.factorial_succ, mul_assoc,
    mul_comm ((r + m).choose r), Nat.add_one_mul_choose_eq (r + m) r]; ring
lemma iteratedDeriv_inv_pow {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : ∀ t : ℝ, 0 < t →
    iteratedDeriv r (fun s : ℝ => (s ^ k)⁻¹) t =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ) / t ^ (r + k) := by
  induction r with
  | zero => intro t _; simp [Nat.choose_self]
  | succ r ih =>
    intro t ht; rw [iteratedDeriv_succ]
    set C : ℝ := (-1 : ℝ) ^ r * (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ)
    have hev : iteratedDeriv r (fun s : ℝ => (s ^ k)⁻¹) =ᶠ[𝓝 t] fun s => C / s ^ (r + k) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using ih s hs
    have hderiv : HasDerivAt (fun s : ℝ => C / s ^ (r + k))
        (-C * ((r + k : ℕ) : ℝ) / t ^ (r + 1 + k)) t := by
      obtain ⟨m, hm⟩ : ∃ m, r + k = m + 1 := ⟨r + k - 1, by omega⟩
      rw [show r + 1 + k = m + 2 by omega, hm]
      refine ((hasDerivAt_const t C).div (hasDerivAt_pow (m + 1) t)
        (pow_ne_zero _ ht.ne')).congr_deriv ?_
      simp only [Nat.add_sub_cancel, pow_succ]; field_simp [ht.ne']; ring
    rw [hev.deriv_eq, hderiv.deriv, show r + 1 + k - 1 = r + k by omega]
    have hcomb : (r.factorial : ℝ) * (((r + k - 1).choose (k - 1) : ℕ) : ℝ) * ((r + k : ℕ) : ℝ) =
        ((r + 1).factorial : ℝ) * (((r + k).choose (k - 1) : ℕ) : ℝ) :=
      mod_cast choose_mul_step r k hk
    simp only [C, pow_succ]; field_simp [ht.ne']; nlinarith
lemma iteratedDeriv_phase {N M : ℝ} {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (fun s : ℝ => N / s + M / s ^ j) t = (-1 : ℝ) ^ r * (r.factorial : ℝ) *
      (N / t ^ (r + 1) + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (r + j)) := by
  rw [show (fun s : ℝ => N / s + M / s ^ j) =
      (fun s : ℝ => N * (s ^ 1)⁻¹) + fun s : ℝ => M * (s ^ j)⁻¹ by ext; simp [div_eq_mul_inv],
    iteratedDeriv_add (contDiffAt_const.mul (contDiffAt_inv_pow ht.ne' r))
      (contDiffAt_const.mul (contDiffAt_inv_pow ht.ne' r)), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_inv_pow le_rfl r t ht,
    iteratedDeriv_inv_pow hj r t ht]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]; ring
lemma scaled_iteratedDeriv_phase {N M : ℝ} {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r (fun s : ℝ => N / s + M / s ^ j) t| =
      (1 / t) * |N + (((r + j - 1).choose (j - 1) : ℕ) : ℝ) * M / t ^ (j - 1)| := by
  rw [iteratedDeriv_phase hj r ht]
  have hfac : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr r.factorial_pos
  have hrew : (-1 : ℝ) ^ r * r.factorial * (N / t ^ (r + 1) +
        ((r + j - 1).choose (j - 1) : ℕ) * M / t ^ (r + j)) = ((-1 : ℝ) ^ r * r.factorial / t ^ r) *
        ((1 / t) * (N + ((r + j - 1).choose (j - 1) : ℕ) * M / t ^ (j - 1))) := by
    rw [pow_succ t r, show r + j = r + 1 + (j - 1) by omega, pow_add, pow_succ]; field_simp [ht.ne']
  rw [hrew, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hfac, abs_of_pos (pow_pos ht r), abs_mul, abs_of_pos (one_div_pos.mpr ht)]
  field_simp [hfac.ne', ht.ne']
lemma choose_add_sub_bounds (r j : ℕ) (hj : 1 ≤ j) :
    1 ≤ (r + j - 1).choose (j - 1) ∧
    (((r + j - 1).choose (j - 1) : ℕ) : ℝ) ≤ ((r + j : ℕ) : ℝ) ^ r := by
  rcases j with _ | m; · omega
  rw [show r + (m + 1) - 1 = r + m by omega, Nat.add_sub_cancel, ← Nat.choose_symm_add]
  exact ⟨Nat.choose_pos (by omega),
    by exact_mod_cast (Nat.choose_le_pow (r + m) r).trans (Nat.pow_le_pow_left (by omega) r)⟩

/-- Remove the open interval `(u, v)` from a single closed interval `(p, q)`. -/
noncomputable def cutInterval (u v : ℝ) (pq : ℝ × ℝ) : List (ℝ × ℝ) :=
  let (p, q) := pq
  if q ≤ u ∨ v ≤ p then [(p, q)]
  else if p ≤ u ∧ v ≤ q then [(p, u), (v, q)]
  else if p ≤ u then [(p, u)]
  else if v ≤ q then [(v, q)]
  else []
private lemma cutInterval_valid {u v : ℝ} (huv : u < v) {pq x : ℝ × ℝ} (hpq : pq.1 ≤ pq.2)
    (hx : x ∈ cutInterval u v pq) :
    pq.1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ pq.2 ∧ ∀ t ∈ Set.Icc x.1 x.2, t ≤ u ∨ v ≤ t := by
  rcases pq with ⟨p, q⟩; simp only [cutInterval] at hpq hx
  split_ifs at hx with h1 h2 h3 h4 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · subst hx; exact ⟨le_rfl, hpq, le_rfl, fun _ ht => h1.imp (ht.2.trans ·) (·.trans ht.1)⟩
  · rcases hx with rfl | rfl
    · exact ⟨le_rfl, h2.1, by linarith, fun _ ht => Or.inl ht.2⟩
    · exact ⟨by linarith, h2.2, le_rfl, fun _ ht => Or.inr ht.1⟩
  · subst hx; push Not at h1 h2; exact ⟨le_rfl, h3, by linarith, fun _ ht => Or.inl ht.2⟩
  · subst hx; push Not at h1 h2 h3; exact ⟨by linarith, h4, le_rfl, fun _ ht => Or.inr ht.1⟩
private lemma cutInterval_covers {u v : ℝ} {pq : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Set.Icc pq.1 pq.2) (havoid : t ≤ u ∨ v ≤ t) :
    ∃ x ∈ cutInterval u v pq, t ∈ Set.Icc x.1 x.2 := by
  rcases pq with ⟨p, q⟩; simp only at ht; simp only [cutInterval]; split_ifs with h1 h2 h3 h4
  · exact ⟨(p, q), by simp, ht⟩
  · exact havoid.elim (fun h => ⟨(p, u), by simp, ht.1, h⟩) (fun h => ⟨(v, q), by simp, h, ht.2⟩)
  · push Not at h1 h2
    exact havoid.elim (fun h => ⟨(p, u), by simp, ht.1, h⟩) (fun h => by linarith [h2 h3, ht.2])
  · push Not at h1 h2 h3
    exact havoid.elim (fun h => by linarith [ht.1]) (fun h => ⟨(v, q), by simp, h, ht.2⟩)
  · push Not at h1 h2 h3 h4; rcases havoid with h | h <;> linarith [ht.1, ht.2]
private lemma length_flatMap_le_length {α β : Type*} {f : α → List β} {L : List α}
    (h : ∀ x ∈ L, (f x).length ≤ 1) : (L.flatMap f).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have := h x List.mem_cons_self; have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem excise_open_intervals {a b Δ : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (_hΔ : 0 ≤ Δ)
    (bad : List (ℝ × ℝ)) (hbad : ∀ uv ∈ bad, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ) :
    ∃ good : List (ℝ × ℝ), good.length ≤ bad.length + 1 ∧ good.Pairwise (fun x y => x.2 < y.1) ∧
      (∀ pq ∈ good, a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b) ∧
      (∀ pq ∈ good, ∀ uv ∈ bad, ∀ t ∈ Set.Icc pq.1 pq.2, t ≤ uv.1 ∨ uv.2 ≤ t) ∧
      (∀ t ∈ Set.Icc a b, (∀ uv ∈ bad, t ≤ uv.1 ∨ uv.2 ≤ t) →
        ∃ pq ∈ good, t ∈ Set.Icc pq.1 pq.2) := by
  induction bad with
  | nil => exact ⟨[(a, b)], by simp, by simp, fun _ hpq => by
      simp only [List.mem_singleton] at hpq; subst hpq; exact ⟨le_rfl, hab, le_rfl⟩,
      by simp, fun t ht _ => ⟨(a, b), by simp, ht⟩⟩
  | cons uv rest ih =>
    have huv := hbad uv List.mem_cons_self
    obtain ⟨G, hG_len, hG_pw, hG_valid, hG_avoid, hG_cov⟩ :=
      ih fun x hx => hbad x (List.mem_cons_of_mem uv hx)
    refine ⟨G.flatMap (cutInterval uv.1 uv.2), ?_, ?_, ?_, ?_, ?_⟩
    · have hlen (L : List (ℝ × ℝ)) (hpw : L.Pairwise (fun x y => x.2 < y.1)) :
          (L.flatMap (cutInterval uv.1 uv.2)).length ≤ L.length + 1 := by
        induction L with
        | nil => simp
        | cons pq L ihL =>
          rcases pq with ⟨p, q⟩; obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hpw
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          by_cases hsp : ¬(q ≤ uv.1 ∨ uv.2 ≤ p) ∧ (p ≤ uv.1 ∧ uv.2 ≤ q)
          · have h1 : (cutInterval uv.1 uv.2 (p, q)).length = 2 := by
              simp [cutInterval, hsp.1, hsp.2]
            have h2 := length_flatMap_le_length (L := L) (f := cutInterval uv.1 uv.2)
              fun ⟨px, qx⟩ hx => by
                simp [cutInterval, Or.inr (by linarith [hhd (px, qx) hx, hsp.2.2] : uv.2 ≤ px)]
            omega
          · have h1 : (cutInterval uv.1 uv.2 (p, q)).length ≤ 1 := by
              simp only [cutInterval]
              split_ifs with ha hb <;> first | (simp; done) | exact (hsp ⟨ha, hb⟩).elim
            have := ihL htl; omega
      have := hlen G hG_pw; rw [List.length_cons]; omega
    · have hpw (L : List (ℝ × ℝ)) (hval : ∀ pq ∈ L, pq.1 ≤ pq.2)
          (hLpw : L.Pairwise (fun x y => x.2 < y.1)) :
          (L.flatMap (cutInterval uv.1 uv.2)).Pairwise (fun x y => x.2 < y.1) := by
        induction L with
        | nil => simp
        | cons pq L ihL =>
          obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hLpw; rw [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨by
              rcases pq with ⟨p, q⟩; simp only [cutInterval]; split_ifs <;> simp [huv.1],
            ihL (fun x hx => hval x (List.mem_cons_of_mem pq hx)) htl, fun x hx y hy => ?_⟩
          obtain ⟨pq', hpq', hy'⟩ := List.mem_flatMap.mp hy
          have hx_s := cutInterval_valid huv.1 (hval pq List.mem_cons_self) hx
          have hy_s := cutInterval_valid huv.1 (hval pq' (List.mem_cons_of_mem pq hpq')) hy'
          linarith [hhd pq' hpq', hx_s.2.2.1, hy_s.1]
      exact hpw G (fun pq hpq => (hG_valid pq hpq).2.1) hG_pw
    · intro pq hpq; obtain ⟨q0, hq0, hpq'⟩ := List.mem_flatMap.mp hpq; have v0 := hG_valid q0 hq0
      have hv := cutInterval_valid huv.1 v0.2.1 hpq'
      exact ⟨v0.1.trans hv.1, hv.2.1, hv.2.2.1.trans v0.2.2⟩
    · intro pq hpq uv' huv' t ht; obtain ⟨pq0, hpq0, hpq'⟩ := List.mem_flatMap.mp hpq
      have hv := cutInterval_valid huv.1 (hG_valid pq0 hpq0).2.1 hpq'
      exact (List.mem_cons.mp huv').elim (fun h => h ▸ hv.2.2.2 t ht) fun hrest =>
        hG_avoid pq0 hpq0 uv' hrest t ⟨hv.1.trans ht.1, ht.2.trans hv.2.2.1⟩
    · intro t ht havoid
      obtain ⟨pq0, hpq0, ht0⟩ := hG_cov t ht fun u' hu' => havoid u' (List.mem_cons_of_mem _ hu')
      obtain ⟨pq, hpq, htpq⟩ := cutInterval_covers ht0 (havoid uv List.mem_cons_self)
      exact ⟨pq, List.mem_flatMap.mpr ⟨pq0, hpq0, hpq⟩, htpq⟩
private lemma mem_foldr_union {α : Type*} [DecidableEq α] {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by induction L <;> simp [*]
private lemma card_Icc_ceil_floor_le {p q : ℝ} (hpq : p ≤ q) :
    ((Icc ⌈p⌉₊ ⌊q⌋₊).card : ℝ) ≤ q - p + 1 := by
  by_cases hne : ⌈p⌉₊ ≤ ⌊q⌋₊
  · rw [Nat.card_Icc, show ⌊q⌋₊ + 1 - ⌈p⌉₊ = ⌊q⌋₊ - ⌈p⌉₊ + 1 by omega,
      Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
    rcases le_or_gt 0 q with hq | hq
    · linarith [Nat.floor_le hq, Nat.le_ceil p]
    · rw [Nat.floor_of_nonpos hq.le, Nat.ceil_eq_zero.mpr (by linarith)]; simp; linarith
  · rw [Icc_eq_empty hne, card_empty, Nat.cast_zero]; linarith
lemma norm_sum_Icc_le_excised {a b Δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (_hΔ : 0 ≤ Δ)
    (bad : List (ℝ × ℝ)) (hbad : ∀ uv ∈ bad, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ)
    (good : List (ℝ × ℝ)) (hG_pw : good.Pairwise (fun x y => x.2 < y.1))
    (hG_valid : ∀ pq ∈ good, a ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ b)
    (hG_cov : ∀ t ∈ Set.Icc a b, (∀ uv ∈ bad, t ≤ uv.1 ∨ uv.2 ≤ t) →
      ∃ pq ∈ good, t ∈ Set.Icc pq.1 pq.2) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n‖ ≤
      (good.map (fun pq => ‖∑ n ∈ Finset.Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, g n‖)).sum +
        (bad.length : ℝ) * (Δ + 1) := by
  have hmem {p q : ℝ} {n : ℕ} (hq : 0 ≤ q) : n ∈ Icc ⌈p⌉₊ ⌊q⌋₊ ↔ (n : ℝ) ∈ Set.Icc p q := by
    rw [mem_Icc, Set.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hq]
  let goodSet : List (Finset ℕ) := good.map fun pq => Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊
  have hdisj : goodSet.Pairwise Disjoint := List.pairwise_map.mpr <|
    hG_pw.imp_of_mem fun {x y} hx hy hlt => disjoint_left.mpr fun n hnx hny => by
      have vx := hG_valid x hx; have vy := hG_valid y hy
      linarith [((hmem (by linarith)).mp hnx).2, ((hmem (by linarith)).mp hny).1]
  let U : Finset ℕ := goodSet.foldr (· ∪ ·) ∅
  have hU_sub : U ⊆ Icc ⌈a⌉₊ ⌊b⌋₊ := fun n hn => by
    obtain ⟨_, hs, hnpq⟩ := mem_foldr_union.mp hn
    obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hs; have hv := hG_valid pq hpq
    have hpq' := (hmem (by linarith)).mp hnpq
    exact (hmem (ha.trans hab)).mpr ⟨hv.1.trans hpq'.1, hpq'.2.trans hv.2.2⟩
  have hnorm_U : ‖∑ n ∈ U, g n‖ ≤ (good.map fun pq => ‖∑ n ∈ Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, g n‖).sum := by
    have haux (L : List (Finset ℕ)) (hd : L.Pairwise Disjoint) :
        ‖∑ n ∈ L.foldr (· ∪ ·) ∅, g n‖ ≤ (L.map fun s => ‖∑ n ∈ s, g n‖).sum := by
      induction L with
      | nil => simp
      | cons s L ih =>
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hd
        have hds : Disjoint s (L.foldr (· ∪ ·) ∅) := disjoint_left.mpr fun n hs hn =>
          let ⟨t, ht, hnt⟩ := mem_foldr_union.mp hn; disjoint_left.mp (h1 t ht) hs hnt
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, sum_union hds]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (ih h2))
    simpa [U, goodSet, List.map_map, Function.comp_def] using haux goodSet hdisj
  let B_uv (uv : ℝ × ℝ) : Finset ℕ := (Icc ⌈a⌉₊ ⌊b⌋₊).filter fun n : ℕ => uv.1 < n ∧ (n : ℝ) < uv.2
  have hR_sub : Icc ⌈a⌉₊ ⌊b⌋₊ \ U ⊆ (bad.map B_uv).foldr (· ∪ ·) ∅ := fun n hn => by
    rw [Finset.mem_sdiff] at hn; by_contra hnb
    obtain ⟨pq, hpq, hnpq⟩ := hG_cov n ((hmem (ha.trans hab)).mp hn.1) fun uv huv => by
      by_contra! hnot; exact hnb (mem_foldr_union.mpr ⟨B_uv uv, List.mem_map_of_mem huv,
        mem_filter.mpr ⟨hn.1, hnot⟩⟩)
    have hv := hG_valid pq hpq
    exact hn.2 (mem_foldr_union.mpr ⟨_, List.mem_map_of_mem hpq, (hmem (by linarith)).mpr hnpq⟩)
  have hfold (B : List (ℝ × ℝ)) (hB : ∀ uv ∈ B, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ) :
      (((B.map B_uv).foldr (· ∪ ·) ∅).card : ℝ) ≤ (B.length : ℝ) * (Δ + 1) := by
    induction B with
    | nil => simp
    | cons uv B ih =>
      obtain ⟨hlt, hlen⟩ := hB uv List.mem_cons_self
      have hc : ((B_uv uv).card : ℝ) ≤ Δ + 1 := (Nat.cast_le.mpr <| card_le_card fun n hn => by
          obtain ⟨_, h1, h2⟩ := mem_filter.mp hn
          exact (hmem (by linarith [Nat.cast_nonneg (α := ℝ) n])).mpr ⟨h1.le, h2.le⟩).trans
        ((card_Icc_ceil_floor_le hlt.le).trans (by linarith))
      have hu : (((B_uv uv ∪ (B.map B_uv).foldr (· ∪ ·) ∅).card : ℕ) : ℝ) ≤
          ((B_uv uv).card : ℝ) + (((B.map B_uv).foldr (· ∪ ·) ∅).card : ℝ) :=
        mod_cast card_union_le _ _
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [ih fun x hx => hB x (List.mem_cons_of_mem uv hx)]
  have hR_card := (Nat.cast_le.mpr (card_le_card hR_sub)).trans (hfold bad hbad)
  rw [← union_sdiff_of_subset hU_sub, sum_union disjoint_sdiff]
  exact (norm_add_le _ _).trans (add_le_add hnorm_U
    ((norm_sum_le _ _).trans ((sum_le_sum fun n _ => hg n).trans (by simpa using hR_card))))
lemma exists_const_mul_log_rpow_le_rpow {C p q : ℝ} (hq : 0 < q) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → C * (Real.log X) ^ p ≤ X ^ q := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (((isLittleO_log_rpow_rpow_atTop p hq).bound
    (show (0 : ℝ) < (max |C| 1)⁻¹ by positivity)).and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨max X₀ 3, le_max_right _ _, fun X hX => ?_⟩
  obtain ⟨h1, _⟩ := hX₀ X ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (rpow_nonneg (log_pos (by linarith)).le _),
    Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at h1
  exact ((mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_left |C| 1))
    (rpow_nonneg (log_pos (by linarith)).le _)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq
    (by field_simp [show (max |C| 1) ≠ 0 by positivity])
lemma exists_log_pow_le_exp_rpow {C p q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → C * (Real.log X) ^ p ≤ Real.exp (c * (Real.log X) ^ q) := by
  set M := max |C| 1; have hM0 : 0 < M := by positivity
  obtain ⟨U₀, _, hU₀⟩ := exists_const_mul_log_rpow_le_rpow
    (C := (log M + |p| + 1) / c) (p := 1) (q := q) hq
  refine ⟨max (exp (max U₀ (exp 1))) 3, le_max_right _ _, fun X hX => ?_⟩; set u := log X
  have hu : max U₀ (exp 1) ≤ u := by simpa using log_le_log (exp_pos _) ((le_max_left _ _).trans hX)
  have hu0 : 0 < u := (exp_pos 1).trans_le ((le_max_right _ _).trans hu)
  have hlogu : 1 ≤ log u := by simpa using log_le_log (exp_pos 1) ((le_max_right _ _).trans hu)
  have h1 := (div_le_iff₀ hc).mp <| by
    simpa [rpow_one, div_mul_eq_mul_div] using hU₀ u ((le_max_left _ _).trans hu)
  refine (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_left |C| 1))
    (rpow_nonneg hu0.le p)).trans ?_
  rw [← exp_log (mul_pos hM0 (rpow_pos_of_pos hu0 p)),
    log_mul hM0.ne' (rpow_pos_of_pos hu0 p).ne', log_rpow hu0]
  exact exp_le_exp.mpr <| by
    nlinarith [le_mul_of_one_le_right (log_nonneg (le_max_right |C| 1)) hlogu,
      mul_le_mul_of_nonneg_right (le_abs_self p) (by linarith : 0 ≤ log u)]
lemma exists_short_interval_pow_le_two {C_j : ℝ} (hCj : 0 < C_j) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ j : ℕ,
      (j : ℝ) ≤ C_j * Real.sqrt (Real.log X) → (1 + (Real.log X) ^ (-100 : ℤ)) ^ j ≤ 2 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two; set U : ℝ := max (C_j / log 2 + 1) 2
  refine ⟨max (exp U) 3, le_max_right _ _, fun X hX j hj => ?_⟩; set u := log X
  have huU : U ≤ u := by simpa using log_le_log (exp_pos U) ((le_max_left _ _).trans hX)
  have hu2 : 2 ≤ u := (le_max_right _ _).trans huU; have hu0 : 0 < u := lt_of_lt_of_le two_pos hu2
  have h1 : (j : ℝ) ≤ C_j * u := hj.trans <|
    mul_le_mul_of_nonneg_left (by nlinarith [sq_sqrt hu0.le, sqrt_nonneg u]) hCj.le
  have h2 : u ^ (-100 : ℤ) ≤ (u ^ (2 : ℕ))⁻¹ := by
    rw [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hstep : (j : ℝ) * u ^ (-100 : ℤ) ≤ log 2 :=
    ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by field_simp [hu0.ne'])).trans
      ((div_le_iff₀ hu0).mpr <| by
        linarith [(div_le_iff₀ hlog2).mp ((le_add_of_nonneg_right zero_le_one).trans
          ((le_max_left _ _).trans huU))])
  exact ((pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (u ^ (-100 : ℤ))])
    j).trans_eq (exp_nat_mul _ _).symm).trans ((exp_le_exp.mpr hstep).trans_eq (exp_log two_pos))
private lemma one_le_mul_rpow_neg {u B p : ℝ} (hu : 0 < u) (h : u ^ p ≤ B) : 1 ≤ B * u ^ (-p) := by
  rwa [rpow_neg hu.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hu p)]
private lemma rpow_zpow_neg {u p : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (u ^ p) ^ (-(n : ℤ)) = u ^ (-(p * n)) := by
  rw [zpow_neg, zpow_natCast, ← rpow_natCast, ← rpow_mul hu, rpow_neg hu]
private lemma const_rpow_le_self (c q : ℝ) (hc : 1 ≤ c) (hq : q ≤ 1) : c ^ q ≤ c :=
  (rpow_le_rpow_of_exponent_le hc hq).trans_eq (rpow_one c)
private lemma rpow_nonpos_le_one {u p : ℝ} (hu : 1 ≤ u) (hp : p ≤ 0) : u ^ p ≤ 1 :=
  (rpow_le_rpow_of_exponent_le hu hp).trans_eq (rpow_zero u)
private lemma prop4_2_deriv_bad_interval {X a b N M A C_j : ℝ} {j r : ℕ} (hA : 1 ≤ A)
    (hX_pos : 0 < X) (hlogX_ge1000 : 1000 ≤ log X) (hCj_log : 4 * C_j ^ 2 ≤ log X)
    (hXa : X ≤ a) (hb2X : b ≤ 2 * X) (hj : 2 ≤ j) (hj_bd : (j : ℝ) ≤ C_j * sqrt (log X))
    (hpow2 : ∀ t ∈ Set.Icc a b, t ^ (j - 1) ≤ 2 * X ^ (j - 1)) (hr1 : 1 ≤ r)
    (hr_le : (r : ℝ) ≤ log X) :
    let F := |N| / X + |M| / X ^ j; let α := (log X) ^ (4 * A); let f := fun s => N / s + M / s ^ j
    ∃ bad_r : List (ℝ × ℝ), bad_r.length ≤ 1 ∧
      (∀ uv ∈ bad_r, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ 16 * X * (log X) ^ (-3 * A)) ∧
      ∀ t ∈ Set.Icc a b, (∀ uv ∈ bad_r, t ≤ uv.1 ∨ uv.2 ≤ t) →
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F := by
  intro F α f; set u := log X; have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hlogX_ge1000
  have hF_nn : 0 ≤ F := by positivity
  set c_r : ℝ := (((r + j - 1).choose (j - 1) : ℕ) : ℝ); set M_r : ℝ := c_r * M
  have ⟨hc1, hc_pow⟩ := choose_add_sub_bounds r j (by omega)
  have hc_ge1 : (1 : ℝ) ≤ c_r := Nat.one_le_cast.mpr hc1
  have hMr_abs : |M_r| = c_r * |M| := by simp [M_r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c_r)]
  have hM_le_Mr : |M| ≤ |M_r| := hMr_abs ▸ le_mul_of_one_le_left (abs_nonneg _) hc_ge1
  have hpow_eq : X * X ^ (j - 1) = X ^ j := by
    conv_rhs => rw [show j = j - 1 + 1 by omega, pow_succ, mul_comm]
  have hcr_le : c_r ≤ u ^ (2 * r) := by
    have hsq : (C_j * sqrt u) ^ 2 = C_j ^ 2 * u := by rw [mul_pow, sq_sqrt hu0.le]
    have hj_le : (j : ℝ) ≤ u := hj_bd.trans (by nlinarith [sqrt_nonneg u])
    exact hc_pow.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by push_cast; nlinarith : ((r + j : ℕ) : ℝ) ≤ u ^ 2) r).trans_eq (pow_mul _ _ _).symm)
  have hupper (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F := by
    have ht0 : 0 < t := by linarith [ht.1]
    rw [scaled_iteratedDeriv_phase (by omega) r ht0]; have hXt : X ≤ t := hXa.trans ht.1
    have htri : |N + M_r / t ^ (j - 1)| ≤ c_r * |N| + c_r * |M| / X ^ (j - 1) :=
      (abs_add_le N (M_r / t ^ (j - 1))).trans <| by
        rw [abs_div, abs_of_pos (pow_pos ht0 _), hMr_abs]
        exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hc_ge1) (by gcongr)
    have hcr_α : c_r ≤ α ^ (r ^ 3 : ℕ) := hcr_le.trans <| by
      simp only [α, u, ← rpow_natCast, ← rpow_mul hu0.le]
      refine rpow_le_rpow_of_exponent_le (by linarith) ?_; push_cast
      have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
      nlinarith [show (1 : ℝ) ≤ r from Nat.one_le_cast.mpr hr1]
    refine ((?_ : _ ≤ (1 / X) * (c_r * |N| + c_r * |M| / X ^ (j - 1))).trans_eq
      (by simp only [F, ← hpow_eq]; ring : _ = c_r * F)).trans
        (mul_le_mul_of_nonneg_right hcr_α hF_nn)
    gcongr
  have h6log : α ^ (-(r ^ 3 : ℤ)) ≤ 1 / 6 * u ^ (-3 * A) := by
    have hr3 : (1 : ℝ) ≤ (r ^ 3 : ℕ) := mod_cast Nat.one_le_pow 3 r (by omega)
    refine ((by
      rw [show (-(r ^ 3 : ℤ)) = -((r ^ 3 : ℕ) : ℤ) by push_cast; rfl, rpow_zpow_neg hu0.le,
        ← rpow_add hu0]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith) :
      _ ≤ u ^ (-A) * u ^ (-3 * A))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -A ≤ -1)).trans
      (by rw [rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  by_cases hcase : |M_r| ≤ |N| * X ^ (j - 1) / 2
  · refine ⟨[], by simp, by simp, fun t ht _ => ⟨?_, hupper t ht⟩⟩
    have ht0 : 0 < t := by linarith [ht.1]
    rw [scaled_iteratedDeriv_phase (by omega) r ht0]
    have ht_le : t ≤ 2 * X := ht.2.trans hb2X; have hXt : X ≤ t := hXa.trans ht.1
    have hM_term : |M_r / t ^ (j - 1)| ≤ |N| / 2 := by
      rw [abs_div, abs_of_pos (pow_pos ht0 _)]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX_pos _)
        (pow_le_pow_left₀ hX_pos.le hXt _)).trans
        ((div_le_div_of_nonneg_right hcase (by positivity)).trans_eq (by field_simp [hX_pos.ne']))
    have htri : |N| / 2 ≤ |N + M_r / t ^ (j - 1)| := by
      have h := abs_add_le (N + M_r / t ^ (j - 1)) (-(M_r / t ^ (j - 1)))
      simp only [add_neg_cancel_right, abs_neg] at h; linarith
    have hM_le_N : |M| / X ^ j ≤ |N| / (2 * X) := by
      rw [← hpow_eq]; exact (div_le_div_of_nonneg_right (hM_le_Mr.trans hcase)
        (by positivity)).trans_eq (by field_simp [hX_pos.ne'])
    refine (mul_le_mul_of_nonneg_right (h6log.trans (mul_le_of_le_one_right (by norm_num)
      (rpow_nonpos_le_one (by linarith) (by linarith)))) hF_nn).trans ((?_ : 1 / 6 * F ≤
        (1 / (2 * X)) * (|N| / 2)).trans (by gcongr))
    simp only [F]; linarith [show |N| / (2 * X) = |N| / X / 2 by ring,
      show (1 / (2 * X)) * (|N| / 2) = 1 / 4 * (|N| / X) by ring]
  · push Not at hcase; have hMr_pos : 0 < |M_r| := lt_of_le_of_lt (by positivity) hcase
    set τ : ℝ := |M_r| / X ^ (j - 1) * u ^ (-3 * A); set R : ℝ := 8 * X * u ^ (-3 * A)
    have hR0 : 0 < R := by positivity
    let h : ℝ → ℝ := fun t => N + M_r / t ^ (j - 1)
    have hlow (t : ℝ) (ht : t ∈ Set.Icc a b) (hge : τ ≤ |h t|) :
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| := by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [scaled_iteratedDeriv_phase (by omega) r ht0]; have ht_le : t ≤ 2 * X := ht.2.trans hb2X
      have hMr_ge : F / 3 ≤ |M_r| / X ^ j := by
        have hdiv := div_lt_div_of_pos_right hcase (pow_pos hX_pos j)
        have h1 : |N| * X ^ (j - 1) / 2 / X ^ j = |N| / X / 2 := by
          rw [← hpow_eq]; field_simp [hX_pos.ne']
        simp only [F]; linarith [div_le_div_of_nonneg_right hM_le_Mr (pow_nonneg hX_pos.le j)]
      refine (?_ : _ ≤ 1 / 2 * (|M_r| / X ^ j) * u ^ (-3 * A)).trans ?_
      · exact (by linarith [mul_le_mul_of_nonneg_right h6log hF_nn] :
          _ ≤ 1 / 2 * (F / 3) * u ^ (-3 * A)).trans (by gcongr)
      · exact (by simp only [τ, ← hpow_eq]; field_simp [hX_pos.ne'] :
          _ = (1 / (2 * X)) * τ).le.trans (by gcongr)
    classical
    by_cases hex : ∃ t₀ ∈ Set.Icc a b, |h t₀| < τ
    · obtain ⟨t₀, ht₀, hht₀⟩ := hex
      refine ⟨[(t₀ - R, t₀ + R)], by simp, fun uv huv => ?_,
        fun t ht havoid => ⟨hlow t ht ?_, hupper t ht⟩⟩
      · simp only [List.mem_singleton] at huv; subst huv
        exact ⟨by linarith, (by simp only [R]; ring : t₀ + R - (t₀ - R) = _).le⟩
      · by_contra! hlt
        have mvt (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) (hRxy : R ≤ y - x) :
            2 * τ ≤ |h y - h x| := by
          let h' : ℝ → ℝ := fun s => -(((j - 1 : ℕ) : ℝ) * M_r) / s ^ j
          have hd (s : ℝ) (hs : s ∈ Set.Icc x y) : HasDerivAt h (h' s) s := by
            have hs0 : 0 < s := by linarith [hs.1]
            obtain ⟨m, hm⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
            refine ((hasDerivAt_const s N).add ?_).congr_deriv (zero_add _)
            simp only [h']; rw [show j - 1 = m + 1 by omega, hm]
            refine ((hasDerivAt_const s M_r).div (hasDerivAt_pow (m + 1) s)
              (pow_ne_zero _ hs0.ne')).congr_deriv ?_
            simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hs0.ne']; ring
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h h' hxy
            (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
            (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
          have hξ_ab : ξ ∈ Set.Icc a b := ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
          have hξ0 : 0 < ξ := by linarith [hξ_ab.1]
          have hξj : ξ ^ j ≤ 4 * X ^ j := by
            rw [show j = j - 1 + 1 by omega, pow_succ, pow_succ]
            nlinarith [hpow2 ξ hξ_ab, hξ_ab.2.trans hb2X, pow_nonneg hX_pos.le (j - 1)]
          have hh' : |M_r| / (4 * X ^ j) ≤ |h' ξ| := by
            simp only [h', abs_div, abs_neg, abs_mul, Nat.abs_cast, abs_of_pos (pow_pos hξ0 j)]
            refine (div_le_div_of_nonneg_left hMr_pos.le (pow_pos hξ0 j) hξj).trans ?_; gcongr
            exact le_mul_of_one_le_left hMr_pos.le (by exact_mod_cast (by omega : 1 ≤ j - 1))
          have hy_sub : 0 < y - x := sub_pos.mpr hxy
          rw [← (eq_div_iff hy_sub.ne').mp hslope, abs_mul, abs_of_pos hy_sub]
          exact ((by simp only [R, τ, ← hpow_eq]; field_simp [hX_pos.ne']; ring :
            2 * τ = |M_r| / (4 * X ^ j) * R).le).trans (mul_le_mul hh' hRxy hR0.le (abs_nonneg _))
        rcases havoid (t₀ - R, t₀ + R) (by simp) with h1 | h2
        · linarith [mvt t t₀ ht.1 ht₀.2 (by linarith) (by linarith), abs_sub (h t₀) (h t)]
        · linarith [mvt t₀ t ht₀.1 ht.2 (by linarith) (by linarith), abs_sub (h t) (h t₀)]
    · push Not at hex
      exact ⟨[], by simp, by simp, fun t ht _ => ⟨hlow t ht (hex t ht), hupper t ht⟩⟩
private lemma prop4_2_weyl_subinterval {X F A p q : ℝ} {f : ℝ → ℝ} (hA : 1 ≤ A) (hX2 : 2 ≤ X)
    (hu1000 : 1000 ≤ log X) (hX₄ : 2560 * (log X) ^ (126 * A + 1) ≤ X ^ ((1 : ℝ) / 40))
    (hp : X ≤ p) (hpq : p ≤ q) (hq : q ≤ 2 * X) (hF_small : (log X) ^ (6000 * A) ≤ F)
    (hF_big : F < X ^ (4 : ℕ)) (hf_smooth : ∀ t ∈ Set.Icc p q, ContDiffAt ℝ 5 f t)
    (h5_deriv : ∀ t ∈ Set.Icc p q, ((log X) ^ (4 * A)) ^ (-(5 ^ 3 : ℤ)) * F ≤
      t ^ 5 / ((5 : ℕ).factorial : ℝ) * |iteratedDeriv 5 f t| ∧
      t ^ 5 / ((5 : ℕ).factorial : ℝ) * |iteratedDeriv 5 f t| ≤
        ((log X) ^ (4 * A)) ^ (5 ^ 3 : ℕ) * F) :
    ‖∑ n ∈ Icc ⌈p⌉₊ ⌊q⌋₊, eChar (f n)‖ ≤ 641 * X * (log X) ^ (-A - 1) := by
  set u := log X; set α : ℝ := u ^ (4 * A); have hX_pos : 0 < X := lt_of_lt_of_le two_pos hX2
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu1000
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF_small
  have hα_ge1 : 1 ≤ α := one_le_rpow (by linarith) (by positivity)
  by_cases hne : ⌈p⌉₊ ≤ ⌊q⌋₊
  · set m₀ := ⌈p⌉₊; set n₀ := ⌊q⌋₊
    have hsub : Set.Icc (m₀ : ℝ) (n₀ : ℝ) ⊆ Set.Icc p q := fun t ht =>
      ⟨(Nat.le_ceil p).trans ht.1, ht.2.trans (Nat.floor_le (by linarith))⟩
    have hcard : ((Icc m₀ n₀).card : ℝ) ≤ 2 * X := (card_Icc_ceil_floor_le hpq).trans (by linarith)
    set lam₅ : ℝ := 15 / 4 * α ^ (-125 : ℤ) * (F / X ^ (5 : ℕ)); set eta₅ : ℝ := 32 * α ^ (250 : ℕ)
    have hα_n125 : α ^ (-125 : ℤ) = u ^ (-500 * A) := by
      rw [show (-125 : ℤ) = -((125 : ℕ) : ℤ) by norm_num, rpow_zpow_neg hu0.le]; congr 1; ring
    have hα_125 : α ^ (125 : ℕ) = u ^ (500 * A) := by
      simp only [α, ← rpow_natCast, ← rpow_mul hu0.le]; congr 1; ring
    have hα_250 : α ^ (250 : ℕ) = u ^ (1000 * A) := by
      simp only [α, ← rpow_natCast, ← rpow_mul hu0.le]; congr 1; ring
    have hf5_bounds : ∀ t ∈ Set.Icc (m₀ : ℝ) (n₀ : ℝ),
        lam₅ ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta₅ * lam₅ := fun t ht => by
      have ht_pq := hsub ht; have h5 := h5_deriv t ht_pq
      change α ^ (-(5 ^ 3 : ℤ)) * F ≤ _ ∧ _ ≤ α ^ (5 ^ 3 : ℕ) * F at h5
      rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num, show (-(5 ^ 3 : ℤ)) = -125 by norm_num,
        show (5 : ℕ) ^ 3 = 125 by norm_num] at h5
      have ht_geX : X ≤ t := hp.trans ht_pq.1; have ht_le2X : t ≤ 2 * X := ht_pq.2.trans hq
      have ht5_pos : 0 < t ^ (5 : ℕ) := pow_pos (lt_of_lt_of_le hX_pos ht_geX) 5
      have h5e : t ^ 5 / 120 * |iteratedDeriv 5 f t| = |iteratedDeriv 5 f t| * t ^ 5 / 120 := by
        ring
      refine ⟨?_, ?_⟩
      · calc lam₅ = 120 * α ^ (-125 : ℤ) * F / (32 * X ^ (5 : ℕ)) := by simp only [lam₅]; ring
          _ ≤ 120 * α ^ (-125 : ℤ) * F / t ^ (5 : ℕ) := by
              gcongr; exact (pow_le_pow_left₀ (by linarith) ht_le2X 5).trans_eq (by ring)
          _ ≤ |iteratedDeriv 5 f t| := (div_le_iff₀ ht5_pos).mpr (by linarith [h5.1, h5e])
      · calc |iteratedDeriv 5 f t|
            ≤ 120 * α ^ (125 : ℕ) * F / t ^ (5 : ℕ) :=
              (le_div_iff₀ ht5_pos).mpr (by linarith [h5.2, h5e])
          _ ≤ 120 * α ^ (125 : ℕ) * F / X ^ (5 : ℕ) := by gcongr
          _ = eta₅ * lam₅ := by
              simp only [eta₅, lam₅, hα_250, hα_n125, hα_125]
              have : u ^ (1000 * A) * u ^ (-500 * A) = u ^ (500 * A) := by
                rw [← rpow_add hu0]; congr 1; ring
              linear_combination (norm := ring) 120 * F / X ^ (5 : ℕ) * this.symm
    have hweyl := weyl_fifth_deriv (M := m₀) (N := n₀) (L_max := 2 * X) (by positivity)
      (by linarith [one_le_pow₀ hα_ge1 (n := 250)]) (by linarith) hcard
      (fun t ht => hf_smooth t (hsub ht)) hf5_bounds
    have heta_bd : eta₅ ^ ((1 : ℝ) / 8) ≤ 32 * u ^ (125 * A) := by
      rw [show eta₅ = 32 * u ^ (1000 * A) by rw [← hα_250],
        mul_rpow (by norm_num) (by positivity), ← rpow_mul hu0.le,
        show 1000 * A * (1 / 8) = 125 * A by ring]
      gcongr; exact const_rpow_le_self 32 (1 / 8) (by norm_num) (by norm_num)
    have hlam_bd : lam₅ ^ ((1 : ℝ) / 40) ≤ 4 * X ^ (-(1 : ℝ) / 40) := by
      have hlam_le : lam₅ ≤ 4 * X⁻¹ := by
        have hαn : α ^ (-125 : ℤ) ≤ 1 := hα_n125 ▸ rpow_nonpos_le_one (by linarith) (by linarith)
        have hFX : F / X ^ (5 : ℕ) ≤ X⁻¹ := (div_le_iff₀ (pow_pos hX_pos 5)).mpr
          (by linarith [show X⁻¹ * X ^ (5 : ℕ) = X ^ (4 : ℕ) by field_simp [hX_pos.ne']])
        refine (?_ : lam₅ ≤ 4 * 1 * X⁻¹).trans_eq (by ring); dsimp only [lam₅]; gcongr; norm_num
      refine ((rpow_le_rpow (by positivity) hlam_le (by norm_num)).trans_eq
        (mul_rpow (by norm_num) (by positivity))).trans ?_
      rw [← rpow_neg_one X, ← rpow_mul hX_pos.le, show (-1 : ℝ) * (1 / 40) = -(1 : ℝ) / 40 by ring]
      gcongr; exact const_rpow_le_self 4 (1 / 40) (by norm_num) (by norm_num)
    have hF_bd : (lam₅ * (2 * X) ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) ≤ u ^ (-126 * A - 1) := by
      have hge : u ^ (5500 * A) ≤ lam₅ * (2 * X) ^ (5 : ℕ) := by
        have hprod : lam₅ * (2 * X) ^ (5 : ℕ) = 120 * (u ^ (-500 * A) * F) := by
          simp only [lam₅, hα_n125]; field_simp [hX_pos.ne']; ring
        have hmul : u ^ (5500 * A) ≤ u ^ (-500 * A) * F :=
          ((by rw [← rpow_add hu0]; congr 1; ring :
            u ^ (5500 * A) = u ^ (-500 * A) * u ^ (6000 * A))).le.trans (by gcongr)
        rw [hprod]; linarith [show 0 ≤ u ^ (-500 * A) * F by positivity]
      refine (rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)).trans ?_
      rw [← rpow_mul hu0.le]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hw1 : 10 * (32 * u ^ (125 * A)) * (2 * X) * (4 * X ^ (-(1 : ℝ) / 40)) ≤
        X * u ^ (-A - 1) := by
      have hdiv : 2560 * u ^ (125 * A) * X ^ (-(1 : ℝ) / 40) ≤ u ^ (-A - 1) := by
        rw [neg_div, rpow_neg hX_pos.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hX_pos _),
          show 2560 * u ^ (125 * A) = u ^ (-A - 1) * (2560 * u ^ (126 * A + 1)) by
            rw [mul_left_comm, ← rpow_add hu0]; congr 2; ring]
        exact mul_le_mul_of_nonneg_left hX₄ (by positivity)
      exact ((by ring : _ = X * (2560 * u ^ (125 * A) * X ^ (-(1 : ℝ) / 40))).le).trans (by gcongr)
    have hw2 : 10 * (32 * u ^ (125 * A)) * (2 * X) * u ^ (-126 * A - 1) =
        640 * X * u ^ (-A - 1) := by
      rw [show 10 * (32 * u ^ (125 * A)) * (2 * X) * u ^ (-126 * A - 1) =
        640 * X * (u ^ (125 * A) * u ^ (-126 * A - 1)) by ring, ← rpow_add hu0]; congr 2; ring
    refine (hweyl.trans (?_ : _ ≤ 10 * (32 * u ^ (125 * A)) * (2 * X) *
      (4 * X ^ (-(1 : ℝ) / 40) + u ^ (-126 * A - 1)))).trans (by rw [mul_add]; linarith [hw1, hw2])
    gcongr
  · rw [Icc_eq_empty hne, sum_empty, norm_zero]; positivity
theorem proposition4_2 (hVin : VinogradovExpSum) :
    ∀ (ε A K C_j : ℝ), 0 < ε → 1 ≤ A → 0 < K → 0 < C_j → ∃ C : ℝ, 0 < C ∧
      ∀ (X a b N M : ℝ) (j : ℕ),
        2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
        2 ≤ j → (j : ℝ) ≤ C_j * Real.sqrt (Real.log X) →
        |N| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
        |M| ≤ K * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε)) →
        let F := |N| / X + |M| / X ^ j
        ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
          C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log X) ^ (150 * A + 1) +
            (Real.log X) ^ (-A)) := by
  intro ε A K C_j hε hA hK hCj; obtain ⟨C_vin, hC_vin_pos, hVin_bound⟩ := hVin
  set ε' : ℝ := min ε (1 / 4); have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _; have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨X₁, hX₁3, hX₁⟩ := exists_short_interval_pow_le_two hCj
  obtain ⟨X₂, hX₂3, hX₂⟩ := exists_log_pow_le_exp_rpow (C := max (2 * K) 1) (p := 0)
    (q := (3 : ℝ) / 2 - ε') (c := 1) (by linarith) one_pos
  obtain ⟨U_vin, hU_vin3, hU_vin⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 16001 * A) (p := 1) (q := 2 * ε') (by positivity)
  obtain ⟨X₃, hX₃3, hX₃⟩ := exists_log_pow_le_exp_rpow (C := C_vin) (p := 5 * A + 2)
    (q := 2 * ε') (c := (2 : ℝ) ^ (-20 : ℤ)) (by positivity) (by positivity)
  obtain ⟨X₄, hX₄3, hX₄⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 2560) (p := 126 * A + 1) (q := (1 : ℝ) / 40) (by norm_num)
  obtain ⟨X₅, hX₅3, hX₅⟩ := exists_const_mul_log_rpow_le_rpow (C := 1) (p := 3 * A) (q := 1) one_pos
  set U₀ : ℝ := U_vin + 1000 + 4 * C_j ^ 2; set X₀ : ℝ := X₁ + X₂ + X₃ + X₄ + X₅ + exp U₀
  have hlog2 := log_pos one_lt_two; have hlogX₀ : 0 < log X₀ := log_pos (by linarith [exp_pos U₀])
  set C_small : ℝ := (1 / (log 2) ^ (100 : ℕ) + 2) * (log X₀) ^ A; set C : ℝ := 1500 + C_small
  have hCs_le : C_small ≤ C := le_add_of_nonneg_left (by norm_num)
  have hC1500 : (1500 : ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, by positivity, fun X a b N M j hX2 hXa hab hb hj hj_bd hN hM => ?_⟩
  intro F; set u := log X; set f : ℝ → ℝ := fun s => N / s + M / s ^ j
  have hX_pos : 0 < X := lt_of_lt_of_le two_pos hX2; have hF_nn : 0 ≤ F := by positivity
  have hu0 : 0 < u := log_pos (lt_of_lt_of_le one_lt_two hX2)
  have htriv_card : ‖∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤ ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [norm_eChar])
  by_cases hX_small : X < X₀
  · have h4 : X / u ^ (100 : ℕ) ≤ X / (log 2) ^ (100 : ℕ) := by gcongr; exact log_le_log two_pos hX2
    have hcard : ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ (1 / (log 2) ^ (100 : ℕ) + 2) * X :=
      (card_Icc_ceil_floor_le hab).trans
        (by linarith [show X / (log 2) ^ (100 : ℕ) = 1 / (log 2) ^ (100 : ℕ) * X by ring])
    have hinv := one_le_mul_rpow_neg hu0
      (rpow_le_rpow hu0.le (log_le_log hX_pos hX_small.le) (by linarith) : u ^ A ≤ (log X₀) ^ A)
    have h1 : ‖∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤ C * X * u ^ (-A) :=
      (((htriv_card.trans hcard).trans (le_mul_of_one_le_right (by positivity) hinv)).trans_eq
        (by simp only [C_small]; ring : _ = C_small * X * u ^ (-A))).trans (by gcongr)
    linarith [show 0 ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * u ^ (150 * A + 1)) by positivity]
  push Not at hX_small
  have hU_le : U₀ ≤ u := by simpa [u] using log_le_log (exp_pos U₀) (by linarith : exp U₀ ≤ X)
  have hu1000 : 1000 ≤ u := by linarith [sq_nonneg C_j, hU_vin3]
  have hCj_log : 4 * C_j ^ 2 ≤ u := by linarith [sq_nonneg C_j, hU_vin3]
  have hb2X : b ≤ 2 * X := by
    linarith [div_le_self hX_pos.le (one_le_pow₀ (by linarith) : 1 ≤ u ^ (100 : ℕ))]
  by_cases hF_small : F < u ^ (6000 * A)
  · have h1F_le : 1 + F ≤ 2 * u ^ (6000 * A) := by
      linarith [one_le_rpow (by linarith : 1 ≤ u) (by positivity : 0 ≤ 6000 * A)]
    have hpow_ge : (1 : ℝ) ≤ (1 + F) ^ (-(1 : ℝ) / 40) * u ^ (150 * A + 1) := by
      rw [mul_comm, neg_div]; refine one_le_mul_rpow_neg (by positivity) ?_
      refine ((rpow_le_rpow (by positivity) h1F_le (by norm_num)).trans_eq
        (mul_rpow (by norm_num) (by positivity))).trans ?_
      rw [← rpow_mul hu0.le, show 6000 * A * (1 / 40) = 150 * A by ring, rpow_add hu0,
        rpow_one, mul_comm (u ^ (150 * A))]
      gcongr; linarith [const_rpow_le_self 2 (1 / 40) (by norm_num) (by norm_num)]
    have hc : ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 2 * X := (card_Icc_ceil_floor_le hab).trans (by linarith)
    exact ((htriv_card.trans hc).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_le_of_nonneg hpow_ge (rpow_nonneg hu0.le (-A))))).trans (by gcongr; linarith)
  push Not at hF_small
  have hF_ge1 : 1 ≤ F := (one_le_rpow (by linarith) (by positivity)).trans hF_small
  have hF_pos : 0 < F := lt_of_lt_of_le one_pos hF_ge1
  have hlogF_le : log F ≤ 2 * u ^ ((3 : ℝ) / 2 - ε') := by
    have hexp_le : exp (u ^ ((3 : ℝ) / 2 - ε)) ≤ exp (u ^ ((3 : ℝ) / 2 - ε')) :=
      exp_le_exp.mpr (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h1 : |N| / X ≤ K * exp (u ^ ((3 : ℝ) / 2 - ε')) :=
      (div_le_self (abs_nonneg _) (by linarith)).trans (hN.trans (by gcongr))
    have h2 : |M| / X ^ j ≤ K * exp (u ^ ((3 : ℝ) / 2 - ε')) :=
      (div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))).trans (hM.trans (by gcongr))
    have h2K : 2 * K ≤ exp (u ^ ((3 : ℝ) / 2 - ε')) :=
      (le_max_left (2 * K) 1).trans (by simpa [u] using hX₂ X (by linarith [exp_pos U₀]))
    have hF_exp : F ≤ exp (2 * u ^ ((3 : ℝ) / 2 - ε')) :=
      ((by simp only [F]; linarith : F ≤ 2 * K * exp (u ^ ((3 : ℝ) / 2 - ε')))).trans
        ((mul_le_mul_of_nonneg_right h2K (exp_nonneg _)).trans_eq (by rw [← exp_add, two_mul]))
    simpa using log_le_log hF_pos hF_exp
  set R_vin : ℕ := 10 * ⌈log F / u⌉₊ + 1; set R_max : ℕ := 5 + R_vin
  have hR_max_le : (R_max : ℝ) ≤ u := by
    have hratio : log F / u ≤ 2 * sqrt u := by
      rw [sqrt_eq_rpow]
      calc log F / u ≤ 2 * u ^ ((3 : ℝ) / 2 - ε') / u ^ (1 : ℝ) := by rw [rpow_one]; gcongr
        _ = 2 * u ^ ((1 : ℝ) / 2 - ε') := by rw [mul_div_assoc, ← rpow_sub hu0]; congr 2; ring
        _ ≤ 2 * u ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
    have hceil : (⌈log F / u⌉₊ : ℝ) ≤ 2 * sqrt u + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hF_ge1) hu0.le)).le.trans (by linarith)
    have h30u : 30 * sqrt u ≤ u := (mul_le_mul_of_nonneg_right
      ((le_sqrt (by norm_num) hu0.le).mpr (by linarith)) (sqrt_nonneg u)).trans_eq
        (mul_self_sqrt hu0.le)
    simp only [R_max, R_vin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hpow2 : ∀ t ∈ Set.Icc a b, t ^ (j - 1) ≤ 2 * X ^ (j - 1) := fun t ht => by
    have h1 : t ≤ X * (1 + u ^ (-100 : ℤ)) := by
      rw [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      have := ht.2.trans hb; rw [div_eq_mul_inv] at this; linarith
    have h2 := hX₁ X (by linarith [exp_pos U₀]) (j - 1)
      ((Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj_bd)
    exact ((pow_le_pow_left₀ (by linarith [ht.1]) h1 (j - 1)).trans_eq (mul_pow _ _ _)).trans
      (by linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hX_pos.le (j - 1))])
  set α : ℝ := u ^ (4 * A); have hα_ge1 : 1 ≤ α := one_le_rpow (by linarith) (by positivity)
  set Δ : ℝ := 16 * X * u ^ (-3 * A); have hΔ_nn : 0 ≤ Δ := by positivity
  have hbad_each (r : ℕ) (hr1 : 1 ≤ r) (hr_max : r ≤ R_max) :=
    prop4_2_deriv_bad_interval (N := N) (M := M) hA hX_pos hu1000 hCj_log hXa hb2X hj hj_bd hpow2
      hr1 ((Nat.cast_le.mpr hr_max).trans hR_max_le)
  classical
  let badFor (r : ℕ) : List (ℝ × ℝ) :=
    if h : 1 ≤ r ∧ r ≤ R_max then (hbad_each r h.1 h.2).choose else []
  have hbf {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ R_max) : (badFor r).length ≤ 1 ∧
      (∀ uv ∈ badFor r, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ) ∧
      (∀ t ∈ Set.Icc a b, (∀ uv ∈ badFor r, t ≤ uv.1 ∨ uv.2 ≤ t) →
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F) := by
    simpa only [badFor, dif_pos (And.intro hr1 hr2)] using (hbad_each r hr1 hr2).choose_spec
  let badAll : List (ℝ × ℝ) := (List.range' 1 R_max).flatMap badFor
  have hb_len : badAll.length ≤ R_max := (length_flatMap_le_length fun r hr => by
    rw [List.mem_range'] at hr; exact (hbf (by omega) (by omega)).1).trans (by simp)
  have hbadAll_spec : ∀ uv ∈ badAll, uv.1 < uv.2 ∧ uv.2 - uv.1 ≤ Δ := fun uv huv => by
    obtain ⟨r, hr, huv_r⟩ := List.mem_flatMap.mp huv
    rw [List.mem_range'] at hr; exact (hbf (by omega) (by omega)).2.1 uv huv_r
  obtain ⟨good, hG_len, hG_pw, hG_valid, hG_avoid, hG_cov⟩ :=
    excise_open_intervals (by linarith) hab hΔ_nn badAll hbadAll_spec
  have hderiv_good (pq : ℝ × ℝ) (hpq : pq ∈ good) (r : ℕ) (hr1 : 1 ≤ r) (hr_max : r ≤ R_max)
      (t : ℝ) (ht : t ∈ Set.Icc pq.1 pq.2) :=
    let hv := hG_valid pq hpq
    (hbf hr1 hr_max).2.2 t ⟨hv.1.trans ht.1, ht.2.trans hv.2.2⟩ fun uv huv => hG_avoid pq hpq uv
      (List.mem_flatMap.mpr ⟨r, List.mem_range'.mpr ⟨r - 1, by omega, by omega⟩, huv⟩) t ht
  have hgood_bound (pq : ℝ × ℝ) (hpq : pq ∈ good) :
      ‖∑ n ∈ Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖ ≤ 641 * X * u ^ (-A - 1) := by
    have hv := hG_valid pq hpq
    have hp_geX : X ≤ pq.1 := hXa.trans hv.1; have hq_le2X : pq.2 ≤ 2 * X := hv.2.2.trans hb2X
    by_cases hF_big : X ^ (4 : ℕ) ≤ F
    · have hlogF_pos : 0 < log F := log_pos (by linarith [pow_le_pow_left₀ zero_le_two hX2 4])
      have hlogF_sq : (log F) ^ 2 ≤ 4 * u ^ (3 - 2 * ε') := by
        refine (pow_le_pow_left₀ hlogF_pos.le hlogF_le 2).trans_eq ?_
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← rpow_natCast, ← rpow_mul hu0.le]
        congr 2; push_cast; ring
      have hU_bd : 16001 * A * log u ≤ u ^ (2 * ε') := by
        simpa [rpow_one] using hU_vin u (by linarith [sq_nonneg C_j])
      have hvin_cond : log α * (log F) ^ 2 / u ^ 3 < (10 : ℝ) ^ (-3 : ℤ) := by
        have hloglog_pos : 0 < log u := log_pos (by linarith)
        rw [log_rpow hu0]
        refine (?_ : _ ≤ 4 * A * log u * (4 * u ^ (3 - 2 * ε')) / u ^ 3).trans_lt ?_
        · gcongr
        · rw [show 4 * A * log u * (4 * u ^ (3 - 2 * ε')) / u ^ 3 =
            16 * A * log u * (u ^ (3 - 2 * ε') / u ^ (3 : ℝ)) by rw [rpow_ofNat]; ring,
            ← rpow_sub hu0, show 3 - 2 * ε' - 3 = -(2 * ε') by ring, rpow_neg hu0.le,
            ← div_eq_mul_inv, show (10 : ℝ) ^ (-3 : ℤ) = (1000 : ℝ)⁻¹ by norm_num,
            div_lt_iff₀ (rpow_pos_of_pos hu0 _)]
          linarith [show 0 < A * log u by positivity]
      have hvin := hVin_bound X F α pq.1 pq.2 f hX2 hF_big hα_ge1 hp_geX hv.2.1 hq_le2X
        (fun r hr1 hr_le t ht => hderiv_good pq hpq r hr1
          (by change r ≤ 10 * ⌈log F / u⌉₊ + 1 at hr_le; omega) t ht)
        (fun t ht => (contDiffAt_phase (by linarith [ht.1]) R_vin).contDiffWithinAt) hvin_cond
      have hexp_decay : exp (-((2 : ℝ) ^ (-18 : ℤ)) * u ^ 3 / (log F) ^ 2) ≤
          exp (-((2 : ℝ) ^ (-20 : ℤ)) * u ^ (2 * ε')) := exp_le_exp.mpr <| by
        have hratio : u ^ (2 * ε') / 4 ≤ u ^ 3 / (log F) ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (pow_pos hlogF_pos 2)]
          exact (mul_le_mul_of_nonneg_left hlogF_sq (by positivity)).trans_eq
            (by rw [mul_left_comm, ← rpow_add hu0, show 2 * ε' + (3 - 2 * ε') = 3 by ring,
              rpow_ofNat, mul_comm])
        rw [mul_div_assoc, show (2 : ℝ) ^ (-20 : ℤ) = (2 : ℝ) ^ (-18 : ℤ) / 4 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-18 : ℤ))]
      have h1 : C_vin * u ^ (5 * A + 1) * exp (-((2 : ℝ) ^ (-20 : ℤ)) * u ^ (2 * ε')) ≤ 1 := by
        rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
        exact (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC_vin_pos.le).trans
          (hX₃ X (by linarith [exp_pos U₀]))
      have hrew : C_vin * α * X = X * u ^ (-A - 1) * (C_vin * u ^ (5 * A + 1)) := by
        simp only [α]; rw [show C_vin * u ^ (4 * A) * X = X * C_vin * u ^ (4 * A) by ring,
          show X * u ^ (-A - 1) * (C_vin * u ^ (5 * A + 1)) =
            X * C_vin * (u ^ (-A - 1) * u ^ (5 * A + 1)) by ring, ← rpow_add hu0]
        congr 2; ring
      exact (hvin.trans (mul_le_mul_of_nonneg_left hexp_decay (by positivity))).trans <| by
        rw [hrew, mul_assoc]; exact (mul_le_of_le_one_right (by positivity) h1).trans
          (by linarith [show 0 ≤ X * u ^ (-A - 1) by positivity])
    · push Not at hF_big
      exact prop4_2_weyl_subinterval hA hX2 hu1000 (hX₄ X (by linarith [exp_pos U₀])) hp_geX
        hv.2.1 hq_le2X hF_small hF_big (fun t ht => contDiffAt_phase (by linarith [ht.1]) 5)
        (hderiv_good pq hpq 5 (by norm_num) (by omega))
  have hexc := norm_sum_Icc_le_excised (by linarith) hab hΔ_nn badAll hbadAll_spec good
    hG_pw hG_valid hG_cov (fun n => eChar (f n)) (fun _ => (norm_eChar _).le)
  let gs := good.map fun pq => ‖∑ n ∈ Icc ⌈pq.1⌉₊ ⌊pq.2⌋₊, eChar (f n)‖
  have hgood_sum : gs.sum ≤ (good.length : ℝ) * (641 * X * u ^ (-A - 1)) := by
    simpa [gs, nsmul_eq_mul] using List.sum_le_card_nsmul gs (641 * X * u ^ (-A - 1))
      (by intro y hy; obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hy; exact hgood_bound pq hpq)
  have hgood_len_r : (good.length : ℝ) ≤ 2 * u := by
    have : (good.length : ℝ) ≤ R_max + 1 := mod_cast hG_len.trans (Nat.add_le_add_right hb_len 1)
    linarith
  have hgood_final : gs.sum ≤ 1282 * X * u ^ (-A) :=
    ((hgood_sum.trans (mul_le_mul_of_nonneg_right hgood_len_r (by positivity))).trans_eq (by ring :
      (2 * u) * (641 * X * u ^ (-A - 1)) = 1282 * X * (u * u ^ (-A - 1)))).trans_eq
      (by rw [← rpow_one_add' hu0.le (by linarith)]; ring_nf)
  have hbad_final : (badAll.length : ℝ) * (Δ + 1) ≤ 17 * X * u ^ (-A) := by
    have h5 := hX₅ X (by linarith [exp_pos U₀]); rw [one_mul, rpow_one] at h5
    have h1_le : 1 ≤ X * u ^ (-3 * A) := by simpa [neg_mul] using one_le_mul_rpow_neg hu0 h5
    have hbad_r : (badAll.length : ℝ) ≤ u := (Nat.cast_le.mpr hb_len).trans hR_max_le
    refine ((mul_le_mul hbad_r (by simp only [Δ]; linarith : Δ + 1 ≤ 17 * X * u ^ (-3 * A))
      (by positivity) hu0.le).trans_eq ?_).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - 3 * A ≤ -A)) (by positivity))
    rw [show u * (17 * X * u ^ (-3 * A)) = 17 * X * (u ^ (1 : ℝ) * u ^ (-3 * A)) by
      rw [rpow_one]; ring, ← rpow_add hu0]; congr 2; ring
  have htot : ‖∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤ C * X * u ^ (-A) :=
    ((hexc.trans (add_le_add hgood_final hbad_final)).trans_eq
      (by ring : 1282 * X * u ^ (-A) + 17 * X * u ^ (-A) = 1299 * (X * u ^ (-A)))).trans
      ((mul_le_mul_of_nonneg_right (by linarith [hC1500]) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm)
  linarith [show 0 ≤ C * X * ((1 + F) ^ (-(1 : ℝ) / 40) * u ^ (150 * A + 1)) by positivity]
lemma norm_sum_Ioc_sub_Icc_le_one {a b : ℝ} (ha : 0 ≤ a) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g n) - ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, g n‖ ≤ 1 := by
  by_cases hInt : (⌊a⌋₊ : ℝ) = a
  · rw [show ⌈a⌉₊ = ⌊a⌋₊ by conv_lhs => rw [← hInt]; exact Nat.ceil_natCast _]
    by_cases hle : ⌊a⌋₊ ≤ ⌊b⌋₊
    · rw [show Icc ⌊a⌋₊ ⌊b⌋₊ = insert ⌊a⌋₊ (Ioc ⌊a⌋₊ ⌊b⌋₊) by
        ext n; simp only [mem_Icc, mem_insert, mem_Ioc]; omega, sum_insert (by simp)]
      simpa using hg ⌊a⌋₊
    · rw [Ioc_eq_empty_of_le (by omega), Icc_eq_empty hle]; simp
  · have hlt : (⌊a⌋₊ : ℝ) < a := lt_of_le_of_ne (Nat.floor_le ha) hInt
    have h1 : ⌊a⌋₊ < ⌈a⌉₊ := by by_contra! h; linarith [(Nat.le_ceil a).trans (Nat.cast_le.mpr h)]
    have h2 : ⌈a⌉₊ ≤ ⌊a⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one a).le)
    rw [show Ioc ⌊a⌋₊ ⌊b⌋₊ = Icc ⌈a⌉₊ ⌊b⌋₊ by
      rw [show ⌈a⌉₊ = ⌊a⌋₊ + 1 by omega]; ext n; simp only [mem_Ioc, mem_Icc]; omega]; simp
theorem proposition4_2_Ioc (hVin : VinogradovExpSum) :
    ∀ (ε A K C_j : ℝ), 0 < ε → 1 ≤ A → 0 < K → 0 < C_j → ∃ C : ℝ, 0 < C ∧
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
  have hlogX₁_nn : 0 ≤ (log X₁) ^ A / 2 :=
    div_nonneg (rpow_nonneg (log_nonneg (by linarith)) A) (by norm_num)
  set C₂ : ℝ := 1 + (log X₁) ^ A / 2
  refine ⟨C₁ + C₂, by positivity, fun X a b N M j hX2 hXa hab hb hj hj_bd hN hM => ?_⟩
  intro F; let g (n : ℕ) := eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)
  have hmain := hprop X a b N M j hX2 hXa hab hb hj hj_bd hN hM
  have hdiff := norm_sum_Ioc_sub_Icc_le_one (a := a) (b := b) (by linarith) g
    fun _ => (norm_eChar _).le
  have hlogX_pos : 0 < log X := log_pos (by linarith)
  have h1_le : (1 : ℝ) ≤ C₂ * X * (log X) ^ (-A) := by
    by_cases hX : X₁ ≤ X
    · have h := hX₁ X hX; rw [one_mul, rpow_one] at h
      exact ((by linarith [one_le_mul_rpow_neg hlogX_pos h] :
        (1 : ℝ) ≤ 1 * (X * (log X) ^ (-A))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlogX₁_nn)
          (by positivity))).trans_eq (by ring)
    · push Not at hX
      have hinv := one_le_mul_rpow_neg hlogX_pos
        (rpow_le_rpow hlogX_pos.le (log_le_log (by linarith) hX.le) (by linarith) :
          (log X) ^ A ≤ (log X₁) ^ A)
      exact ((by linarith : (1 : ℝ) ≤ ((log X₁) ^ A / 2) * 2 * (log X) ^ (-A))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left zero_le_one) hX2 two_pos.le
          (by positivity)) (by positivity))
  have htri := norm_add_le ((∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g n) - ∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, g n)
    (∑ n ∈ Icc ⌈a⌉₊ ⌊b⌋₊, g n)
  rw [sub_add_cancel] at htri; have hF_nn : 0 ≤ F := by positivity
  linarith [show 0 ≤ C₂ * X * ((1 + F) ^ (-(1 : ℝ) / 40) * (log X) ^ (150 * A + 1)) by positivity]

end SingmastersConjecture.Equidistribution
