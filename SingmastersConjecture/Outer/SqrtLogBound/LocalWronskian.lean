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

public import SingmastersConjecture.Outer.SqrtLogBound.BernoulliCurve
public import SingmastersConjecture.Outer.SqrtLogBound.PolyaECT

/-!
# Local Wronskians of the recentered Bernoulli curve (Step C bridge and Step D contradiction)

This module (Wave-2 helper for `SqrtLogBound.lean`) proves:

1. **Global-to-local recentering (`realWronskian_realSystem2_recenter`, `_realSystem1_recenter`)**:
   relating the Wronskian of `realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0)` at `w_*` to
   the Wronskian at `0` around `u_* = u0 + w_* / λ(u0)`, with exact scaling factor
   `α^(ab + ac + bc) · β^(b + 2c)`.
2. **Complex-to-real bridge at `ζ = 0`** (`realWronskian_GhatC_eq_complex_det_dn2`, `_dn1`, and
   exponential models): matching `HermitePade`'s `hpSystem2` / `hpSystem1` ordering definitionally.
3. **Complete Step D Pólya-ECT + Cramer contradictions** (`false_of_local_wronskian_ratio_dn2`,
   `false_of_local_wronskian_ratio_dn1`): combining `PolyaECT.det_eval_ge_of_polya_ect`,
   convexity of the prefix exponents `shapeF` / `shapeG`, telescoping of Pólya ratios, and
   `PolyaECT.cramer_mul_det_le` to derive `False` from Step B's local relation and Step C's
   two-sided local Wronskian bounds.
-/

@[expose] public section

open scoped ContDiff
open Matrix Finset

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- The real curve `G1(w) = Re (GhatC L K u0 w)` (first non-polynomial block). -/
noncomputable def curveG1 (L : ℝ) (K : ℕ) (u0 w : ℝ) : ℝ := (GhatC L K u0 (w : ℂ)).re

/-- The real curve `G2(w) = Re ((GhatC L K u0 w) ^ 2)` (second non-polynomial block). -/
noncomputable def curveG2 (L : ℝ) (K : ℕ) (u0 w : ℝ) : ℝ := ((GhatC L K u0 (w : ℂ)) ^ 2).re

/-- The recentered point `u_*(w) = u0 + w / λ(u0)`, with `λ = deriv (gReal L)`. -/
noncomputable def recenterU (L u0 w : ℝ) : ℝ := u0 + w / deriv (gReal L) u0

/-- The slope ratio `α(w) = λ(u_*(w)) / λ(u0)`. -/
noncomputable def recenterAlpha (L u0 w : ℝ) : ℝ :=
  deriv (gReal L) (recenterU L u0 w) / deriv (gReal L) u0

/-- The amplitude ratio `β(w) = exp (gReal L (u_*(w)) - gReal L u0)`. -/
noncomputable def recenterBeta (L u0 w : ℝ) : ℝ :=
  Real.exp (gReal L (recenterU L u0 w) - gReal L u0)

/-! ### Constant column operations -/

/-- Constant column operations: `W(∑_t T_{t s} φ_t)(x) = det T · W(φ)(x)`. -/
theorem realWronskian_mul_matrix {n : ℕ} (φ : Fin n → ℝ → ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    {x : ℝ} (hφ : ∀ t, ContDiffAt ℝ n (φ t) x) :
    realWronskian n (fun s y => ∑ t, T t s * φ t y) x = T.det * realWronskian n φ x := by
  unfold realWronskian
  rw [mul_comm, ← Matrix.det_mul]
  congr 1
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hr : ((r : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast r.isLt.le
  rw [iteratedDeriv_fun_sum fun t _ => contDiffAt_const.mul ((hφ t).of_le hr)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [iteratedDeriv_const_mul_field, mul_comm]

/-! ### Affine rescaling of `realSystem2` -/

/-- Block offset of column `k` of `realSystem2 a b c`: `0`, `a`, `a + b` on the three blocks. -/
private def rc_off (a b k : ℕ) : ℕ := if k < a then 0 else if k < a + b then a else a + b

/-- Block selector for column `k` of `realSystem2 a b c`. -/
private def rc_blk {X : Type} (a b k : ℕ) (x0 x1 x2 : X) : X :=
  if k < a then x0 else if k < a + b then x1 else x2

/-- The block offset of column `k` is at most `k`. -/
private lemma rc_off_le (a b k : ℕ) : rc_off a b k ≤ k := by
  unfold rc_off; split_ifs <;> omega

/-- Columns `k` with `off s ≤ k ≤ s` lie in the block of `s`. -/
private lemma rc_same_block {a b k s : ℕ} (h1 : rc_off a b s ≤ k) (h2 : k ≤ s) :
    rc_off a b k = rc_off a b s ∧
      ∀ {X : Type} (x0 x1 x2 : X), rc_blk a b k x0 x1 x2 = rc_blk a b s x0 x1 x2 := by
  unfold rc_off at h1
  unfold rc_off rc_blk
  refine ⟨?_, fun x0 x1 x2 => ?_⟩ <;> split_ifs at h1 ⊢ <;> first | rfl | omega

/-- Uniform form of the columns of `realSystem2`. -/
private lemma rc_realSystem2_eq (a b c : ℕ) (G1 G2 : ℝ → ℝ) (s : Fin (a + b + c)) (x : ℝ) :
    realSystem2 a b c G1 G2 s x =
      x ^ ((s : ℕ) - rc_off a b s) * rc_blk a b s (fun _ => (1 : ℝ)) G1 G2 x := by
  unfold realSystem2 rc_off rc_blk
  split_ifs <;> simp

/-- Upper unitriangular binomial matrix: re-expands `(u + y) ^ (s - off s)` in the monomials
of the block of column `s`. -/
private noncomputable def rc_T (a b : ℕ) (y : ℝ) (t s : ℕ) : ℝ :=
  if rc_off a b s ≤ t ∧ t ≤ s then
    ((s - rc_off a b s).choose (t - rc_off a b s) : ℝ) * y ^ (s - t)
  else 0

/-- The binomial re-expansion of a shifted column in the block monomials. -/
private lemma rc_binom (a b n : ℕ) (H1 H2 : ℝ → ℝ) (y u : ℝ) {s : ℕ} (hs : s < n) :
    (u + y) ^ (s - rc_off a b s) * rc_blk a b s (fun _ => (1 : ℝ)) H1 H2 u =
      ∑ k ∈ range n, rc_T a b y k s *
        (u ^ (k - rc_off a b k) * rc_blk a b k (fun _ => (1 : ℝ)) H1 H2 u) := by
  have ho := rc_off_le a b s
  rw [← Finset.sum_subset (s₁ := Ico (rc_off a b s) (s + 1))]
  · rw [Finset.sum_Ico_eq_sum_range, show s + 1 - rc_off a b s = (s - rc_off a b s) + 1 by omega,
      add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s - rc_off a b s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨h1, h2⟩ := rc_same_block (a := a) (b := b) (k := rc_off a b s + j) (s := s)
      (by omega) (by omega)
    rw [h1, h2, rc_T, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      show s - (rc_off a b s + j) = s - rc_off a b s - j by omega]
    ring
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  · intro k _ hk
    rw [Finset.mem_Ico] at hk
    rw [rc_T, if_neg (by omega), zero_mul]

/-- Splitting a product over `range (a + b + c)` along the three blocks. -/
private lemma rc_prod_blocks (a b c : ℕ) (f : ℕ → ℝ) :
    ∏ k ∈ range (a + b + c), f k =
      (∏ k ∈ range a, f k) * (∏ k ∈ range b, f (a + k)) * ∏ k ∈ range c, f (a + b + k) := by
  rw [Finset.prod_range_add, Finset.prod_range_add]

/-- Affine rescaling of `realSystem2`: if `G_i (w + ζ / α) = β ^ i H_i ζ`, then
`W(G)(w) = α ^ (ab + ac + bc) β ^ (b + 2c) W(H)(0)`. -/
theorem realWronskian_realSystem2_affine_rescale (a b c : ℕ) (G1 G2 H1 H2 : ℝ → ℝ)
    {α β w : ℝ} (hα : α ≠ 0) (h1 : ∀ ζ, G1 (w + ζ / α) = β * H1 ζ)
    (h2 : ∀ ζ, G2 (w + ζ / α) = β ^ 2 * H2 ζ)
    (hH1 : ContDiffAt ℝ (a + b + c) H1 0) (hH2 : ContDiffAt ℝ (a + b + c) H2 0) :
    realWronskian (a + b + c) (realSystem2 a b c G1 G2) w =
      α ^ (a * b + a * c + b * c) * β ^ (b + 2 * c) *
        realWronskian (a + b + c) (realSystem2 a b c H1 H2) 0 := by
  let cv : Fin (a + b + c) → ℝ := fun s =>
    α⁻¹ ^ ((s : ℕ) - rc_off a b s) * rc_blk a b s 1 β (β ^ 2)
  let T : Matrix (Fin (a + b + c)) (Fin (a + b + c)) ℝ := Matrix.of fun t s => rc_T a b (α * w) t s
  have hχd : ∀ t, ContDiffAt ℝ (a + b + c : ℕ) (realSystem2 a b c H1 H2 t) 0 := by
    intro t
    have hfeq : realSystem2 a b c H1 H2 t =
        fun x => x ^ ((t : ℕ) - rc_off a b t) * rc_blk a b t (fun _ => (1 : ℝ)) H1 H2 x :=
      funext fun x => rc_realSystem2_eq a b c H1 H2 t x
    rw [hfeq]
    refine ContDiffAt.mul (by fun_prop) ?_
    unfold rc_blk
    split_ifs
    · exact contDiffAt_const
    · exact_mod_cast hH1
    · exact_mod_cast hH2
  have hT : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun s _ => ?_
      simp only [T, Matrix.of_apply, rc_T]
      rw [if_pos ⟨rc_off_le a b s, le_rfl⟩, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
        mul_one]
    · intro i j hij
      have hij' : (j : ℕ) < i := hij
      simp only [T, Matrix.of_apply, rc_T]
      rw [if_neg (by omega)]
  have hblk : ∀ (k : ℕ) (u : ℝ), rc_blk a b k (fun _ => (1 : ℝ)) G1 G2 (α⁻¹ * u + w) =
      rc_blk a b k 1 β (β ^ 2) * rc_blk a b k (fun _ => (1 : ℝ)) H1 H2 u := by
    intro k u
    have hu : α⁻¹ * u + w = w + u / α := by ring
    unfold rc_blk
    split_ifs
    · simp
    · rw [hu, h1]
    · rw [hu, h2]
  have hfun : (fun s u => realSystem2 a b c G1 G2 s (α⁻¹ * u + w)) =
      fun s u => cv s * ∑ t, T t s * realSystem2 a b c H1 H2 t u := by
    funext s u
    have hsum : ∑ t, T t s * realSystem2 a b c H1 H2 t u =
        ∑ k ∈ range (a + b + c), rc_T a b (α * w) k s *
          (u ^ (k - rc_off a b k) * rc_blk a b k (fun _ => (1 : ℝ)) H1 H2 u) := by
      simp only [T, Matrix.of_apply, rc_realSystem2_eq]
      exact Fin.sum_univ_eq_sum_range (fun k => rc_T a b (α * w) k s *
          (u ^ (k - rc_off a b k) * rc_blk a b k (fun _ => (1 : ℝ)) H1 H2 u)) (a + b + c)
    have hpow : α⁻¹ * u + w = α⁻¹ * (u + α * w) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    rw [hsum, ← rc_binom a b (a + b + c) H1 H2 (α * w) u s.isLt, rc_realSystem2_eq, hblk, hpow,
      mul_pow]
    simp only [cv]
    ring
  have key : α⁻¹ ^ ((a + b + c) * (a + b + c - 1) / 2) *
      realWronskian (a + b + c) (realSystem2 a b c G1 G2) w =
      (∏ s, cv s) * realWronskian (a + b + c) (realSystem2 a b c H1 H2) 0 := by
    have hcomp := realWronskian_comp_affine (a + b + c) (realSystem2 a b c G1 G2) α⁻¹ w 0
    rw [mul_zero, zero_add] at hcomp
    rw [← hcomp, hfun, realWronskian_smul_cols, realWronskian_mul_matrix _ T hχd, hT, one_mul]
  have hconst : α ^ ((a + b + c) * (a + b + c - 1) / 2) * ∏ s, cv s =
      α ^ (a * b + a * c + b * c) * β ^ (b + 2 * c) := by
    rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    have hpt : ∀ s : Fin (a + b + c),
        α ^ (s : ℕ) * cv s = α ^ rc_off a b s * rc_blk a b s 1 β (β ^ 2) := by
      intro s
      have hs := rc_off_le a b s
      have hsplit : α ^ (s : ℕ) = α ^ rc_off a b s * α ^ ((s : ℕ) - rc_off a b s) := by
        rw [← pow_add, Nat.add_sub_cancel' hs]
      simp only [cv]
      rw [hsplit, inv_pow, mul_assoc, ← mul_assoc (α ^ ((s : ℕ) - rc_off a b s)),
        mul_inv_cancel₀ (pow_ne_zero _ hα), one_mul]
    rw [Finset.prod_congr rfl fun s _ => hpt s,
      Fin.prod_univ_eq_prod_range (fun k => α ^ rc_off a b k * rc_blk a b k 1 β (β ^ 2)),
      rc_prod_blocks]
    have e0 : ∏ k ∈ range a, α ^ rc_off a b k * rc_blk a b k 1 β (β ^ 2) = 1 :=
      Finset.prod_eq_one fun k hk => by
        have hk' := Finset.mem_range.1 hk
        simp [rc_off, rc_blk, hk']
    have e1 : ∏ k ∈ range b, α ^ rc_off a b (a + k) * rc_blk a b (a + k) 1 β (β ^ 2) =
        (α ^ a * β) ^ b := by
      rw [← Finset.card_range b, ← Finset.prod_const, Finset.card_range]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      simp [rc_off, rc_blk, show ¬ a + k < a by omega, show a + k < a + b by omega]
    have e2 : ∏ k ∈ range c, α ^ rc_off a b (a + b + k) * rc_blk a b (a + b + k) 1 β (β ^ 2) =
        (α ^ (a + b) * β ^ 2) ^ c := by
      rw [← Finset.card_range c, ← Finset.prod_const, Finset.card_range]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [rc_off, rc_blk, show ¬ a + b + k < a by omega, show ¬ a + b + k < a + b by omega]
    rw [e0, e1, e2]
    ring
  rw [← hconst, mul_assoc, ← key, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]

/-! ### Recentering the Bernoulli curve -/

/-- `u · F0C(1/u) = exp (gReal L u)` at real `u > 0`. -/
private lemma rc_mul_F0C (L : ℝ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) * F0C L ((1 / u : ℝ) : ℂ) = ((Real.exp (gReal L u) : ℝ) : ℂ) := by
  have h := exp_gComplex_eq L (u := (u : ℂ)) (by simpa using hu)
  rw [gComplex_ofReal L hu, ← Complex.ofReal_exp] at h
  rw [h, Complex.ofReal_div, Complex.ofReal_one]

/-- The recentering identity `Ĝ_{u0}(w + ζ / α) = β Ĝ_{u_*}(ζ)` for the holomorphic curve. -/
private lemma rc_GhatC_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    GhatC L K u0 ((w + ζ / recenterAlpha L u0 w : ℝ) : ℂ) =
      (recenterBeta L u0 w : ℂ) * GhatC L K (recenterU L u0 w) (ζ : ℂ) := by
  have hr : u0 + (w + ζ / recenterAlpha L u0 w) / deriv (gReal L) u0 =
      recenterU L u0 w + ζ / deriv (gReal L) (recenterU L u0 w) := by
    have h0 := hlam0.ne'
    have hs := hlam.ne'
    unfold recenterAlpha
    generalize deriv (gReal L) (recenterU L u0 w) = ls at hs ⊢
    unfold recenterU
    field_simp
    ring
  have harg : (u0 : ℂ) + ((w + ζ / recenterAlpha L u0 w : ℝ) : ℂ) /
      ((deriv (gReal L) u0 : ℝ) : ℂ) =
      ((recenterU L u0 w : ℝ) : ℂ) + (ζ : ℂ) / ((deriv (gReal L) (recenterU L u0 w) : ℝ) : ℂ) := by
    exact_mod_cast hr
  have e0 : ((Real.exp (gReal L u0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e1 : ((Real.exp (gReal L (recenterU L u0 w)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  unfold GhatC
  rw [harg, rc_mul_F0C L hu0, rc_mul_F0C L hu, recenterBeta, Real.exp_sub, Complex.ofReal_div]
  field_simp

/-- Recentering the first curve: `G1_{u0}(w + ζ / α) = β · G1_{u_*}(ζ)`. -/
theorem curveG1_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    curveG1 L K u0 (w + ζ / recenterAlpha L u0 w) =
      recenterBeta L u0 w * curveG1 L K (recenterU L u0 w) ζ := by
  unfold curveG1
  rw [rc_GhatC_recenter L K hu0 hlam0 hu hlam ζ, Complex.re_ofReal_mul]

/-- Recentering the second curve: `G2_{u0}(w + ζ / α) = β ^ 2 · G2_{u_*}(ζ)`. -/
theorem curveG2_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    curveG2 L K u0 (w + ζ / recenterAlpha L u0 w) =
      recenterBeta L u0 w ^ 2 * curveG2 L K (recenterU L u0 w) ζ := by
  unfold curveG2
  rw [rc_GhatC_recenter L K hu0 hlam0 hu hlam ζ, mul_pow, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

/-- The complex half-plane of holomorphy of `GhatC L K u0` is open. -/
private lemma rc_isOpen_halfPlane (L u0 : ℝ) :
    IsOpen {ζ : ℂ | 0 < ((u0 : ℂ) + ζ / ((deriv (gReal L) u0 : ℝ) : ℂ)).re} :=
  isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_const.add (continuous_id.div_const _)))

/-- The real trace of the half-plane of holomorphy of `GhatC L K u0`. -/
private lemma rc_halfPlane_real (L u0 : ℝ) :
    {x : ℝ | (x : ℂ) ∈ {ζ : ℂ | 0 < ((u0 : ℂ) + ζ / ((deriv (gReal L) u0 : ℝ) : ℂ)).re}} =
      {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Smoothness of the first curve on the real trace of the half-plane. -/
theorem contDiffOn_curveG1 (L : ℝ) (K : ℕ) (u0 : ℝ) :
    ContDiffOn ℝ ∞ (curveG1 L K u0) {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} := by
  rw [← rc_halfPlane_real]
  exact contDiffOn_re_comp_ofReal (rc_isOpen_halfPlane L u0) (differentiableOn_GhatC L K u0)

/-- Smoothness of the second curve on the real trace of the half-plane. -/
theorem contDiffOn_curveG2 (L : ℝ) (K : ℕ) (u0 : ℝ) :
    ContDiffOn ℝ ∞ (curveG2 L K u0) {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} := by
  rw [← rc_halfPlane_real]
  exact contDiffOn_re_comp_ofReal (f := fun ζ => (GhatC L K u0 ζ) ^ 2)
    (rc_isOpen_halfPlane L u0) ((differentiableOn_GhatC L K u0).pow 2)

/-- The local Wronskian of the recentered curve system at `w` equals
`α ^ (ab + ac + bc) β ^ (b + 2c)` times the local Wronskian at `0` recentered at `u_*(w)`. -/
theorem realWronskian_realSystem2_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (a b c : ℕ) :
    realWronskian (a + b + c) (realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0)) w =
      recenterAlpha L u0 w ^ (a * b + a * c + b * c) * recenterBeta L u0 w ^ (b + 2 * c) *
        realWronskian (a + b + c)
          (realSystem2 a b c (curveG1 L K (recenterU L u0 w))
            (curveG2 L K (recenterU L u0 w))) 0 := by
  have hα : recenterAlpha L u0 w ≠ 0 := (div_pos hlam hlam0).ne'
  have hmem : {x : ℝ | 0 < recenterU L u0 w + x / deriv (gReal L) (recenterU L u0 w)} ∈
      nhds (0 : ℝ) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_lt continuous_const (continuous_const.add (continuous_id.div_const _))
    · simpa using hu
  have hk : ((a + b + c : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine realWronskian_realSystem2_affine_rescale a b c _ _ _ _ hα
    (curveG1_recenter L K hu0 hlam0 hu hlam) (curveG2_recenter L K hu0 hlam0 hu hlam) ?_ ?_
  · have h := ((contDiffOn_curveG1 L K (recenterU L u0 w)).contDiffAt hmem).of_le hk
    exact_mod_cast h
  · have h := ((contDiffOn_curveG2 L K (recenterU L u0 w)).contDiffAt hmem).of_le hk
    exact_mod_cast h

/-! ### Bridge: complex Hermite–Padé Wronskians at `0` as real Wronskians -/

/-- `GhatC = exp ζ · (1 + Φ1 ζ)` for every `ζ` (pure algebra from `localPerturb1`). -/
theorem GhatC_eq_exp_mul (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) :
    GhatC L K u_star ζ = Complex.exp ζ * (1 + localPerturb1 L K u_star ζ) := by
  have h : Complex.exp ζ * Complex.exp (-ζ) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold localPerturb1
  linear_combination (-GhatC L K u_star ζ) * h

/-- `GhatC ^ 2 = exp (2 ζ) · (1 + Φ2 ζ)` for every `ζ` (pure algebra from `localPerturb2`). -/
theorem GhatC_sq_eq_exp_mul (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) :
    GhatC L K u_star ζ ^ 2 = Complex.exp (2 * ζ) * (1 + localPerturb2 L K u_star ζ) := by
  have h : Complex.exp (2 * ζ) * Complex.exp (-2 * ζ) = 1 := by
    rw [← Complex.exp_add, show 2 * ζ + -2 * ζ = 0 by ring, Complex.exp_zero]
  unfold localPerturb2
  linear_combination (-(GhatC L K u_star ζ ^ 2)) * h

/-- Generic `d_n = 2` bridge: for `G1`, `G2` holomorphic on an open `U ∋ 0`, real at the real
points of `U`, with real parts `g1`, `g2` on `ℝ`, the complex Wronskian matrix of the
Hermite–Padé system at `0` has determinant `W(realSystem2 a b c g1 g2)(0)`. -/
private theorem lb_det_eq_realWronskian2 (a b c : ℕ) (G1 G2 : ℂ → ℂ) (g1 g2 : ℝ → ℝ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hG1 : DifferentiableOn ℂ G1 U)
    (hG2 : DifferentiableOn ℂ G2 U) (hr1 : ∀ x : ℝ, (x : ℂ) ∈ U → (G1 x).im = 0)
    (hr2 : ∀ x : ℝ, (x : ℂ) ∈ U → (G2 x).im = 0) (he1 : ∀ x : ℝ, (G1 x).re = g1 x)
    (he2 : ∀ x : ℝ, (G2 x).re = g2 x) :
    Matrix.det (Matrix.of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w))
        (fun k w => w ^ (k : ℕ) * G2 w) s) 0) =
      ((realWronskian (a + b + c) (realSystem2 a b c g1 g2) 0 : ℝ) : ℂ) := by
  set F : Fin (a + b + c) → ℂ → ℂ :=
    Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w))
      (fun k w => w ^ (k : ℕ) * G2 w) with hF_def
  have hF : ∀ s, DifferentiableOn ℂ (F s) U := by
    intro s
    induction s using Fin.addCases with
    | left st =>
      induction st using Fin.addCases with
      | left i =>
        simp only [hF_def, Fin.addCases_left]
        exact (differentiable_pow _).differentiableOn
      | right j =>
        simp only [hF_def, Fin.addCases_left, Fin.addCases_right]
        exact (differentiable_pow _).differentiableOn.mul hG1
    | right k =>
      simp only [hF_def, Fin.addCases_right]
      exact (differentiable_pow _).differentiableOn.mul hG2
  have hreal : ∀ s (x : ℝ), (x : ℂ) ∈ U → (F s x).im = 0 := by
    intro s x hx
    induction s using Fin.addCases with
    | left st =>
      induction st using Fin.addCases with
      | left i =>
        simp only [hF_def, Fin.addCases_left]
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      | right j =>
        simp only [hF_def, Fin.addCases_left, Fin.addCases_right]
        rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, hr1 x hx, mul_zero]
    | right k =>
      simp only [hF_def, Fin.addCases_right]
      rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, hr2 x hx, mul_zero]
  have hsys : realSystem2 a b c g1 g2 = fun s (x : ℝ) => (F s x).re := by
    rw [realSystem2_eq_addCases]
    funext s x
    induction s using Fin.addCases with
    | left st =>
      induction st using Fin.addCases with
      | left i =>
        simp only [hF_def, Fin.addCases_left]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      | right j =>
        simp only [hF_def, Fin.addCases_left, Fin.addCases_right]
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, he1]
    | right k =>
      simp only [hF_def, Fin.addCases_right]
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, he2]
  rw [hsys]
  exact det_iteratedDeriv_zero_eq_realWronskian F hU hF hreal h0

/-- Generic `d_n = 1` bridge (the `hpSystem1` shape and `realSystem1`). -/
private theorem lb_det_eq_realWronskian1 (a b : ℕ) (G1 : ℂ → ℂ) (g1 : ℝ → ℝ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hG1 : DifferentiableOn ℂ G1 U)
    (hr1 : ∀ x : ℝ, (x : ℂ) ∈ U → (G1 x).im = 0) (he1 : ∀ x : ℝ, (G1 x).re = g1 x) :
    Matrix.det (Matrix.of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b g1) 0 : ℝ) : ℂ) := by
  set F : Fin (a + b) → ℂ → ℂ :=
    Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w) with hF_def
  have hF : ∀ s, DifferentiableOn ℂ (F s) U := by
    intro s
    induction s using Fin.addCases with
    | left i =>
      simp only [hF_def, Fin.addCases_left]
      exact (differentiable_pow _).differentiableOn
    | right j =>
      simp only [hF_def, Fin.addCases_right]
      exact (differentiable_pow _).differentiableOn.mul hG1
  have hreal : ∀ s (x : ℝ), (x : ℂ) ∈ U → (F s x).im = 0 := by
    intro s x hx
    induction s using Fin.addCases with
    | left i =>
      simp only [hF_def, Fin.addCases_left]
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    | right j =>
      simp only [hF_def, Fin.addCases_right]
      rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, hr1 x hx, mul_zero]
  have hsys : realSystem1 a b g1 = fun s (x : ℝ) => (F s x).re := by
    rw [realSystem1_eq_addCases]
    funext s x
    induction s using Fin.addCases with
    | left i =>
      simp only [hF_def, Fin.addCases_left]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    | right j =>
      simp only [hF_def, Fin.addCases_right]
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, he1]
  rw [hsys]
  exact det_iteratedDeriv_zero_eq_realWronskian F hU hF hreal h0

/-- The half-plane `{ζ | 0 < Re (u_* + ζ / λ(u_*))}` on which `GhatC L K u_*` is holomorphic. -/
private theorem lb_isOpen_halfPlane (L u_star : ℝ) :
    IsOpen {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} :=
  isOpen_lt continuous_const (by fun_prop)

/-- The real points of the half-plane are the real `x` with `0 < u_* + x / λ(u_*)`. -/
private theorem lb_mem_halfPlane_iff (L u_star x : ℝ) :
    (x : ℂ) ∈ {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} ↔
      0 < u_star + x / deriv (gReal L) u_star := by
  have h : (u_star : ℂ) + (x : ℂ) / ((deriv (gReal L) u_star : ℝ) : ℂ) =
      ((u_star + x / deriv (gReal L) u_star : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_div]
  change 0 < ((u_star : ℂ) + (x : ℂ) / ((deriv (gReal L) u_star : ℝ) : ℂ)).re ↔ _
  rw [h, Complex.ofReal_re]

/-- Reality of `exp ζ · (1 + Φ1 ζ)` at the real points of the half-plane. -/
private theorem lb_im_G1 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star) (x : ℝ)
    (hx : (x : ℂ) ∈ {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re}) :
    (Complex.exp (x : ℂ) * (1 + localPerturb1 L K u_star x)).im = 0 := by
  rw [← GhatC_eq_exp_mul]
  exact im_GhatC_ofReal L K hu ((lb_mem_halfPlane_iff L u_star x).1 hx)

/-- Reality of `exp (2 ζ) · (1 + Φ2 ζ)` at the real points of the half-plane. -/
private theorem lb_im_G2 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star) (x : ℝ)
    (hx : (x : ℂ) ∈ {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re}) :
    (Complex.exp (2 * (x : ℂ)) * (1 + localPerturb2 L K u_star x)).im = 0 := by
  rw [← GhatC_sq_eq_exp_mul, pow_two, Complex.mul_im,
    im_GhatC_ofReal L K hu ((lb_mem_halfPlane_iff L u_star x).1 hx)]
  ring

/-- Holomorphy of `exp ζ · (1 + Φ1 ζ)` on the half-plane. -/
private theorem lb_differentiableOn_G1 (L : ℝ) (K : ℕ) (u_star : ℝ) :
    DifferentiableOn ℂ (fun w => Complex.exp w * (1 + localPerturb1 L K u_star w))
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} :=
  Complex.differentiable_exp.differentiableOn.mul
    ((differentiableOn_const 1).add (differentiableOn_localPerturb1 L K u_star))

/-- Holomorphy of `exp (2 ζ) · (1 + Φ2 ζ)` on the half-plane. -/
private theorem lb_differentiableOn_G2 (L : ℝ) (K : ℕ) (u_star : ℝ) :
    DifferentiableOn ℂ (fun w => Complex.exp (2 * w) * (1 + localPerturb2 L K u_star w))
      {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} := by
  have h := differentiableOn_localPerturb2 L K u_star
  fun_prop

/-- `0` lies in the half-plane when `u_* > 0`. -/
private theorem lb_zero_mem_halfPlane (L : ℝ) {u_star : ℝ} (hu : 0 < u_star) :
    (0 : ℂ) ∈ {ζ : ℂ | 0 < ((u_star : ℂ) + ζ / ((deriv (gReal L) u_star : ℝ) : ℂ)).re} := by
  simpa using hu

/-- `Re (exp ζ · (1 + Φ1 ζ)) = curveG1` on `ℝ`. -/
private theorem lb_re_G1 (L : ℝ) (K : ℕ) (u_star x : ℝ) :
    (Complex.exp (x : ℂ) * (1 + localPerturb1 L K u_star x)).re = curveG1 L K u_star x := by
  rw [← GhatC_eq_exp_mul]
  rfl

/-- `Re (exp (2 ζ) · (1 + Φ2 ζ)) = curveG2` on `ℝ`. -/
private theorem lb_re_G2 (L : ℝ) (K : ℕ) (u_star x : ℝ) :
    (Complex.exp (2 * (x : ℂ)) * (1 + localPerturb2 L K u_star x)).re = curveG2 L K u_star x := by
  rw [← GhatC_sq_eq_exp_mul]
  rfl

/-- `2 ↑x = ↑(2 x)`. -/
private theorem lb_two_mul_ofReal (x : ℝ) : (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) := by
  push_cast
  ring

/-- The `d_n = 2` bridge for the recentered Bernoulli curve: the complex Wronskian of
`hpSystem2 a b c (exp · (1 + Φ1)) (exp (2 ·) · (1 + Φ2))` at `0` equals the real Wronskian of
`realSystem2 a b c (curveG1 L K u_*) (curveG2 L K u_*)` at `0`. -/
theorem realWronskian_GhatC_eq_complex_det_dn2 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star)
    (a b c : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * (Complex.exp w * (1 + localPerturb1 L K u_star w))))
        (fun k w => w ^ (k : ℕ) * (Complex.exp (2 * w) * (1 + localPerturb2 L K u_star w))) s)
        0) =
      ((realWronskian (a + b + c)
        (realSystem2 a b c (curveG1 L K u_star) (curveG2 L K u_star)) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian2 a b c (fun w => Complex.exp w * (1 + localPerturb1 L K u_star w))
    (fun w => Complex.exp (2 * w) * (1 + localPerturb2 L K u_star w)) (curveG1 L K u_star)
    (curveG2 L K u_star) (lb_isOpen_halfPlane L u_star) (lb_zero_mem_halfPlane L hu)
    (lb_differentiableOn_G1 L K u_star) (lb_differentiableOn_G2 L K u_star)
    (lb_im_G1 L K hu) (lb_im_G2 L K hu) (lb_re_G1 L K u_star) (lb_re_G2 L K u_star)

/-- The `d_n = 2` bridge for the exact exponential model: the complex Wronskian of
`hpSystem2 a b c exp (exp (2 ·))` at `0` equals `W(realExpSystem2 a b c)(0)`. -/
theorem realWronskian_realExpSystem2_eq_complex_det (a b c : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * Complex.exp w))
        (fun k w => w ^ (k : ℕ) * Complex.exp (2 * w)) s) 0) =
      ((realWronskian (a + b + c) (realExpSystem2 a b c) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian2 a b c Complex.exp (fun w => Complex.exp (2 * w)) Real.exp
    (fun w => Real.exp (2 * w)) isOpen_univ (Set.mem_univ 0)
    Complex.differentiable_exp.differentiableOn (by fun_prop)
    (fun x _ => Complex.exp_ofReal_im x)
    (fun x _ => by rw [lb_two_mul_ofReal, Complex.exp_ofReal_im])
    Complex.exp_ofReal_re (fun x => by rw [lb_two_mul_ofReal, Complex.exp_ofReal_re])

/-- The `d_n = 1` bridge for the recentered Bernoulli curve: the complex Wronskian of
`hpSystem1 a b (exp · (1 + Φ1))` at `0` equals `W(realSystem1 a b (curveG1 L K u_*))(0)`. -/
theorem realWronskian_GhatC_eq_complex_det_dn1 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star)
    (a b : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * (Complex.exp w * (1 + localPerturb1 L K u_star w))) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b (curveG1 L K u_star)) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian1 a b (fun w => Complex.exp w * (1 + localPerturb1 L K u_star w))
    (curveG1 L K u_star) (lb_isOpen_halfPlane L u_star) (lb_zero_mem_halfPlane L hu)
    (lb_differentiableOn_G1 L K u_star) (lb_im_G1 L K hu) (lb_re_G1 L K u_star)

/-- The `d_n = 1` bridge for the exact exponential model: the complex Wronskian of
`hpSystem1 a b exp` at `0` equals `W(realSystem1 a b Real.exp)(0)`. -/
theorem realWronskian_realExpSystem1_eq_complex_det (a b : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * Complex.exp w) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b Real.exp) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian1 a b Complex.exp Real.exp isOpen_univ (Set.mem_univ 0)
    Complex.differentiable_exp.differentiableOn (fun x _ => Complex.exp_ofReal_im x)
    Complex.exp_ofReal_re

/-! ### Exponents of the prefix recentering factors -/

/-- `α`-exponent `a_k b_k + a_k c_k + b_k c_k` of the prefix-`k` shape
`(a_k, b_k, c_k) = (min k a, min (k - a) b, k - a - b)`. -/
def shapeF (a b k : ℕ) : ℕ :=
  min k a * min (k - a) b + min k a * (k - a - b) + min (k - a) b * (k - a - b)

/-- `β`-exponent `b_k + 2 c_k` of the prefix-`k` shape. -/
def shapeG (a b k : ℕ) : ℕ := min (k - a) b + 2 * (k - a - b)

theorem shapeF_eq (a b k : ℕ) : shapeF a b k = a * (k - a) + b * (k - a - b) := by
  unfold shapeF
  rcases le_or_gt k a with h | h
  · have h1 : k - a = 0 := by omega
    simp [h1]
  · rw [show min k a = a by omega]
    rcases le_or_gt (k - a) b with h' | h'
    · rw [min_eq_left h', show k - a - b = 0 by omega]
      ring
    · rw [min_eq_right h'.le]
      obtain ⟨e, he⟩ : ∃ e, k - a = b + e := ⟨k - a - b, by omega⟩
      rw [he, Nat.add_sub_cancel_left]
      ring

@[simp] theorem shapeF_zero (a b : ℕ) : shapeF a b 0 = 0 := by simp [shapeF]

@[simp] theorem shapeG_zero (a b : ℕ) : shapeG a b 0 = 0 := by simp [shapeG]

private lemma shapeF_convex (a b k : ℕ) :
    2 * shapeF a b k ≤ shapeF a b (k + 1) + shapeF a b (k - 1) := by
  rw [shapeF_eq, shapeF_eq, shapeF_eq]
  have h1 : 2 * (k - a) ≤ (k + 1 - a) + (k - 1 - a) := by omega
  have h2 : 2 * (k - a - b) ≤ (k + 1 - a - b) + (k - 1 - a - b) := by omega
  calc 2 * (a * (k - a) + b * (k - a - b)) = a * (2 * (k - a)) + b * (2 * (k - a - b)) := by
        ring
    _ ≤ a * ((k + 1 - a) + (k - 1 - a)) + b * ((k + 1 - a - b) + (k - 1 - a - b)) :=
        Nat.add_le_add (Nat.mul_le_mul_left a h1) (Nat.mul_le_mul_left b h2)
    _ = _ := by ring

private lemma shapeG_convex (a b k : ℕ) :
    2 * shapeG a b k ≤ shapeG a b (k + 1) + shapeG a b (k - 1) := by
  unfold shapeG
  omega

/-! ### Telescoping products of Pólya-type ratios -/

private lemma prod_polya_ratio (A : ℕ → ℝ) (N : ℕ) (hA : ∀ j ≤ N + 1, A j ≠ 0) :
    ∏ k : Fin (N + 1), A ((k : ℕ) + 1) * A ((k : ℕ) - 1) / A k ^ 2 = A (N + 1) / A N := by
  induction N with
  | zero =>
    have h0 := hA 0 (by omega)
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add, Nat.zero_sub]
    field_simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih (fun j hj => hA j (by omega))]
    have h1 := hA N (by omega)
    have h2 := hA (N + 1) (by omega)
    field_simp

private lemma prod_polya_ratio_pow (A : ℕ → ℝ) (N : ℕ) (hA : ∀ j ≤ N, A j ≠ 0) :
    ∏ k : Fin N, (A ((k : ℕ) + 1) * A ((k : ℕ) - 1) / A k ^ 2) ^ (N - (k : ℕ)) = A N / A 0 := by
  induction N with
  | zero => simp [div_self (hA 0 le_rfl)]
  | succ N ih =>
    have hsplit : ∀ k : Fin (N + 1),
        (A ((k : ℕ) + 1) * A ((k : ℕ) - 1) / A k ^ 2) ^ (N + 1 - (k : ℕ)) =
          (A ((k : ℕ) + 1) * A ((k : ℕ) - 1) / A k ^ 2) ^ (N - (k : ℕ)) *
            (A ((k : ℕ) + 1) * A ((k : ℕ) - 1) / A k ^ 2) := by
      intro k
      rw [← pow_succ]
      congr 1
      have := k.isLt
      omega
    rw [Finset.prod_congr rfl (fun k _ => hsplit k), Finset.prod_mul_distrib,
      prod_polya_ratio A N hA, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    rw [ih (fun j hj => hA j (by omega))]
    have h1 := hA N (by omega)
    have h0 := hA 0 (by omega)
    field_simp

private lemma ratio_pow_mono {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) {p q r : ℕ}
    (h : 2 * r ≤ p + q) : y ^ p * y ^ q / (y ^ r) ^ 2 ≤ x ^ p * x ^ q / (x ^ r) ^ 2 := by
  have hx : 0 < x := hy.trans_le hxy
  obtain ⟨e, he⟩ : ∃ e, p + q = 2 * r + e := ⟨p + q - 2 * r, by omega⟩
  have key : ∀ z : ℝ, 0 < z → z ^ p * z ^ q / (z ^ r) ^ 2 = z ^ e := by
    intro z hz
    rw [← pow_add, he, pow_add, ← pow_mul, mul_comm r 2]
    field_simp
  rw [key y hy, key x hx]
  exact pow_le_pow_left₀ hy.le hxy e

/-! ### Auxiliary facts on the model systems -/

theorem prefixWronskian_self (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    prefixWronskian n φ n x = realWronskian n φ x := by
  simp only [prefixWronskian, dif_pos le_rfl]
  rfl

/-- Every leading principal Wronskian of the exact exponential system is positive at `0`. -/
theorem prefixWronskian_realExpSystem2_pos (a b c : ℕ) {k : ℕ} (hk : k ≤ a + b + c) :
    0 < prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0 := by
  rw [prefixWronskian_realExpSystem2 a b c hk, realWronskian_realExpSystem2]
  positivity

/-- The full exact exponential Wronskian at `0` is at least `1`. -/
theorem one_le_realWronskian_realExpSystem2_zero (a b c : ℕ) :
    1 ≤ realWronskian (a + b + c) (realExpSystem2 a b c) 0 := by
  rw [realWronskian_realExpSystem2, mul_zero, Real.exp_zero, mul_one]
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ ((∏ i ∈ Finset.range n, i.factorial : ℕ) : ℝ) := fun n => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero i)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h1 a) (h1 b)) (h1 c))
    (one_le_pow₀ (by norm_num))

/-- Smoothness of the columns of `realSystem2`. -/
theorem contDiffOn_realSystem2 (a b c : ℕ) {G1 G2 : ℝ → ℝ} {U : Set ℝ}
    (hG1 : ContDiffOn ℝ ∞ G1 U) (hG2 : ContDiffOn ℝ ∞ G2 U) (s : Fin (a + b + c)) :
    ContDiffOn ℝ ∞ (realSystem2 a b c G1 G2 s) U := by
  change ContDiffOn ℝ ∞ (fun x => realSystem2 a b c G1 G2 s x) U
  by_cases h1 : (s : ℕ) < a
  · simp only [realSystem2, h1, if_true]
    exact (contDiff_id.pow _).contDiffOn
  · by_cases h2 : (s : ℕ) < a + b
    · simp only [realSystem2, h1, h2, if_true, if_false]
      exact (contDiff_id.pow _).contDiffOn.mul hG1
    · simp only [realSystem2, h1, h2, if_false]
      exact (contDiff_id.pow _).contDiffOn.mul hG2

private lemma lw_prod_sub_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) :
    0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ hj =>
    sub_nonneg.mpr (ht (Finset.mem_filter.mp hj).2.le)

/-! ### Pólya ECT bound from factored prefix Wronskians -/

/-- **Determinant lower bound from factored Wronskians.** If every prefix Wronskian of
`φ = realSystem2 a b c G1 G2` factors on `[ua, ub]` as `α^{F_k} β^{G_k} W*_k` with
`α ≥ αlo > 0`, `β ≥ βlo > 0` and `W*_k` within a factor `[1/2, 3/2]` of the exact exponential
prefix Wronskians at `0`, then (Pólya weights telescope)
`det (φ_s (t_r)) ≥ 9^{-N²} αlo^{F_N} βlo^{G_N} V(t) / ∏ k!`. -/
theorem det_ge_of_wronskian_factor {a b c : ℕ} (G1 G2 : ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hG1 : ContDiffOn ℝ ∞ G1 U) (hG2 : ContDiffOn ℝ ∞ G2 U) {ua ub : ℝ}
    (hIcc : Set.Icc ua ub ⊆ U) (α β : ℝ → ℝ) (Wst : ℝ → ℕ → ℝ) {αlo βlo : ℝ}
    (hαlo : 0 < αlo) (hβlo : 0 < βlo) (hα : ∀ w ∈ Set.Icc ua ub, αlo ≤ α w)
    (hβ : ∀ w ∈ Set.Icc ua ub, βlo ≤ β w)
    (hfac : ∀ w ∈ Set.Icc ua ub, ∀ k ≤ a + b + c,
      prefixWronskian (a + b + c) (realSystem2 a b c G1 G2) k w =
        α w ^ shapeF a b k * β w ^ shapeG a b k * Wst w k)
    (hratio : ∀ w ∈ Set.Icc ua ub, ∀ k ≤ a + b + c,
      1 / 2 * prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0 ≤ Wst w k ∧
        Wst w k ≤ 3 / 2 * prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0)
    (ts : Fin (a + b + c) → ℝ) (hts : Monotone ts) (htsI : ∀ r, ts r ∈ Set.Icc ua ub) :
    (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * αlo ^ shapeF a b (a + b + c) *
        βlo ^ shapeG a b (a + b + c) *
        (∏ i : Fin (a + b + c), ∏ j ∈ Finset.univ.filter (i < ·), (ts j - ts i)) /
          (∏ k : Fin (a + b + c), ((k : ℕ).factorial : ℝ)) ≤
      Matrix.det (Matrix.of fun r s : Fin (a + b + c) => realSystem2 a b c G1 G2 s (ts r)) := by
  set E : ℕ → ℝ := fun k => prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0 with hE
  have hEpos : ∀ k ≤ (a + b + c), 0 < E k := fun k hk => prefixWronskian_realExpSystem2_pos a b c hk
  have hWstpos : ∀ w ∈ Set.Icc ua ub, ∀ k ≤ (a + b + c), 0 < Wst w k := fun w hw k hk =>
    lt_of_lt_of_le (by have := hEpos k hk; positivity) (hratio w hw k hk).1
  have hαpos : ∀ w ∈ Set.Icc ua ub, 0 < α w := fun w hw => hαlo.trans_le (hα w hw)
  have hβpos : ∀ w ∈ Set.Icc ua ub, 0 < β w := fun w hw => hβlo.trans_le (hβ w hw)
  set φ := realSystem2 a b c G1 G2 with hφ
  have hφU : ∀ s, ContDiffOn ℝ ∞ (φ s) U := contDiffOn_realSystem2 a b c hG1 hG2
  have hPpos : ∀ w ∈ Set.Icc ua ub, ∀ k ≤ (a + b + c), 0 < prefixWronskian (a + b + c) φ k w := by
    intro w hw k hk
    rw [hfac w hw k hk]
    have := hαpos w hw
    have := hβpos w hw
    have := hWstpos w hw k hk
    positivity
  set wmin : Fin (a + b + c) → ℝ := fun k =>
    (αlo ^ shapeF a b ((k : ℕ) + 1) * αlo ^ shapeF a b ((k : ℕ) - 1) /
        (αlo ^ shapeF a b k) ^ 2) *
      (βlo ^ shapeG a b ((k : ℕ) + 1) * βlo ^ shapeG a b ((k : ℕ) - 1) /
        (βlo ^ shapeG a b k) ^ 2) *
      (1 / 9 * (E ((k : ℕ) + 1) * E ((k : ℕ) - 1) / E k ^ 2)) with hwmin
  have hwmin0 : ∀ k, 0 ≤ wmin k := by
    intro k
    have hk := k.isLt
    have h1 := hEpos ((k : ℕ) + 1) (by omega)
    have h2 := hEpos ((k : ℕ) - 1) (by omega)
    have h3 := hEpos k (by omega)
    positivity
  have hwle : ∀ k : Fin (a + b + c), ∀ x ∈ Set.Icc ua ub,
      wmin k ≤ polyaWeight (a + b + c) φ k x := by
    intro k x hx
    have hk := k.isLt
    unfold polyaWeight
    rw [hfac x hx ((k : ℕ) + 1) (by omega), hfac x hx ((k : ℕ) - 1) (by omega),
      hfac x hx k (by omega)]
    have hαx := hαpos x hx
    have hβx := hβpos x hx
    have hW1 := hWstpos x hx ((k : ℕ) + 1) (by omega)
    have hW0 := hWstpos x hx ((k : ℕ) - 1) (by omega)
    have hWk := hWstpos x hx k (by omega)
    have hE1 := hEpos ((k : ℕ) + 1) (by omega)
    have hE0 := hEpos ((k : ℕ) - 1) (by omega)
    have hEk := hEpos k (by omega)
    have hsplit : α x ^ shapeF a b ((k : ℕ) + 1) * β x ^ shapeG a b ((k : ℕ) + 1) *
          Wst x ((k : ℕ) + 1) *
          (α x ^ shapeF a b ((k : ℕ) - 1) * β x ^ shapeG a b ((k : ℕ) - 1) *
            Wst x ((k : ℕ) - 1)) /
          (α x ^ shapeF a b k * β x ^ shapeG a b k * Wst x k) ^ 2 =
        (α x ^ shapeF a b ((k : ℕ) + 1) * α x ^ shapeF a b ((k : ℕ) - 1) /
            (α x ^ shapeF a b k) ^ 2) *
          (β x ^ shapeG a b ((k : ℕ) + 1) * β x ^ shapeG a b ((k : ℕ) - 1) /
            (β x ^ shapeG a b k) ^ 2) *
          (Wst x ((k : ℕ) + 1) * Wst x ((k : ℕ) - 1) / Wst x k ^ 2) := by
      field_simp
    rw [hsplit]
    refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
      (by positivity) (by positivity)
    · exact ratio_pow_mono hαlo (hα x hx) (shapeF_convex a b k)
    · exact ratio_pow_mono hβlo (hβ x hx) (shapeG_convex a b k)
    · obtain ⟨l1, -⟩ := hratio x hx ((k : ℕ) + 1) (by omega)
      obtain ⟨l0, -⟩ := hratio x hx ((k : ℕ) - 1) (by omega)
      obtain ⟨-, uk⟩ := hratio x hx k (by omega)
      have e : 1 / 9 * (E ((k : ℕ) + 1) * E ((k : ℕ) - 1) / E k ^ 2) =
          (1 / 2 * E ((k : ℕ) + 1)) * (1 / 2 * E ((k : ℕ) - 1)) / (3 / 2 * E k) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div₀ (by positivity) (mul_le_mul l1 l0 (by positivity) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) uk 2)
  have hP := det_eval_ge_of_polya_ect φ hU hIcc hφU (fun k hk _ x hx => by
      have := hPpos x hx k hk
      rwa [prefixWronskian, dif_pos hk] at this) wmin hwmin0 hwle ts hts htsI
  have hA1 := prod_polya_ratio_pow (fun j => αlo ^ shapeF a b j) (a + b + c)
    (fun j _ => by positivity)
  have hA2 := prod_polya_ratio_pow (fun j => βlo ^ shapeG a b j) (a + b + c)
    (fun j _ => by positivity)
  have hA3 := prod_polya_ratio_pow E (a + b + c) (fun j hj => (hEpos j hj).ne')
  have hsum : ∑ k : Fin (a + b + c), ((a + b + c) - (k : ℕ)) ≤ (a + b + c) ^ 2 := by
    calc ∑ k : Fin (a + b + c), ((a + b + c) - (k : ℕ)) ≤ ∑ _k : Fin (a + b + c), (a + b + c) :=
          Finset.sum_le_sum fun k _ => Nat.sub_le (a + b + c) k
      _ = (a + b + c) ^ 2 := by simp [sq]
  have hEN : 1 ≤ E (a + b + c) := by
    simp only [hE]
    rw [prefixWronskian_self]
    exact one_le_realWronskian_realExpSystem2_zero a b c
  have hE0 : E 0 = 1 := by simp [hE]
  have hclosed : ∏ k : Fin (a + b + c), wmin k ^ ((a + b + c) - (k : ℕ)) =
      αlo ^ shapeF a b (a + b + c) * βlo ^ shapeG a b (a + b + c) *
        ((1 / 9 : ℝ) ^ (∑ k : Fin (a + b + c), ((a + b + c) - (k : ℕ)) : ℕ) *
          E (a + b + c)) := by
    simp only [hwmin, mul_pow, Finset.prod_mul_distrib, hA1, hA2, hA3, hE0, shapeF_zero,
      shapeG_zero, pow_zero, div_one, Finset.prod_pow_eq_pow_sum]
  have hprod : (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * αlo ^ shapeF a b (a + b + c) *
      βlo ^ shapeG a b (a + b + c) ≤
      ∏ k : Fin (a + b + c), wmin k ^ ((a + b + c) - (k : ℕ)) := by
    rw [hclosed]
    have h9 : (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) ≤
        (1 / 9 : ℝ) ^ (∑ k : Fin (a + b + c), ((a + b + c) - (k : ℕ)) : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum
    have hX : 0 < αlo ^ shapeF a b (a + b + c) * βlo ^ shapeG a b (a + b + c) := by positivity
    calc (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * αlo ^ shapeF a b (a + b + c) *
          βlo ^ shapeG a b (a + b + c)
        = αlo ^ shapeF a b (a + b + c) * βlo ^ shapeG a b (a + b + c) *
          ((1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * 1) := by ring
      _ ≤ αlo ^ shapeF a b (a + b + c) * βlo ^ shapeG a b (a + b + c) *
          ((1 / 9 : ℝ) ^ (∑ k : Fin (a + b + c), ((a + b + c) - (k : ℕ)) : ℕ) *
            E (a + b + c)) := by
        gcongr
  have hV := lw_prod_sub_nonneg hts
  have hfact : 0 < ∏ k : Fin (a + b + c), ((k : ℕ).factorial : ℝ) := by positivity
  calc (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * αlo ^ shapeF a b (a + b + c) *
        βlo ^ shapeG a b (a + b + c) *
        (∏ i : Fin (a + b + c), ∏ j ∈ Finset.univ.filter (i < ·), (ts j - ts i)) /
          (∏ k : Fin (a + b + c), ((k : ℕ).factorial : ℝ))
      ≤ (∏ k : Fin (a + b + c), wmin k ^ ((a + b + c) - (k : ℕ))) *
        (∏ i : Fin (a + b + c), ∏ j ∈ Finset.univ.filter (i < ·), (ts j - ts i)) /
          (∏ k : Fin (a + b + c), ((k : ℕ).factorial : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hV) hfact.le
    _ ≤ _ := hP

/-! ### Numerical lemmas for the Step D contradiction -/

private lemma lw_vandermonde_ge {n : ℕ} (t : Fin n → ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hgap : ∀ i j, i < j → γ ≤ t j - t i) :
    γ ^ (n ^ 2) ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) := by
  calc γ ^ (n ^ 2) = ∏ _i : Fin n, γ ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
    _ ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
        calc γ ^ n ≤ γ ^ (Finset.univ.filter (i < ·)).card :=
              pow_le_pow_of_le_one hγ0.le hγ1 ((Finset.card_filter_le _ _).trans (by simp))
          _ = ∏ _j ∈ Finset.univ.filter (i < ·), γ := (Finset.prod_const γ).symm
          _ ≤ ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) :=
              Finset.prod_le_prod (fun _ _ => hγ0.le)
                fun j hj => hgap i j (Finset.mem_filter.mp hj).2

private lemma lw_prod_factorial_le (n : ℕ) :
    ∏ k : Fin n, ((k : ℕ).factorial : ℝ) ≤ (n : ℝ) ^ (n ^ 2) := by
  calc ∏ k : Fin n, ((k : ℕ).factorial : ℝ) ≤ ∏ _k : Fin n, (n : ℝ) ^ n := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun k _ => ?_
        have hk := k.isLt
        have h1 : (k : ℕ).factorial ≤ n ^ n :=
          (Nat.factorial_le_pow k).trans
            ((Nat.pow_le_pow_left hk.le k).trans (Nat.pow_le_pow_right (by omega) hk.le))
        exact_mod_cast h1
    _ = (n : ℝ) ^ (n ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]

private lemma lw_entry_le (a b c : ℕ) (G1 G2 : ℝ → ℝ) {x Λ B : ℝ} (hΛ : 1 ≤ Λ) (hx : |x| ≤ Λ)
    (hB : 1 ≤ B) (hG1 : 0 < b → |G1 x| ≤ B) (hG2 : 0 < c → |G2 x| ≤ B)
    (s : Fin (a + b + c)) : |realSystem2 a b c G1 G2 s x| ≤ Λ ^ (a + b + c) * B := by
  have hs := s.isLt
  have hpow : ∀ e ≤ a + b + c, |x| ^ e ≤ Λ ^ (a + b + c) := fun e he =>
    (pow_le_pow_left₀ (abs_nonneg x) hx e).trans (pow_le_pow_right₀ hΛ he)
  have hΛN : 0 ≤ Λ ^ (a + b + c) := by positivity
  unfold realSystem2
  split_ifs with h1 h2
  · rw [abs_pow]
    exact (hpow _ hs.le).trans (le_mul_of_one_le_right hΛN hB)
  · rw [abs_mul, abs_pow]
    exact mul_le_mul (hpow _ (by omega)) (hG1 (by omega)) (abs_nonneg _) hΛN
  · rw [abs_mul, abs_pow]
    exact mul_le_mul (hpow _ (by omega)) (hG2 (by omega)) (abs_nonneg _) hΛN

private lemma shapeF_le (a b c : ℕ) : shapeF a b (a + b + c) ≤ (a + b + c) ^ 2 := by
  rw [shapeF_eq]
  calc a * (a + b + c - a) + b * (a + b + c - a - b) ≤ a * (a + b + c) + b * (a + b + c) :=
        Nat.add_le_add (Nat.mul_le_mul_left a (Nat.sub_le _ _))
          (Nat.mul_le_mul_left b (by omega))
    _ = (a + b) * (a + b + c) := by ring
    _ ≤ (a + b + c) * (a + b + c) := Nat.mul_le_mul_right _ (by omega)
    _ = (a + b + c) ^ 2 := by ring

private lemma shapeG_le (a b c : ℕ) : shapeG a b (a + b + c) ≤ 2 * (a + b + c) := by
  unfold shapeG
  omega

private lemma lw_numeric {m N F G : ℕ} {L Λ D Mmax δ dlo : ℝ}
    (hm : 100 ≤ m) (hN : N ≤ 3 * m + 3) (hN1 : 1 ≤ N) (hF : F ≤ N ^ 2) (hG : G ≤ 2 * N)
    (hL : (10 : ℝ) ^ 20 ≤ L) (hΛ1 : 1 ≤ Λ) (hΛL : Λ ≤ L) (hmL : (m : ℝ) ≤ Λ)
    (hdlo : Real.exp (-4 * (m : ℝ) * Real.log L) ≤ dlo)
    (hMmax : Mmax = Λ ^ N * (4 * Real.exp ((1 / 250 : ℝ) * Λ)))
    (hδ : δ = Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * Real.log L))
    (hlow : (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2) ^ F * Real.exp (-(1 / 500 : ℝ) * Λ) ^ G *
        (1 / (5 * L)) ^ (N ^ 2) / (N : ℝ) ^ (N ^ 2) ≤ D)
    (hcram : dlo * |D| ≤ (N : ℝ) * ((N - 1).factorial : ℝ) * Mmax ^ (N - 1) * δ) : False := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set ℓ := Real.log L with hℓ
  have hLe : Real.exp ℓ = L := Real.exp_log hLpos
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have he1' : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hexpk : ∀ k : ℕ, Real.exp (k : ℝ) = Real.exp 1 ^ k := fun k => by
    rw [← Real.exp_nat_mul, mul_one]
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    calc (9 : ℝ) ≤ (27 / 10) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      _ = Real.exp 3 := by rw [← hexpk 3]; norm_num
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    calc (5 : ℝ) ≤ (27 / 10) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      _ = Real.exp 2 := by rw [← hexpk 2]; norm_num
  have hℓ10 : 10 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hLpos]
    calc Real.exp 10 = Real.exp 1 ^ 10 := by rw [← hexpk 10]; norm_num
      _ ≤ 3 ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le he1' 10
      _ ≤ 10 ^ 20 := by norm_num
      _ ≤ L := hL
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNr3 : (N : ℝ) ≤ 3 * (m : ℝ) + 3 := by exact_mod_cast hN
  have hmr : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hNL4 : (N : ℝ) ≤ 4 * L := by linarith only [hNr3, hmr, hmL, hΛL]
  have hcast2 : ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; rfl
  have hA : Real.exp (-(3 * (N : ℝ) ^ 2)) ≤ (1 / 9 : ℝ) ^ (N ^ 2) := by
    have h : Real.exp (-3) ≤ 1 / 9 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h9
    calc Real.exp (-(3 * (N : ℝ) ^ 2)) = Real.exp (-3) ^ (N ^ 2) := by
          rw [← Real.exp_nat_mul, hcast2]
          ring_nf
      _ ≤ (1 / 9 : ℝ) ^ (N ^ 2) := pow_le_pow_left₀ (Real.exp_pos _).le h _
  have hB : Real.exp (-((N : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ F := by
    have h : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
    have hFr : (F : ℝ) ≤ (N : ℝ) ^ 2 := by rw [← hcast2]; exact_mod_cast hF
    calc Real.exp (-((N : ℝ) ^ 2)) ≤ Real.exp (-(F : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [hFr])
      _ = Real.exp (-1) ^ F := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ F := pow_le_pow_left₀ (Real.exp_pos _).le h _
  have hC : Real.exp (-(2 / 500 * Λ * (N : ℝ))) ≤ Real.exp (-(1 / 500 : ℝ) * Λ) ^ G := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hGr : (G : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hG
    nlinarith only [hGr, hΛ1]
  have hD : Real.exp (-((ℓ + 2) * (N : ℝ) ^ 2)) ≤ (1 / (5 * L)) ^ (N ^ 2) := by
    have h : Real.exp (-(ℓ + 2)) ≤ 1 / (5 * L) := by
      rw [Real.exp_neg, ← one_div, Real.exp_add, hLe, mul_comm L]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h5 hLpos.le)
    calc Real.exp (-((ℓ + 2) * (N : ℝ) ^ 2)) = Real.exp (-(ℓ + 2)) ^ (N ^ 2) := by
          rw [← Real.exp_nat_mul, hcast2]
          ring_nf
      _ ≤ (1 / (5 * L)) ^ (N ^ 2) := pow_le_pow_left₀ (Real.exp_pos _).le h _
  have hE : (N : ℝ) ^ (N ^ 2) ≤ Real.exp ((ℓ + 2) * (N : ℝ) ^ 2) := by
    have h4L : 4 * L ≤ Real.exp (ℓ + 2) := by
      rw [Real.exp_add, hLe, mul_comm L]
      have : (4 : ℝ) ≤ Real.exp 2 := by linarith only [h5]
      exact mul_le_mul_of_nonneg_right this hLpos.le
    calc (N : ℝ) ^ (N ^ 2) ≤ (4 * L) ^ (N ^ 2) := pow_le_pow_left₀ (by positivity) hNL4 _
      _ ≤ Real.exp (ℓ + 2) ^ (N ^ 2) := pow_le_pow_left₀ (by positivity) h4L _
      _ = Real.exp ((ℓ + 2) * (N : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, hcast2]; ring_nf
  have hT : Real.exp (-(3 * (N : ℝ) ^ 2) + -((N : ℝ) ^ 2) + -(2 / 500 * Λ * (N : ℝ)) +
      -((ℓ + 2) * (N : ℝ) ^ 2) - (ℓ + 2) * (N : ℝ) ^ 2) ≤ D := by
    refine le_trans ?_ hlow
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul (mul_le_mul hA hB (Real.exp_pos _).le (by positivity)) hC
        (Real.exp_pos _).le (by positivity)) hD (Real.exp_pos _).le (by positivity))
      (by positivity) hE
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hT
  have hNe : (N : ℝ) ≤ Real.exp (ℓ + 2) := by
    rw [Real.exp_add, hLe, mul_comm L]
    have : (4 : ℝ) ≤ Real.exp 2 := by linarith only [h5]
    nlinarith only [hNL4, hLpos, this]
  have hfact : ((N - 1).factorial : ℝ) ≤ Real.exp ((N : ℝ) * (ℓ + 2)) := by
    have h1 : (N - 1).factorial ≤ N ^ N :=
      (Nat.factorial_le_pow _).trans
        ((Nat.pow_le_pow_left (Nat.sub_le N 1) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le N 1)))
    calc ((N - 1).factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast h1
      _ ≤ Real.exp (ℓ + 2) ^ N := pow_le_pow_left₀ (by positivity) hNe _
      _ = Real.exp ((N : ℝ) * (ℓ + 2)) := by rw [← Real.exp_nat_mul]
  have hMle : Mmax ≤ Real.exp ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) := by
    rw [hMmax, Real.exp_add, Real.exp_add]
    have hΛN : Λ ^ N ≤ Real.exp ((N : ℝ) * ℓ) := by
      calc Λ ^ N ≤ L ^ N := pow_le_pow_left₀ (by positivity) hΛL _
        _ = Real.exp ℓ ^ N := by rw [hLe]
        _ = Real.exp ((N : ℝ) * ℓ) := by rw [← Real.exp_nat_mul]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by linarith only [h5]
    calc Λ ^ N * (4 * Real.exp (1 / 250 * Λ)) ≤
          Real.exp ((N : ℝ) * ℓ) * (Real.exp 2 * Real.exp (1 / 250 * Λ)) := by gcongr
      _ = Real.exp ((N : ℝ) * ℓ) * Real.exp 2 * Real.exp (1 / 250 * Λ) := by ring
  have hMnn : 0 ≤ Mmax := by rw [hMmax]; positivity
  have hMpow : Mmax ^ (N - 1) ≤ Real.exp ((N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ)) := by
    have hone : 1 ≤ Real.exp ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) :=
      Real.one_le_exp (by positivity)
    calc Mmax ^ (N - 1) ≤ Real.exp ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) ^ (N - 1) :=
          pow_le_pow_left₀ hMnn hMle _
      _ ≤ Real.exp ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) ^ N :=
          pow_le_pow_right₀ hone (Nat.sub_le N 1)
      _ = Real.exp ((N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ)) := by rw [← Real.exp_nat_mul]
  have hup : (N : ℝ) * ((N - 1).factorial : ℝ) * Mmax ^ (N - 1) * δ ≤
      Real.exp ((ℓ + 2) + (N : ℝ) * (ℓ + 2) + (N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) +
        (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * ℓ)) := by
    rw [hδ, Real.exp_add, Real.exp_add, Real.exp_add]
    gcongr
  have hlo : Real.exp (-4 * (m : ℝ) * ℓ + (-(3 * (N : ℝ) ^ 2) + -((N : ℝ) ^ 2) +
      -(2 / 500 * Λ * (N : ℝ)) + -((ℓ + 2) * (N : ℝ) ^ 2) - (ℓ + 2) * (N : ℝ) ^ 2)) ≤
      dlo * |D| := by
    rw [Real.exp_add, abs_of_pos hDpos]
    exact mul_le_mul hdlo hT (Real.exp_pos _).le ((Real.exp_pos _).le.trans hdlo)
  have hfin := Real.exp_le_exp.mp ((hlo.trans hcram).trans hup)
  have hexp :
      (-4 * (m : ℝ) * ℓ + (-(3 * (N : ℝ) ^ 2) + -((N : ℝ) ^ 2) + -(2 / 500 * Λ * (N : ℝ)) +
        -((ℓ + 2) * (N : ℝ) ^ 2) - (ℓ + 2) * (N : ℝ) ^ 2)) -
      ((ℓ + 2) + (N : ℝ) * (ℓ + 2) + (N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) +
        (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * ℓ)) =
      (50 * ((m : ℝ) * Λ) + 50 * ((m : ℝ) ^ 2 * ℓ)) -
      (3 * ((N : ℝ) ^ 2 * ℓ) + 8 * (N : ℝ) ^ 2 + (N : ℝ) * ℓ + 4 * (N : ℝ) +
        (2 / 250) * ((N : ℝ) * Λ) + 4 * ((m : ℝ) * ℓ) + ℓ + 2) := by ring
  have hfin2 : 50 * ((m : ℝ) * Λ) + 50 * ((m : ℝ) ^ 2 * ℓ) ≤
      3 * ((N : ℝ) ^ 2 * ℓ) + 8 * (N : ℝ) ^ 2 + (N : ℝ) * ℓ + 4 * (N : ℝ) +
        (2 / 250) * ((N : ℝ) * Λ) + 4 * ((m : ℝ) * ℓ) + ℓ + 2 := by
    linarith only [hfin, hexp]
  have hN2 : (N : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 + 18 * (m : ℝ) + 9 := by nlinarith only [hNr3, hmr]
  have hN2ℓ : (N : ℝ) ^ 2 * ℓ ≤ 9 * ((m : ℝ) ^ 2 * ℓ) + 18 * ((m : ℝ) * ℓ) + 9 * ℓ := by
    nlinarith only [hN2, hℓ10]
  have hNΛ : (N : ℝ) * Λ ≤ 3 * ((m : ℝ) * Λ) + 3 * Λ := by nlinarith only [hNr3, hΛ1]
  have hNℓ : (N : ℝ) * ℓ ≤ 3 * ((m : ℝ) * ℓ) + 3 * ℓ := by nlinarith only [hNr3, hℓ10]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith only [hmr]
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ10]
  have hmℓ0 : 0 ≤ (m : ℝ) * ℓ := mul_nonneg hm0 hℓ0
  have h1 : 100 * ((m : ℝ) * ℓ) ≤ (m : ℝ) ^ 2 * ℓ := by
    calc 100 * ((m : ℝ) * ℓ) ≤ (m : ℝ) * ((m : ℝ) * ℓ) := mul_le_mul_of_nonneg_right hmr hmℓ0
      _ = (m : ℝ) ^ 2 * ℓ := by ring
  have h2 : 100 * ℓ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_right hmr hℓ0
  have h3 : 10 * ((m : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 * ℓ := by
    calc 10 * ((m : ℝ) ^ 2) ≤ ℓ * ((m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hℓ10 (sq_nonneg _)
      _ = (m : ℝ) ^ 2 * ℓ := by ring
  have h4 : 100 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hmr]
  have h5' : 100 * Λ ≤ (m : ℝ) * Λ := mul_le_mul_of_nonneg_right hmr (by linarith only [hΛ1])
  linarith only [hfin2, hN2, hN2ℓ, hNΛ, hNℓ, hNr3, h1, h2, h3, h4, h5', hmr, hℓ10, hΛ1]

/-! ### Auxiliary system-reduction and complex-ratio helpers -/

/-- `realSystem2 a 0 0 G1 G2` does not depend on `G1` or `G2`. -/
theorem realSystem2_zero_zero (a : ℕ) (G1 G2 H1 H2 : ℝ → ℝ) :
    realSystem2 a 0 0 G1 G2 = realSystem2 a 0 0 H1 H2 := by
  funext s x
  have hs := s.isLt
  unfold realSystem2
  simp only [if_pos (by omega : (s : ℕ) < a)]

/-- `realSystem1 a 0 G1` does not depend on `G1`. -/
theorem realSystem1_zero (a : ℕ) (G1 H1 : ℝ → ℝ) :
    realSystem1 a 0 G1 = realSystem1 a 0 H1 := by
  funext s x
  have hs := s.isLt
  unfold realSystem1
  simp only [if_pos (by omega : (s : ℕ) < a)]

/-- `realSystem1 a b G1` coincides definitionally with `realSystem2 a b 0 G1 G2`. -/
theorem realSystem1_eq_realSystem2_zero (a b : ℕ) (G1 G2 : ℝ → ℝ) :
    realSystem1 a b G1 = realSystem2 a b 0 G1 G2 := by
  funext s x
  have hs := s.isLt
  unfold realSystem1 realSystem2
  split_ifs <;> rfl

/-- Exact global-to-local recentering identity for `realSystem1 a b (curveG1 L K u0)`. -/
theorem realWronskian_realSystem1_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (a b : ℕ) :
    realWronskian (a + b) (realSystem1 a b (curveG1 L K u0)) w =
      recenterAlpha L u0 w ^ (a * b) * recenterBeta L u0 w ^ b *
        realWronskian (a + b) (realSystem1 a b (curveG1 L K (recenterU L u0 w))) 0 := by
  rw [realSystem1_eq_realSystem2_zero a b _ (curveG2 L K u0),
    realSystem1_eq_realSystem2_zero a b _ (curveG2 L K (recenterU L u0 w))]
  simpa using realWronskian_realSystem2_recenter L K hu0 hlam0 hu hlam a b 0

/-- Prefixes of `realSystem1 a b G1`. -/
theorem prefixWronskian_realSystem1 (a b : ℕ) (G1 : ℝ → ℝ) {k : ℕ} (hk : k ≤ a + b) (x : ℝ) :
    prefixWronskian (a + b) (realSystem1 a b G1) k x =
      realWronskian (min k a + (k - a)) (realSystem1 (min k a) (k - a) G1) x := by
  rw [realSystem1_eq_realSystem2_zero a b G1 (fun _ => 0),
    realSystem1_eq_realSystem2_zero (min k a) (k - a) G1 (fun _ => 0)]
  have h1 : min (k - a) b = k - a := by omega
  have h2 : k - a - b = 0 := by omega
  have hpre := prefixWronskian_realSystem2 a b 0 G1 (fun _ => 0) (by omega) x
  rwa [h1, h2] at hpre

/-- Converts a complex Wronskian stability bound `‖(W : ℂ) / (E : ℂ) - 1‖ ≤ δ` (with `δ ≤ 1 / 2`
and `0 < E`) into two-sided real bounds `1 / 2 * E ≤ W ≤ 3 / 2 * E`. -/
theorem real_ratio_of_complex_norm_sub_one_le {W E δ : ℝ} (hE : 0 < E) (hδ : δ ≤ 1 / 2)
    (h : ‖(W : ℂ) / (E : ℂ) - 1‖ ≤ δ) : 1 / 2 * E ≤ W ∧ W ≤ 3 / 2 * E := by
  have h1 : ((W : ℂ) / (E : ℂ) - 1) = (((W / E - 1 : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at h
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans hδ)
  constructor
  · rw [← le_div_iff₀ hE]
    linarith
  · rw [← div_le_iff₀ hE]
    linarith

/-! ### Step D Pólya-ECT + Cramer contradiction theorems (`dn = 2` and `dn = 1`) -/

/-- **Complete Step D contradiction (`dn = 2`).** In the subinterval regime, if the local
`α` and `β` recentering ratios and the local Wronskian ratios on `[ws 0, ws (N - 1)]` satisfy the
Step C bounds, then no approximate relation `d` with `max |d_s| ≥ exp (-4 m log L)` and residuals
`≤ exp (-50 m Λ - 50 m² log L)` can exist. -/
theorem false_of_local_wronskian_ratio_dn2 {L : ℝ} {K m : ℕ} {u0 M m0 : ℝ}
    (hm : 100 ≤ m) (hu0 : 0 < u0) (hu0_le : u0 ≤ 1 / 100) (hM : 1 < M)
    (hL : (10 : ℝ) ^ 20 ≤ L) (hΛL2 : (10 : ℝ) ^ 20 * Real.log L ≤ L / m0)
    (hmΛ : (m : ℝ) ≤ L / m0) (hMm0 : M ≤ m0) (hm0L : m0 ≤ L)
    (ws : Fin (m + 2 + (m + 1) + m) → ℝ) (hws_mono : StrictMono ws)
    (hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i)
    (hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0))
    (hu_pos : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 2 + (m + 1) + m - 1, by omega⟩),
      0 < recenterU L u0 w)
    (hα_lo : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 2 + (m + 1) + m - 1, by omega⟩),
      1 / 2 ≤ recenterAlpha L u0 w)
    (hβ_lo : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 2 + (m + 1) + m - 1, by omega⟩),
      Real.exp (-(1 / 500 : ℝ) * (L / m0)) ≤ recenterBeta L u0 w)
    (hG1 : ∀ r, |curveG1 L K u0 (ws r)| ≤ 4 * Real.exp ((1 / 500 : ℝ) * (L / m0)))
    (hG2 : ∀ r, |curveG2 L K u0 (ws r)| ≤ 4 * Real.exp ((1 / 250 : ℝ) * (L / m0)))
    (hW_ratio : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 2 + (m + 1) + m - 1, by omega⟩),
      ∀ k ≤ m + 2 + (m + 1) + m, 1 ≤ k →
        let ak := min k (m + 2)
        let bk := min (k - (m + 2)) (m + 1)
        let ck := k - (m + 2) - (m + 1)
        1 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0 ≤
          realWronskian (ak + bk + ck)
            (realSystem2 ak bk ck (curveG1 L K (recenterU L u0 w))
              (curveG2 L K (recenterU L u0 w))) 0 ∧
        realWronskian (ak + bk + ck)
            (realSystem2 ak bk ck (curveG1 L K (recenterU L u0 w))
              (curveG2 L K (recenterU L u0 w))) 0 ≤
          3 / 2 * realWronskian (ak + bk + ck) (realExpSystem2 ak bk ck) 0)
    (d : Fin (m + 2 + (m + 1) + m) → ℝ)
    (hd_lo : ∃ s0, Real.exp (-4 * (m : ℝ) * Real.log L) ≤ |d s0|)
    (hd_res : ∀ r, |∑ s, realSystem2 (m + 2) (m + 1) m (curveG1 L K u0) (curveG2 L K u0)
        s (ws r) * d s| ≤
      Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * Real.log L)) : False := by
  let Λ : ℝ := L / m0
  let N : ℕ := m + 2 + (m + 1) + m
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have hexp1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    linarith
  have hm0pos : 0 < m0 := by linarith
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ (10 : ℝ) ^ 20 * Real.log L := by nlinarith
    exact this.trans hΛL2
  have hm01 : 1 ≤ m0 := by linarith
  have hΛL : Λ ≤ L := div_le_self hLpos.le hm01
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hLpos (lt_deriv_gReal L hu0 (by linarith))
  have hU_open : IsOpen {w : ℝ | 0 < recenterU L u0 w} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.div_const _))
  let last : Fin N := ⟨N - 1, by omega⟩
  have htsI : ∀ r : Fin N, ws r ∈ Set.Icc (ws 0) (ws last) := fun r =>
    ⟨hws_mono.monotone (Fin.zero_le r),
      hws_mono.monotone (Fin.le_def.mpr (by have := r.isLt; dsimp [last]; omega))⟩
  have hlam_pos : ∀ w ∈ Set.Icc (ws 0) (ws last), 0 < deriv (gReal L) (recenterU L u0 w) := by
    intro w hw
    have ha := hα_lo w hw
    unfold recenterAlpha at ha
    rw [le_div_iff₀ hlam0_pos] at ha
    linarith
  let Wst : ℝ → ℕ → ℝ := fun w k =>
    realWronskian (min k (m + 2) + min (k - (m + 2)) (m + 1) + (k - (m + 2) - (m + 1)))
      (realSystem2 (min k (m + 2)) (min (k - (m + 2)) (m + 1)) (k - (m + 2) - (m + 1))
        (curveG1 L K (recenterU L u0 w)) (curveG2 L K (recenterU L u0 w))) 0
  have hdet_lo := det_ge_of_wronskian_factor (a := m + 2) (b := m + 1) (c := m)
    (curveG1 L K u0) (curveG2 L K u0) hU_open (contDiffOn_curveG1 L K u0)
    (contDiffOn_curveG2 L K u0) hu_pos (recenterAlpha L u0) (recenterBeta L u0) Wst
    (αlo := 1 / 2) (βlo := Real.exp (-(1 / 500 : ℝ) * Λ)) (by norm_num) (Real.exp_pos _)
    hα_lo hβ_lo
    (fun w hw k hk => by
      rw [prefixWronskian_realSystem2 _ _ _ _ _ hk]
      exact realWronskian_realSystem2_recenter L K hu0 hlam0_pos (hu_pos w hw)
        (hlam_pos w hw) _ _ _)
    (fun w hw k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hW0 : Wst w 0 = 1 := by
          dsimp [Wst]
          rw [← realWronskian_cast (by omega :
            0 = min 0 (m + 2) + min (0 - (m + 2)) (m + 1) + (0 - (m + 2) - (m + 1)))]
          exact realWronskian_zero _ _
        rw [prefixWronskian_zero, hW0]
        constructor <;> norm_num
      · rw [prefixWronskian_realExpSystem2 _ _ _ hk]
        exact hW_ratio w hw k hk hk1)
    ws hws_mono.monotone htsI
  have hgap' : ∀ i j, i < j → 1 / (5 * L) ≤ ws j - ws i := by
    intro i j hij
    have hML : M ≤ L := hMm0.trans hm0L
    have hM2 : M ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hML 2
    have h1 : 1 / (5 * L) ≤ L / (5 * M ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans (hws_gap i j hij)
  have hV_lo := lw_vandermonde_ge ws (γ := 1 / (5 * L)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hgap'
  have hfact_le := lw_prod_factorial_le N
  let D : ℝ := (Matrix.of fun r s : Fin N =>
    realSystem2 (m + 2) (m + 1) m (curveG1 L K u0) (curveG2 L K u0) s (ws r)).det
  have hcoef0 : 0 ≤ (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF (m + 2) (m + 1) N *
      Real.exp (-(1 / 500 : ℝ) * Λ) ^ shapeG (m + 2) (m + 1) N := by positivity
  have hlow : (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF (m + 2) (m + 1) N *
      Real.exp (-(1 / 500 : ℝ) * Λ) ^ shapeG (m + 2) (m + 1) N *
      (1 / (5 * L)) ^ (N ^ 2) / (N : ℝ) ^ (N ^ 2) ≤ D := by
    refine le_trans ?_ hdet_lo
    exact div_le_div₀ (mul_nonneg hcoef0 (lw_prod_sub_nonneg hws_mono.monotone))
      (mul_le_mul_of_nonneg_left hV_lo hcoef0) (by positivity) hfact_le
  let Mmax : ℝ := Λ ^ N * (4 * Real.exp ((1 / 250 : ℝ) * Λ))
  have hMat : ∀ r s : Fin N,
      |realSystem2 (m + 2) (m + 1) m (curveG1 L K u0) (curveG2 L K u0) s (ws r)| ≤ Mmax := by
    intro r s
    refine lw_entry_le (m + 2) (m + 1) m _ _ hΛ1 ?_ ?_ (fun _ => ?_) (fun _ => hG2 r) s
    · exact (hws_abs r).trans (by nlinarith)
    · have : 1 ≤ Real.exp ((1 / 250 : ℝ) * Λ) := Real.one_le_exp (by positivity)
      linarith
    · exact (hG1 r).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith : (1 / 500 : ℝ) * Λ ≤ (1 / 250 : ℝ) * Λ))
        (by norm_num))
  obtain ⟨s0, hs0⟩ := hd_lo
  have hcram := cramer_mul_det_le
    (Matrix.of fun r s : Fin N =>
      realSystem2 (m + 2) (m + 1) m (curveG1 L K u0) (curveG2 L K u0) s (ws r))
    d (M_max := Mmax) (δ := Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * Real.log L))
    (by positivity) (Real.exp_pos _).le (fun r s => by simpa using hMat r s)
    (fun r => by simpa using hd_res r) s0
  exact lw_numeric hm (by omega) (by omega) (shapeF_le (m + 2) (m + 1) m)
    (shapeG_le (m + 2) (m + 1) m) hL hΛ1 hΛL hmΛ hs0 rfl rfl hlow hcram

/-- **Complete Step D contradiction (`dn = 1`).** Analogous to `false_of_local_wronskian_ratio_dn2`
for the `(m + 1, m)` prefix system `realSystem1 (m + 1) m (curveG1 L K u0)`. -/
theorem false_of_local_wronskian_ratio_dn1 {L : ℝ} {K m : ℕ} {u0 M m0 : ℝ}
    (hm : 100 ≤ m) (hu0 : 0 < u0) (hu0_le : u0 ≤ 1 / 100) (hM : 1 < M)
    (hL : (10 : ℝ) ^ 20 ≤ L) (hΛL2 : (10 : ℝ) ^ 20 * Real.log L ≤ L / m0)
    (hmΛ : (m : ℝ) ≤ L / m0) (hMm0 : M ≤ m0) (hm0L : m0 ≤ L)
    (ws : Fin (m + 1 + m) → ℝ) (hws_mono : StrictMono ws)
    (hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i)
    (hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0))
    (hu_pos : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 1 + m - 1, by omega⟩), 0 < recenterU L u0 w)
    (hα_lo : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 1 + m - 1, by omega⟩),
      1 / 2 ≤ recenterAlpha L u0 w)
    (hβ_lo : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 1 + m - 1, by omega⟩),
      Real.exp (-(1 / 500 : ℝ) * (L / m0)) ≤ recenterBeta L u0 w)
    (hG1 : ∀ r, |curveG1 L K u0 (ws r)| ≤ 4 * Real.exp ((1 / 500 : ℝ) * (L / m0)))
    (hW_ratio : ∀ w ∈ Set.Icc (ws 0) (ws ⟨m + 1 + m - 1, by omega⟩),
      ∀ k ≤ m + 1 + m, 1 ≤ k →
        let ak := min k (m + 1)
        let bk := k - (m + 1)
        1 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0 ≤
          realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K (recenterU L u0 w))) 0 ∧
        realWronskian (ak + bk) (realSystem1 ak bk (curveG1 L K (recenterU L u0 w))) 0 ≤
          3 / 2 * realWronskian (ak + bk) (realSystem1 ak bk Real.exp) 0)
    (d : Fin (m + 1 + m) → ℝ)
    (hd_lo : ∃ s0, Real.exp (-4 * (m : ℝ) * Real.log L) ≤ |d s0|)
    (hd_res : ∀ r, |∑ s, realSystem1 (m + 1) m (curveG1 L K u0) s (ws r) * d s| ≤
      Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * Real.log L)) : False := by
  let Λ : ℝ := L / m0
  let N : ℕ := m + 1 + m
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have hexp1 : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    linarith
  have hm0pos : 0 < m0 := by linarith
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ (10 : ℝ) ^ 20 * Real.log L := by nlinarith
    exact this.trans hΛL2
  have hm01 : 1 ≤ m0 := by linarith
  have hΛL : Λ ≤ L := div_le_self hLpos.le hm01
  have hlam0_pos : 0 < deriv (gReal L) u0 :=
    lt_trans hLpos (lt_deriv_gReal L hu0 (by linarith))
  have hU_open : IsOpen {w : ℝ | 0 < recenterU L u0 w} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_id.div_const _))
  let last : Fin N := ⟨N - 1, by omega⟩
  have htsI : ∀ r : Fin N, ws r ∈ Set.Icc (ws 0) (ws last) := fun r =>
    ⟨hws_mono.monotone (Fin.zero_le r),
      hws_mono.monotone (Fin.le_def.mpr (by have := r.isLt; dsimp [last]; omega))⟩
  have hlam_pos : ∀ w ∈ Set.Icc (ws 0) (ws last), 0 < deriv (gReal L) (recenterU L u0 w) := by
    intro w hw
    have ha := hα_lo w hw
    unfold recenterAlpha at ha
    rw [le_div_iff₀ hlam0_pos] at ha
    linarith
  let Wst : ℝ → ℕ → ℝ := fun w k =>
    realWronskian (min k (m + 1) + (k - (m + 1)))
      (realSystem1 (min k (m + 1)) (k - (m + 1)) (curveG1 L K (recenterU L u0 w))) 0
  have hdet_lo := det_ge_of_wronskian_factor (a := m + 1) (b := m) (c := 0)
    (curveG1 L K u0) (fun _ => 0) hU_open (contDiffOn_curveG1 L K u0)
    contDiffOn_const hu_pos (recenterAlpha L u0) (recenterBeta L u0) Wst
    (αlo := 1 / 2) (βlo := Real.exp (-(1 / 500 : ℝ) * Λ)) (by norm_num) (Real.exp_pos _)
    hα_lo hβ_lo
    (fun w hw k hk => by
      change prefixWronskian (m + 1 + m)
        (realSystem2 (m + 1) m 0 (curveG1 L K u0) fun _ => 0) k w = _
      rw [← realSystem1_eq_realSystem2_zero (m + 1) m, prefixWronskian_realSystem1 (m + 1) m _ hk]
      have := realWronskian_realSystem1_recenter L K hu0 hlam0_pos (hu_pos w hw)
        (hlam_pos w hw) (min k (m + 1)) (k - (m + 1))
      have hmin : min (k - (m + 1)) m = k - (m + 1) := by omega
      have hsub : k - (m + 1) - m = 0 := by omega
      simpa [shapeF, shapeG, hmin, hsub, Wst] using this)
    (fun w hw k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hW0 : Wst w 0 = 1 := by
          dsimp [Wst]
          rw [← realWronskian_cast (by omega : 0 = min 0 (m + 1) + (0 - (m + 1)))]
          exact realWronskian_zero _ _
        rw [prefixWronskian_zero, hW0]
        constructor <;> norm_num
      · have hE : prefixWronskian (m + 1 + m + 0) (realExpSystem2 (m + 1) m 0) k 0 =
            realWronskian (min k (m + 1) + (k - (m + 1)))
              (realSystem1 (min k (m + 1)) (k - (m + 1)) Real.exp) 0 := by
          have h1 : realExpSystem2 (m + 1) m 0 = realSystem1 (m + 1) m Real.exp := by
            unfold realExpSystem2
            exact (realSystem1_eq_realSystem2_zero (m + 1) m Real.exp _).symm
          change prefixWronskian (m + 1 + m) (realExpSystem2 (m + 1) m 0) k 0 = _
          rw [h1]
          exact prefixWronskian_realSystem1 (m + 1) m Real.exp hk 0
        rw [hE]
        exact hW_ratio w hw k hk hk1)
    ws hws_mono.monotone htsI
  have hsys : realSystem2 (m + 1) m 0 (curveG1 L K u0) (fun _ => 0) =
      realSystem1 (m + 1) m (curveG1 L K u0) :=
    (realSystem1_eq_realSystem2_zero (m + 1) m _ _).symm
  rw [hsys] at hdet_lo
  have hgap' : ∀ i j, i < j → 1 / (5 * L) ≤ ws j - ws i := by
    intro i j hij
    have hML : M ≤ L := hMm0.trans hm0L
    have hM2 : M ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) hML 2
    have h1 : 1 / (5 * L) ≤ L / (5 * M ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans (hws_gap i j hij)
  have hV_lo := lw_vandermonde_ge ws (γ := 1 / (5 * L)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hgap'
  have hfact_le := lw_prod_factorial_le N
  let D : ℝ := (Matrix.of fun r s : Fin N =>
    realSystem1 (m + 1) m (curveG1 L K u0) s (ws r)).det
  have hcoef0 : 0 ≤ (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF (m + 1) m N *
      Real.exp (-(1 / 500 : ℝ) * Λ) ^ shapeG (m + 1) m N := by positivity
  have hlow : (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF (m + 1) m N *
      Real.exp (-(1 / 500 : ℝ) * Λ) ^ shapeG (m + 1) m N *
      (1 / (5 * L)) ^ (N ^ 2) / (N : ℝ) ^ (N ^ 2) ≤ D := by
    refine le_trans ?_ hdet_lo
    exact div_le_div₀ (mul_nonneg hcoef0 (lw_prod_sub_nonneg hws_mono.monotone))
      (mul_le_mul_of_nonneg_left hV_lo hcoef0) (by positivity) hfact_le
  let Mmax : ℝ := Λ ^ N * (4 * Real.exp ((1 / 250 : ℝ) * Λ))
  have hMat : ∀ r s : Fin N,
      |realSystem1 (m + 1) m (curveG1 L K u0) s (ws r)| ≤ Mmax := by
    intro r s
    rw [← hsys]
    refine lw_entry_le (m + 1) m 0 _ _ hΛ1 ?_ ?_ (fun _ => ?_) (fun h0 => by omega) s
    · exact (hws_abs r).trans (by nlinarith)
    · have : 1 ≤ Real.exp ((1 / 250 : ℝ) * Λ) := Real.one_le_exp (by positivity)
      linarith
    · exact (hG1 r).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith : (1 / 500 : ℝ) * Λ ≤ (1 / 250 : ℝ) * Λ))
        (by norm_num))
  obtain ⟨s0, hs0⟩ := hd_lo
  have hcram := cramer_mul_det_le
    (Matrix.of fun r s : Fin N => realSystem1 (m + 1) m (curveG1 L K u0) s (ws r))
    d (M_max := Mmax) (δ := Real.exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * Real.log L))
    (by positivity) (Real.exp_pos _).le (fun r s => by simpa using hMat r s)
    (fun r => by simpa using hd_res r) s0
  exact lw_numeric hm (by omega) (by omega) (shapeF_le (m + 1) m 0)
    (shapeG_le (m + 1) m 0) hL hΛ1 hΛL hmΛ hs0 rfl rfl hlow hcram

end SingmastersConjecture.Outer.SqrtLogBound
