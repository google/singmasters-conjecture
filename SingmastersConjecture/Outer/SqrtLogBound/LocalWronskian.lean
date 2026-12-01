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

/-! # Local Wronskians of the recentered Bernoulli curve (Step C bridge and Step D contradiction) -/

@[expose] public section

open scoped ContDiff
open Matrix Finset
open Real (exp)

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

/-- `realSystem2 a 0 0 G1 G2` does not depend on `G1` or `G2`. -/
theorem realSystem2_zero_zero (a : ℕ) (G1 G2 H1 H2 : ℝ → ℝ) :
    realSystem2 a 0 0 G1 G2 = realSystem2 a 0 0 H1 H2 := by
  funext s x; have hs := s.isLt; simp [realSystem2, show (s : ℕ) < a by omega]
/-- `realSystem1 a 0 G1` does not depend on `G1`. -/
theorem realSystem1_zero (a : ℕ) (G1 H1 : ℝ → ℝ) :
    realSystem1 a 0 G1 = realSystem1 a 0 H1 := by
  funext s x; have hs := s.isLt; simp [realSystem1, show (s : ℕ) < a by omega]
/-- `realSystem1 a b G1` coincides definitionally with `realSystem2 a b 0 G1 G2`. -/
theorem realSystem1_eq_realSystem2_zero (a b : ℕ) (G1 G2 : ℝ → ℝ) :
    realSystem1 a b G1 = realSystem2 a b 0 G1 G2 := by
  funext s x; have hs := s.isLt; unfold realSystem1 realSystem2; split_ifs <;> rfl
/-- Converts `‖(W : ℂ) / (E : ℂ) - 1‖ ≤ δ` (`δ ≤ 1/2`, `0 < E`) into `E/2 ≤ W ≤ 3E/2`. -/
theorem real_ratio_of_complex_norm_sub_one_le {W E δ : ℝ} (hE : 0 < E) (hδ : δ ≤ 1 / 2)
    (h : ‖(W : ℂ) / (E : ℂ) - 1‖ ≤ δ) : 1 / 2 * E ≤ W ∧ W ≤ 3 / 2 * E := by
  rw [show (W : ℂ) / (E : ℂ) - 1 = (((W / E - 1 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs] at h
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans hδ)
  exact ⟨(le_div_iff₀ hE).mp (by linarith), (div_le_iff₀ hE).mp (by linarith)⟩

/-! ### Affine rescaling & recentering of `realSystem2` -/

private def rc_off (a b k : ℕ) : ℕ := if k < a then 0 else if k < a + b then a else a + b
private def rc_blk {X : Type} (a b k : ℕ) (x0 x1 x2 : X) : X :=
  if k < a then x0 else if k < a + b then x1 else x2
private noncomputable def rc_T (a b : ℕ) (y : ℝ) (t s : ℕ) : ℝ :=
  if rc_off a b s ≤ t ∧ t ≤ s then
    ((s - rc_off a b s).choose (t - rc_off a b s) : ℝ) * y ^ (s - t) else 0
private lemma realWronskian_realSystem2_affine_rescale (a b c : ℕ) (G1 G2 H1 H2 : ℝ → ℝ)
    {α β w : ℝ} (hα : α ≠ 0) (h1 : ∀ ζ, G1 (w + ζ / α) = β * H1 ζ)
    (h2 : ∀ ζ, G2 (w + ζ / α) = β ^ 2 * H2 ζ)
    (hH1 : ContDiffAt ℝ (a + b + c) H1 0) (hH2 : ContDiffAt ℝ (a + b + c) H2 0) :
    realWronskian (a + b + c) (realSystem2 a b c G1 G2) w =
      α ^ (a * b + a * c + b * c) * β ^ (b + 2 * c) *
        realWronskian (a + b + c) (realSystem2 a b c H1 H2) 0 := by
  have hoff : ∀ k, rc_off a b k ≤ k := fun _ => by unfold rc_off; split_ifs <;> omega
  have hsys : ∀ (F1 F2 : ℝ → ℝ) (s : Fin (a + b + c)) (x : ℝ), realSystem2 a b c F1 F2 s x =
      x ^ ((s : ℕ) - rc_off a b s) * rc_blk a b s (fun _ => (1 : ℝ)) F1 F2 x := fun _ _ _ _ => by
    unfold realSystem2 rc_off rc_blk; split_ifs <;> simp
  let φH := realSystem2 a b c H1 H2; let fH k := rc_blk a b k (fun _ => (1 : ℝ)) H1 H2
  let cv (s : Fin (a + b + c)) := α⁻¹ ^ (s.1 - rc_off a b s) * rc_blk a b s 1 β (β ^ 2)
  let T : Matrix (Fin (a + b + c)) (Fin (a + b + c)) ℝ := of fun t s => rc_T a b (α * w) t s
  have hχd t : ContDiffAt ℝ (a + b + c : ℕ) (φH t) 0 := by
    rw [show φH t = fun x => x ^ (t.1 - rc_off a b t) * fH t x from funext (hsys H1 H2 t)]
    refine ContDiffAt.mul (by fun_prop) ?_; unfold fH rc_blk
    split_ifs <;> first | exact contDiffAt_const | exact_mod_cast hH1 | exact_mod_cast hH2
  have hT : T.det = 1 := (det_of_isUpperTriangular (M := T) fun i j hij => by
    have : j.1 < i := hij
    simp only [T, of_apply, rc_T, if_neg (show ¬ (rc_off a b j ≤ i ∧ i.1 ≤ j) by omega)]).trans
      (prod_eq_one fun s _ => by simp [T, rc_T, hoff s])
  have hbinom (u : ℝ) {s : ℕ} (hs : s < a + b + c) : (u + α * w) ^ (s - rc_off a b s) * fH s u =
      ∑ k ∈ range (a + b + c), rc_T a b (α * w) k s * (u ^ (k - rc_off a b k) * fH k u) := by
    have ho := hoff s; rw [← sum_subset (s₁ := Ico (rc_off a b s) (s + 1))
      (fun k hk => mem_range.2 (by rw [mem_Ico] at hk; omega))
      (fun k _ hk => by rw [mem_Ico] at hk; rw [rc_T, if_neg (by omega), zero_mul]),
      sum_Ico_eq_sum_range, show s + 1 - rc_off a b s = (s - rc_off a b s) + 1 by omega,
      add_pow, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s - rc_off a b s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hsb : rc_off a b (rc_off a b s + j) = rc_off a b s ∧ fH (rc_off a b s + j) = fH s := by
      unfold rc_off at ho hj' ⊢; unfold fH rc_blk
      refine ⟨?_, ?_⟩ <;> split_ifs at ho hj' ⊢ <;> first | rfl | omega
    rw [hsb.1, hsb.2, rc_T, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      show s - (rc_off a b s + j) = s - rc_off a b s - j by omega]; ring
  have hfun : (fun s u => realSystem2 a b c G1 G2 s (α⁻¹ * u + w)) =
      fun s u => cv s * ∑ t, T t s * φH t u := by
    funext s u; rw [show ∑ t, T t s * φH t u = ∑ k ∈ range (a + b + c),
        rc_T a b (α * w) k s * (u ^ (k - rc_off a b k) * fH k u) by
      simp only [T, of_apply, φH, hsys]; exact Fin.sum_univ_eq_sum_range (fun k =>
        rc_T a b (α * w) k s * (u ^ (k - rc_off a b k) * fH k u)) (a + b + c),
      ← hbinom u s.2, hsys, show rc_blk a b s (fun _ => (1 : ℝ)) G1 G2 (α⁻¹ * u + w) =
        rc_blk a b s 1 β (β ^ 2) * fH s u by
          have hu : α⁻¹ * u + w = w + u / α := by ring
          unfold fH rc_blk; split_ifs <;> simp [hu, h1, h2],
      show α⁻¹ * u + w = α⁻¹ * (u + α * w) by field_simp, mul_pow]; simp only [cv]; ring
  have hmul : realWronskian (a + b + c) (fun s u => ∑ t, T t s * φH t u) 0 =
      T.det * realWronskian (a + b + c) φH 0 := by
    rw [realWronskian, realWronskian, mul_comm, ← det_mul]; congr 1; ext r s
    have hr : (r.1 : WithTop ℕ∞) ≤ ((a + b + c : ℕ) : WithTop ℕ∞) := by exact_mod_cast r.2.le
    rw [mul_apply, of_apply,
      iteratedDeriv_fun_sum fun t _ => contDiffAt_const.mul ((hχd t).of_le hr)]
    exact sum_congr rfl fun _ _ => by simp [mul_comm]
  have hconst : α ^ ((a + b + c) * (a + b + c - 1) / 2) * ∏ s, cv s =
      α ^ (a * b + a * c + b * c) * β ^ (b + 2 * c) := by
    have hpc (m : ℕ) (f : ℕ → ℝ) (v : ℝ) (hv : ∀ k < m, f k = v) : ∏ k ∈ range m, f k = v ^ m := by
      rw [prod_congr rfl fun k hk => hv k (mem_range.1 hk), prod_const, card_range]
    rw [← sum_range_id, ← Fin.sum_univ_eq_sum_range, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      prod_congr rfl (fun (s : Fin (a + b + c)) _ => show α ^ s.1 * cv s =
        α ^ rc_off a b s * rc_blk a b s 1 β (β ^ 2) by
          simp only [cv]; rw [show α ^ s.1 = α ^ rc_off a b s * α ^ (s.1 - rc_off a b s) by
            rw [← pow_add, Nat.add_sub_cancel' (hoff s)], inv_pow, mul_assoc,
            ← mul_assoc (α ^ (s.1 - rc_off a b s)), mul_inv_cancel₀ (pow_ne_zero _ hα), one_mul]),
      Fin.prod_univ_eq_prod_range (fun k => α ^ rc_off a b k * rc_blk a b k 1 β (β ^ 2)),
      prod_range_add, prod_range_add, hpc a _ 1 (fun k hk => by simp [rc_off, rc_blk, hk]),
      hpc b _ (α ^ a * β) (fun k hk => by
        simp [rc_off, rc_blk, show ¬ a + k < a by omega, show a + k < a + b by omega]),
      hpc c _ (α ^ (a + b) * β ^ 2) (fun k _ => by
        simp [rc_off, rc_blk, show ¬ a + b + k < a by omega, show ¬ a + b + k < a + b by omega])]
    ring
  have key := realWronskian_comp_affine (a + b + c) (realSystem2 a b c G1 G2) α⁻¹ w 0
  rw [mul_zero, zero_add, hfun, realWronskian_smul_cols, hmul, hT, one_mul] at key
  dsimp only [φH] at key
  rw [← hconst, mul_assoc, key, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα, one_pow, one_mul]
private lemma rc_GhatC_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    GhatC L K u0 ((w + ζ / recenterAlpha L u0 w : ℝ) : ℂ) =
      (recenterBeta L u0 w : ℂ) * GhatC L K (recenterU L u0 w) (ζ : ℂ) := by
  have hF0 : ∀ {u : ℝ}, 0 < u →
      (u : ℂ) * F0C L ((1 / u : ℝ) : ℂ) = ((exp (gReal L u) : ℝ) : ℂ) := fun {u} h => by
    have he := exp_gComplex_eq L (u := (u : ℂ)) (by simpa using h)
    rw [gComplex_ofReal L h, ← Complex.ofReal_exp] at he
    rw [he, Complex.ofReal_div, Complex.ofReal_one]
  have harg : (u0 : ℂ) + ((w + ζ / recenterAlpha L u0 w : ℝ) : ℂ) /
      ((deriv (gReal L) u0 : ℝ) : ℂ) =
      ((recenterU L u0 w : ℝ) : ℂ) + (ζ : ℂ) / ((deriv (gReal L) (recenterU L u0 w) : ℝ) : ℂ) := by
    exact_mod_cast (show u0 + (w + ζ / recenterAlpha L u0 w) / deriv (gReal L) u0 =
      recenterU L u0 w + ζ / deriv (gReal L) (recenterU L u0 w) by
        have h0 := hlam0.ne'; have hs := hlam.ne'; unfold recenterAlpha
        generalize deriv (gReal L) (recenterU L u0 w) = ls at hs ⊢
        unfold recenterU; field_simp; ring)
  have he (r : ℝ) : ((exp r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos r).ne'
  unfold GhatC; rw [harg, hF0 hu0, hF0 hu, recenterBeta, Real.exp_sub, Complex.ofReal_div]
  field_simp [he (gReal L u0), he (gReal L (recenterU L u0 w))]
/-- Recentering the first curve: `G1_{u0}(w + ζ / α) = β · G1_{u_*}(ζ)`. -/
theorem curveG1_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    curveG1 L K u0 (w + ζ / recenterAlpha L u0 w) =
      recenterBeta L u0 w * curveG1 L K (recenterU L u0 w) ζ := by
  unfold curveG1; rw [rc_GhatC_recenter L K hu0 hlam0 hu hlam ζ, Complex.re_ofReal_mul]
/-- Recentering the second curve: `G2_{u0}(w + ζ / α) = β ^ 2 · G2_{u_*}(ζ)`. -/
theorem curveG2_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (ζ : ℝ) :
    curveG2 L K u0 (w + ζ / recenterAlpha L u0 w) =
      recenterBeta L u0 w ^ 2 * curveG2 L K (recenterU L u0 w) ζ := by
  unfold curveG2; rw [rc_GhatC_recenter L K hu0 hlam0 hu hlam ζ, mul_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma rc_isOpen_halfPlane (L u0 : ℝ) :
    IsOpen {ζ : ℂ | 0 < ((u0 : ℂ) + ζ / ((deriv (gReal L) u0 : ℝ) : ℂ)).re} :=
  isOpen_lt continuous_const (by fun_prop)
private lemma rc_halfPlane_real (L u0 : ℝ) :
    {x : ℝ | (x : ℂ) ∈ {ζ : ℂ | 0 < ((u0 : ℂ) + ζ / ((deriv (gReal L) u0 : ℝ) : ℂ)).re}} =
      {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} := by
  ext x; simp only [Set.mem_ofPred_eq]
  rw [← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
private lemma contDiffOn_curveG1 (L : ℝ) (K : ℕ) (u0 : ℝ) :
    ContDiffOn ℝ ∞ (curveG1 L K u0) {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} :=
  rc_halfPlane_real L u0 ▸
    contDiffOn_re_comp_ofReal (rc_isOpen_halfPlane L u0) (differentiableOn_GhatC L K u0)
private lemma contDiffOn_curveG2 (L : ℝ) (K : ℕ) (u0 : ℝ) :
    ContDiffOn ℝ ∞ (curveG2 L K u0) {w : ℝ | 0 < u0 + w / deriv (gReal L) u0} :=
  rc_halfPlane_real L u0 ▸ contDiffOn_re_comp_ofReal (f := fun ζ => (GhatC L K u0 ζ) ^ 2)
    (rc_isOpen_halfPlane L u0) ((differentiableOn_GhatC L K u0).pow 2)

/-- Local Wronskian recentering identity at `w` via `u_*(w)`, `α(w)`, `β(w)`. -/
theorem realWronskian_realSystem2_recenter (L : ℝ) (K : ℕ) {u0 w : ℝ} (hu0 : 0 < u0)
    (hlam0 : 0 < deriv (gReal L) u0) (hu : 0 < recenterU L u0 w)
    (hlam : 0 < deriv (gReal L) (recenterU L u0 w)) (a b c : ℕ) :
    realWronskian (a + b + c) (realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0)) w =
      recenterAlpha L u0 w ^ (a * b + a * c + b * c) * recenterBeta L u0 w ^ (b + 2 * c) *
        realWronskian (a + b + c)
          (realSystem2 a b c (curveG1 L K (recenterU L u0 w))
            (curveG2 L K (recenterU L u0 w))) 0 := by
  have hmem : {x : ℝ | 0 < recenterU L u0 w + x / deriv (gReal L) (recenterU L u0 w)} ∈ nhds 0 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa using hu)
  have hk : ((a + b + c : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact realWronskian_realSystem2_affine_rescale a b c _ _ _ _ (div_pos hlam hlam0).ne'
    (curveG1_recenter L K hu0 hlam0 hu hlam) (curveG2_recenter L K hu0 hlam0 hu hlam)
    (by exact_mod_cast ((contDiffOn_curveG1 L K (recenterU L u0 w)).contDiffAt hmem).of_le hk)
    (by exact_mod_cast ((contDiffOn_curveG2 L K (recenterU L u0 w)).contDiffAt hmem).of_le hk)

/-! ### Bridge: complex Hermite–Padé Wronskians at `0` as real Wronskians -/

/-- `GhatC = exp ζ · (1 + Φ1 ζ)` for every `ζ` (pure algebra from `localPerturb1`). -/
theorem GhatC_eq_exp_mul (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) :
    GhatC L K u_star ζ = Complex.exp ζ * (1 + localPerturb1 L K u_star ζ) := by
  have h : Complex.exp ζ * Complex.exp (-ζ) = 1 := by rw [← Complex.exp_add, add_neg_cancel]; simp
  unfold localPerturb1; linear_combination (-GhatC L K u_star ζ) * h
/-- `GhatC ^ 2 = exp (2 ζ) · (1 + Φ2 ζ)` for every `ζ` (pure algebra from `localPerturb2`). -/
theorem GhatC_sq_eq_exp_mul (L : ℝ) (K : ℕ) (u_star : ℝ) (ζ : ℂ) :
    GhatC L K u_star ζ ^ 2 = Complex.exp (2 * ζ) * (1 + localPerturb2 L K u_star ζ) := by
  have h : Complex.exp (2 * ζ) * Complex.exp (-2 * ζ) = 1 := by
    rw [← Complex.exp_add, show 2 * ζ + -2 * ζ = 0 by ring]; simp
  unfold localPerturb2; linear_combination (-(GhatC L K u_star ζ ^ 2)) * h

private lemma lb_det_eq_realWronskian2 (a b c : ℕ) (G1 G2 : ℂ → ℂ) (g1 g2 : ℝ → ℝ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hG1 : DifferentiableOn ℂ G1 U)
    (hG2 : DifferentiableOn ℂ G2 U) (hr1 : ∀ x : ℝ, (x : ℂ) ∈ U → (G1 x).im = 0)
    (hr2 : ∀ x : ℝ, (x : ℂ) ∈ U → (G2 x).im = 0) (he1 : ∀ x : ℝ, (G1 x).re = g1 x)
    (he2 : ∀ x : ℝ, (G2 x).re = g2 x) :
    det (of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w))
        (fun k w => w ^ (k : ℕ) * G2 w) s) 0) =
      ((realWronskian (a + b + c) (realSystem2 a b c g1 g2) 0 : ℝ) : ℂ) := by
  let F : Fin (a + b + c) → ℂ → ℂ :=
    Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w))
      (fun k w => w ^ (k : ℕ) * G2 w)
  have hsys : realSystem2 a b c g1 g2 = fun s (x : ℝ) => (F s x).re := by
    rw [realSystem2_eq_addCases]; funext s x; induction s using Fin.addCases with
    | left st => induction st using Fin.addCases with
      | left _ => simp [F, ← Complex.ofReal_pow] | right _ => simp [F, ← Complex.ofReal_pow, he1]
    | right _ => simp [F, ← Complex.ofReal_pow, he2]
  rw [hsys]; refine det_iteratedDeriv_zero_eq_realWronskian F hU (fun s => ?_) (fun s x hx => ?_) h0
  · induction s using Fin.addCases with
    | left st => induction st using Fin.addCases with
      | left _ => simp only [F, Fin.addCases_left]; exact (differentiable_pow _).differentiableOn
      | right _ => simp only [F, Fin.addCases_left, Fin.addCases_right]
                   exact (differentiable_pow _).differentiableOn.mul hG1
    | right _ =>
      simp only [F, Fin.addCases_right]; exact (differentiable_pow _).differentiableOn.mul hG2
  · induction s using Fin.addCases with
    | left st => induction st using Fin.addCases with
      | left _ => simp [F, ← Complex.ofReal_pow]
      | right _ => simp [F, ← Complex.ofReal_pow, hr1 x hx]
    | right _ => simp [F, ← Complex.ofReal_pow, hr2 x hx]
private lemma lb_det_eq_realWronskian1 (a b : ℕ) (G1 : ℂ → ℂ) (g1 : ℝ → ℝ)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hG1 : DifferentiableOn ℂ G1 U)
    (hr1 : ∀ x : ℝ, (x : ℂ) ∈ U → (G1 x).im = 0) (he1 : ∀ x : ℝ, (G1 x).re = g1 x) :
    det (of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * G1 w) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b g1) 0 : ℝ) : ℂ) := by
  have h0r : ∀ (f : Fin (a + b) → ℂ → ℂ) (g : Fin 0 → ℂ → ℂ) (s : Fin (a + b)),
      Fin.addCases (motive := fun _ => ℂ → ℂ) f g s = f s := fun f g s => by
    simpa [Fin.castAdd_zero] using @Fin.addCases_left (a + b) 0 (fun _ => ℂ → ℂ) f g s
  simpa [h0r, ← realSystem1_eq_realSystem2_zero] using
    lb_det_eq_realWronskian2 a b 0 G1 (fun _ => 0) g1 (fun _ => 0) hU h0 hG1
      (differentiableOn_const 0) hr1 (fun _ _ => rfl) he1 (fun _ => rfl)

/-- The `d_n = 2` bridge for the recentered Bernoulli curve. -/
theorem realWronskian_GhatC_eq_complex_det_dn2 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star)
    (a b c : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * (Complex.exp w * (1 + localPerturb1 L K u_star w))))
        (fun k w => w ^ (k : ℕ) * (Complex.exp (2 * w) * (1 + localPerturb2 L K u_star w))) s)
        0) =
      ((realWronskian (a + b + c)
        (realSystem2 a b c (curveG1 L K u_star) (curveG2 L K u_star)) 0 : ℝ) : ℂ) := by
  simp_rw [← GhatC_eq_exp_mul, ← GhatC_sq_eq_exp_mul]
  exact lb_det_eq_realWronskian2 a b c _ _ _ _ (rc_isOpen_halfPlane L u_star) (by simpa using hu)
    (differentiableOn_GhatC L K u_star) ((differentiableOn_GhatC L K u_star).pow 2)
    (fun x hx => im_GhatC_ofReal L K hu (by simpa [← rc_halfPlane_real] using hx))
    (fun x hx => by
      rw [pow_two, Complex.mul_im, im_GhatC_ofReal L K hu (by simpa [← rc_halfPlane_real] using hx)]
      ring) (fun _ => rfl) (fun _ => rfl)
/-- The `d_n = 2` bridge for the exact exponential model. -/
theorem realWronskian_realExpSystem2_eq_complex_det (a b c : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b + c) => iteratedDeriv (r : ℕ)
      (Fin.addCases (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * Complex.exp w))
        (fun k w => w ^ (k : ℕ) * Complex.exp (2 * w)) s) 0) =
      ((realWronskian (a + b + c) (realExpSystem2 a b c) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian2 a b c Complex.exp (fun w => Complex.exp (2 * w)) exp
    (fun w => exp (2 * w)) isOpen_univ (Set.mem_univ 0) Complex.differentiable_exp.differentiableOn
    (by fun_prop) (fun x _ => Complex.exp_ofReal_im x)
    (fun x _ => by
      rw [show (2 : ℂ) * x = ((2 * x : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_im])
    Complex.exp_ofReal_re (fun x => by
      rw [show (2 : ℂ) * x = ((2 * x : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re])
/-- The `d_n = 1` bridge for the recentered Bernoulli curve. -/
theorem realWronskian_GhatC_eq_complex_det_dn1 (L : ℝ) (K : ℕ) {u_star : ℝ} (hu : 0 < u_star)
    (a b : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ))
        (fun j w => w ^ (j : ℕ) * (Complex.exp w * (1 + localPerturb1 L K u_star w))) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b (curveG1 L K u_star)) 0 : ℝ) : ℂ) := by
  simp_rw [← GhatC_eq_exp_mul]
  exact lb_det_eq_realWronskian1 a b _ _ (rc_isOpen_halfPlane L u_star) (by simpa using hu)
    (differentiableOn_GhatC L K u_star)
    (fun x hx => im_GhatC_ofReal L K hu (by simpa [← rc_halfPlane_real] using hx)) (fun _ => rfl)
/-- The `d_n = 1` bridge for the exact exponential model. -/
theorem realWronskian_realExpSystem1_eq_complex_det (a b : ℕ) :
    Matrix.det (Matrix.of fun r s : Fin (a + b) => iteratedDeriv (r : ℕ)
      (Fin.addCases (fun i w => w ^ (i : ℕ)) (fun j w => w ^ (j : ℕ) * Complex.exp w) s) 0) =
      ((realWronskian (a + b) (realSystem1 a b Real.exp) 0 : ℝ) : ℂ) :=
  lb_det_eq_realWronskian1 a b Complex.exp exp isOpen_univ (Set.mem_univ 0)
    Complex.differentiable_exp.differentiableOn (fun x _ => Complex.exp_ofReal_im x)
    Complex.exp_ofReal_re

/-! ### Exponents, Pólya ratios, and factored-Wronskian determinant lower bound -/

/-- `α`-exponent `a_k b_k + a_k c_k + b_k c_k` of the prefix-`k` shape. -/
def shapeF (a b k : ℕ) : ℕ :=
  min k a * min (k - a) b + min k a * (k - a - b) + min (k - a) b * (k - a - b)
/-- `β`-exponent `b_k + 2 c_k` of the prefix-`k` shape. -/
def shapeG (a b k : ℕ) : ℕ := min (k - a) b + 2 * (k - a - b)

private lemma shapeF_eq (a b k : ℕ) : shapeF a b k = a * (k - a) + b * (k - a - b) := by
  unfold shapeF; rcases le_or_gt k a with h | h
  · simp [show k - a = 0 by omega]
  · rw [min_eq_right h.le]; rcases le_or_gt (k - a) b with h' | h'
    · rw [min_eq_left h', show k - a - b = 0 by omega]; ring
    · rw [min_eq_right h'.le]; obtain ⟨e, he⟩ : ∃ e, k - a = b + e := ⟨k - a - b, by omega⟩
      rw [he, Nat.add_sub_cancel_left]; ring
private noncomputable def pratio (A : ℕ → ℝ) (k : ℕ) : ℝ := A (k + 1) * A (k - 1) / A k ^ 2
private lemma prod_pratio_pow (A : ℕ → ℝ) (N : ℕ) (hA : ∀ j ≤ N, A j ≠ 0) :
    ∏ k : Fin N, pratio A k ^ (N - (k : ℕ)) = A N / A 0 := by
  have h1 : ∀ M, (∀ j ≤ M + 1, A j ≠ 0) → ∏ k : Fin (M + 1), pratio A k = A (M + 1) / A M := by
    intro M; induction M with
    | zero =>
      intro h; have := h 0 (by omega); rw [Fin.prod_univ_one]
      simp only [pratio, Fin.val_zero, zero_add, Nat.zero_sub]; field_simp
    | succ M ih =>
      intro h; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih fun j hj => h j (by omega)]; have := h M (by omega); have := h (M + 1) (by omega)
      simp only [pratio, Nat.add_sub_cancel]; field_simp
  induction N with
  | zero => simp [div_self (hA 0 le_rfl)]
  | succ N ih =>
    rw [prod_congr rfl (fun (k : Fin (N + 1)) _ => show pratio A k ^ (N + 1 - (k : ℕ)) =
      pratio A k ^ (N - (k : ℕ)) * pratio A k by rw [← pow_succ]; congr 1; have := k.isLt; omega),
      prod_mul_distrib, h1 N hA, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    rw [ih fun j hj => hA j (by omega)]
    have := hA N (by omega); have := hA 0 (by omega); field_simp

/-- **Determinant lower bound from factored Wronskians.** -/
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
  let E : ℕ → ℝ := fun k => prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0
  have hEpos k (hk : k ≤ a + b + c) : 0 < E k := by
    simp only [E, prefixWronskian_realExpSystem2 a b c hk, realWronskian_realExpSystem2]; positivity
  have hWstpos w (hw : w ∈ Set.Icc ua ub) k (hk : k ≤ a + b + c) : 0 < Wst w k :=
    lt_of_lt_of_le (by have := hEpos k hk; positivity) (hratio w hw k hk).1
  have hpr_pos A (hA : ∀ j ≤ a + b + c, 0 < A j) (k : Fin (a + b + c)) : 0 < pratio A k := by
    have := k.2; have := hA (k.1 + 1) (by omega); have := hA (k.1 - 1) (by omega)
    have := hA k (by omega); simp only [pratio]; positivity
  have hrmono {x y : ℝ} {p q r : ℕ} (hy : 0 < y) (hxy : y ≤ x) (h : 2 * r ≤ p + q) :
      y ^ p * y ^ q / (y ^ r) ^ 2 ≤ x ^ p * x ^ q / (x ^ r) ^ 2 := by
    have key (z : ℝ) (hz : 0 < z) : z ^ p * z ^ q / (z ^ r) ^ 2 = z ^ (p + q - 2 * r) := by
      rw [← pow_add, ← pow_mul, mul_comm r 2, div_eq_mul_inv, ← pow_sub₀ _ hz.ne' h]
    rw [key y hy, key x (hy.trans_le hxy)]; exact pow_le_pow_left₀ hy.le hxy _
  let φ := realSystem2 a b c G1 G2; let wmin (k : Fin (a + b + c)) :=
    pratio (fun j => αlo ^ shapeF a b j) k * pratio (fun j => βlo ^ shapeG a b j) k *
      (1 / 9 * pratio E k)
  have hP := det_eval_ge_of_polya_ect φ hU hIcc (fun s => by
    change ContDiffOn ℝ ∞ (fun x => realSystem2 a b c G1 G2 s x) U; unfold realSystem2
    split_ifs <;> first
      | exact (contDiff_id.pow _).contDiffOn
      | exact (contDiff_id.pow _).contDiffOn.mul hG1
      | exact (contDiff_id.pow _).contDiffOn.mul hG2)
    (fun k hk _ x hx => by
      have := hfac x hx k hk; rw [prefixWronskian, dif_pos hk] at this; rw [this]
      have := hαlo.trans_le (hα x hx); have := hβlo.trans_le (hβ x hx)
      have := hWstpos x hx k hk; positivity)
    wmin (fun k => mul_nonneg (mul_nonneg (hpr_pos _ (fun _ _ => pow_pos hαlo _) k).le
      (hpr_pos _ (fun _ _ => pow_pos hβlo _) k).le) (by have := hpr_pos E hEpos k; positivity))
    (fun k x hx => by
      have hk := k.2; change wmin k ≤ pratio (fun j => prefixWronskian (a + b + c) φ j x) k
      have hmul (A B : ℕ → ℝ) : pratio (fun j => A j * B j) k = pratio A k * pratio B k := by
        unfold pratio; rw [div_mul_div_comm, ← mul_pow]; congr 1; ring
      rw [show pratio (fun j => prefixWronskian (a + b + c) φ j x) k =
        pratio (fun j => α x ^ shapeF a b j * β x ^ shapeG a b j * Wst x j) k by
          dsimp only [pratio, φ]; rw [hfac x hx (k.1 + 1) (by omega),
            hfac x hx (k.1 - 1) (by omega), hfac x hx k (by omega)], hmul, hmul]
      have hFc : 2 * shapeF a b k ≤ shapeF a b (k.1 + 1) + shapeF a b (k.1 - 1) := by
        rw [shapeF_eq, shapeF_eq, shapeF_eq]
        nlinarith [show 2 * (k.1 - a) ≤ k.1 + 1 - a + (k.1 - 1 - a) by omega,
          show 2 * (k.1 - a - b) ≤ k.1 + 1 - a - b + (k.1 - 1 - a - b) by omega]
      refine mul_le_mul (mul_le_mul (hrmono hαlo (hα x hx) hFc)
        (hrmono hβlo (hβ x hx) (by unfold shapeG; omega))
        (hpr_pos _ (fun _ _ => pow_pos hβlo _) k).le
        (hpr_pos _ (fun _ _ => pow_pos (hαlo.trans_le (hα x hx)) _) k).le) ?_
        (by have := hpr_pos E hEpos k; positivity)
        (mul_nonneg (hpr_pos _ (fun _ _ => pow_pos (hαlo.trans_le (hα x hx)) _) k).le
          (hpr_pos _ (fun _ _ => pow_pos (hβlo.trans_le (hβ x hx)) _) k).le)
      have := hEpos (k.1 + 1) (by omega); have := hEpos (k.1 - 1) (by omega)
      have := hEpos k (by omega); have := hWstpos x hx k (by omega)
      have := hWstpos x hx (k.1 + 1) (by omega); have := hWstpos x hx (k.1 - 1) (by omega)
      rw [show 1 / 9 * pratio E k = (1 / 2 * E (k.1 + 1)) * (1 / 2 * E (k.1 - 1)) /
        (3 / 2 * E k) ^ 2 by simp only [pratio]; field_simp; ring]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (hratio x hx (k.1 + 1) (by omega)).1 (hratio x hx (k.1 - 1) (by omega)).1
          (by positivity) (by positivity))
        (by positivity) (pow_le_pow_left₀ (by positivity) (hratio x hx k (by omega)).2 2))
    ts hts htsI
  have hEN : 1 ≤ E (a + b + c) := by
    have h1 n : (1 : ℝ) ≤ ((∏ i ∈ range n, i.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
    rw [show E (a + b + c) = realWronskian (a + b + c) (realExpSystem2 a b c) 0 by
      simp only [E, prefixWronskian, dif_pos le_rfl]; rfl, realWronskian_realExpSystem2,
      mul_zero, Real.exp_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (h1 a) (h1 b)) (h1 c)) (one_le_pow₀ (by norm_num))
  have hprod : (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * αlo ^ shapeF a b (a + b + c) *
      βlo ^ shapeG a b (a + b + c) ≤ ∏ k : Fin (a + b + c), wmin k ^ ((a + b + c) - k.1) := by
    simp only [wmin, mul_pow, prod_mul_distrib,
      prod_pratio_pow (fun j => αlo ^ shapeF a b j) (a + b + c) fun _ _ => by positivity,
      prod_pratio_pow (fun j => βlo ^ shapeG a b j) (a + b + c) fun _ _ => by positivity,
      prod_pratio_pow E (a + b + c) fun j hj => (hEpos j hj).ne', show E 0 = 1 by simp [E],
      show shapeF a b 0 = 0 by simp [shapeF], show shapeG a b 0 = 0 by simp [shapeG],
      pow_zero, div_one, prod_pow_eq_pow_sum]
    have h9 : (1 / 9 : ℝ) ^ ((a + b + c) ^ 2) ≤ (1 / 9 : ℝ) ^
        (∑ k : Fin (a + b + c), ((a + b + c) - k.1) : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((sum_le_sum (s := (univ : Finset (Fin (a + b + c))))
          fun k _ => Nat.sub_le (a + b + c) k).trans (by simp [sq]))
    calc _ = αlo ^ shapeF a b (a + b + c) * βlo ^ shapeG a b (a + b + c) *
          ((1 / 9 : ℝ) ^ ((a + b + c) ^ 2) * 1) := by ring
      _ ≤ _ := by gcongr
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hprod (prod_sub_nonneg_of_monotone hts)) (by positivity)).trans hP

/-! ### Numerical contradiction and unified Step D core -/

private lemma lw_numeric {m N F G : ℕ} {L Λ D Mmax δ dlo : ℝ}
    (hm : 100 ≤ m) (hN : N ≤ 3 * m + 3) (hN1 : 1 ≤ N) (hF : F ≤ N ^ 2) (hG : G ≤ 2 * N)
    (hL : (10 : ℝ) ^ 20 ≤ L) (hΛ1 : 1 ≤ Λ) (hΛL : Λ ≤ L) (hmL : (m : ℝ) ≤ Λ)
    (hdlo : exp (-4 * (m : ℝ) * Real.log L) ≤ dlo)
    (hMmax : Mmax = Λ ^ N * (4 * exp ((1 / 250 : ℝ) * Λ)))
    (hδ : δ = exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * Real.log L))
    (hlow : (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2) ^ F * exp (-(1 / 500 : ℝ) * Λ) ^ G *
        (1 / (5 * L)) ^ (N ^ 2) / (N : ℝ) ^ (N ^ 2) ≤ D)
    (hcram : dlo * |D| ≤ (N : ℝ) * ((N - 1).factorial : ℝ) * Mmax ^ (N - 1) * δ) : False := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  set ℓ := Real.log L; have hLe : exp ℓ = L := Real.exp_log hLpos
  have hep : ∀ k : ℕ, (5 / 2 : ℝ) ^ k ≤ exp k := fun k => by
    rw [show (k : ℝ) = k * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le k
  have h5 : 5 ≤ exp 2 := (by linarith [hep 2]); have h9 : 9 ≤ exp 3 := by linarith [hep 3]
  have hℓ10 : 10 ≤ ℓ := (Real.le_log_iff_exp_le hLpos).mpr <| by
    have := pow_le_pow_left₀ (Real.exp_pos 1).le
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).le 10
    rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
  have hNr3 : (N : ℝ) ≤ 3 * m + 3 := by exact_mod_cast hN
  have hmr : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast2 : ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; rfl
  have hNe : (N : ℝ) ≤ exp (ℓ + 2) := by
    rw [Real.exp_add, hLe]; nlinarith only [hNr3, hmr, hmL, hΛL, hLpos, h5]
  have hinv : ∀ (k : ℕ) {a b : ℝ}, 0 < b → b ≤ exp a → exp (-((k : ℝ) * a)) ≤ (1 / b) ^ k :=
    fun k {a b} hb h => by
      rw [show -((k : ℝ) * a) = (k : ℝ) * (-a) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le hb h) k
  have hA : exp (-(3 * (N : ℝ) ^ 2)) ≤ (1 / 9 : ℝ) ^ (N ^ 2) := by
    have h := hinv (N ^ 2) (by norm_num : (0 : ℝ) < 9) h9; rwa [hcast2, mul_comm] at h
  have hB : exp (-((N : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ F := by
    have hFr : (F : ℝ) ≤ (N : ℝ) ^ 2 := by rw [← hcast2]; exact_mod_cast hF
    exact (Real.exp_le_exp.mpr (show -((N : ℝ) ^ 2) ≤ -((F : ℝ) * 1) by linarith)).trans
      (hinv F (a := 1) (by norm_num) (by linarith [Real.add_one_le_exp 1]))
  have hC : exp (-(2 / 500 * Λ * N)) ≤ exp (-(1 / 500 : ℝ) * Λ) ^ G := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hGr : (G : ℝ) ≤ 2 * N := (by exact_mod_cast hG); nlinarith only [hGr, hΛ1]
  have hD : exp (-((ℓ + 2) * (N : ℝ) ^ 2)) ≤ (1 / (5 * L)) ^ (N ^ 2) := by
    have h := hinv (N ^ 2) (by positivity)
      (show 5 * L ≤ exp (ℓ + 2) by rw [Real.exp_add, hLe]; nlinarith only [h5, hLpos])
    rwa [hcast2, mul_comm] at h
  have hE : (N : ℝ) ^ (N ^ 2) ≤ exp ((ℓ + 2) * (N : ℝ) ^ 2) := by
    rw [show (ℓ + 2) * (N : ℝ) ^ 2 = (N ^ 2 : ℕ) * (ℓ + 2) by rw [hcast2]; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hNe _
  have hT : exp (-(3 * (N : ℝ) ^ 2) + -((N : ℝ) ^ 2) + -(2 / 500 * Λ * N) +
      -((ℓ + 2) * (N : ℝ) ^ 2) - (ℓ + 2) * (N : ℝ) ^ 2) ≤ D := by
    refine le_trans ?_ hlow; rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add]; gcongr
  have hfact : ((N - 1).factorial : ℝ) ≤ exp ((N : ℝ) * (ℓ + 2)) := by
    rw [Real.exp_nat_mul]; exact (by exact_mod_cast (Nat.factorial_le_pow (N - 1)).trans <|
      (Nat.pow_le_pow_left (Nat.sub_le N 1) _).trans (Nat.pow_le_pow_right (by omega)
        (Nat.sub_le N 1)) : ((N - 1).factorial : ℝ) ≤ (N : ℝ) ^ N).trans
          (pow_le_pow_left₀ (by positivity) hNe _)
  have hMnn : 0 ≤ Mmax := by rw [hMmax]; positivity
  have hMpow : Mmax ^ (N - 1) ≤ exp ((N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ)) := by
    have hMle : Mmax ≤ exp ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) := by
      rw [hMmax, Real.exp_add, Real.exp_add, Real.exp_nat_mul, hLe, mul_assoc]
      have h4 : (4 : ℝ) ≤ exp 2 := (by linarith only [h5]); gcongr
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ hMnn hMle _).trans
      (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le N 1))
  have hfin := Real.exp_le_exp.mp <| (show exp (-4 * (m : ℝ) * ℓ +
      (-(3 * (N : ℝ) ^ 2) + -((N : ℝ) ^ 2) + -(2 / 500 * Λ * N) +
        -((ℓ + 2) * (N : ℝ) ^ 2) - (ℓ + 2) * (N : ℝ) ^ 2)) ≤ dlo * |D| by
      rw [Real.exp_add, abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) hT)]
      exact mul_le_mul hdlo hT (Real.exp_pos _).le ((Real.exp_pos _).le.trans hdlo)).trans <|
    hcram.trans (show (N : ℝ) * ((N - 1).factorial : ℝ) * Mmax ^ (N - 1) * δ ≤
      exp ((ℓ + 2) + (N : ℝ) * (ℓ + 2) + (N : ℝ) * ((N : ℝ) * ℓ + 2 + 1 / 250 * Λ) +
        (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * ℓ)) by
      rw [hδ, Real.exp_add, Real.exp_add, Real.exp_add]; gcongr)
  have hN4m : (N : ℝ) ≤ 4 * m := by linarith only [hNr3, hmr]
  have hN2 : (N : ℝ) ^ 2 ≤ 10 * (m : ℝ) ^ 2 := by nlinarith only [hNr3, hmr]
  have hN2ℓ : (N : ℝ) ^ 2 * ℓ ≤ 10 * ((m : ℝ) ^ 2 * ℓ) := by nlinarith only [hN2, hℓ10]
  have hNΛ : (N : ℝ) * Λ ≤ 4 * ((m : ℝ) * Λ) := by nlinarith only [hN4m, hΛ1]
  have hm2ℓ : 10 * ((m : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 * ℓ := by nlinarith only [hℓ10, sq_nonneg (m : ℝ)]
  have hmℓ : 100 * ((m : ℝ) * ℓ) ≤ (m : ℝ) ^ 2 * ℓ := by
    nlinarith only [hmr, show (0 : ℝ) ≤ m * ℓ by positivity]
  nlinarith only [hfin, hN4m, hN2, hN2ℓ, hNΛ, hm2ℓ, hmℓ, hmr, hℓ10, hΛ1]
private lemma false_of_local_wronskian_ratio_core {L : ℝ} {K m a b c : ℕ} {u0 M m0 : ℝ}
    [NeZero (a + b + c)] (hm : 100 ≤ m) (hN : a + b + c ≤ 3 * m + 3) (hN1 : 1 ≤ a + b + c)
    (hu0 : 0 < u0) (hu0_le : u0 ≤ 1 / 100) (hM : 1 < M) (hL : (10 : ℝ) ^ 20 ≤ L)
    (hΛL2 : (10 : ℝ) ^ 20 * Real.log L ≤ L / m0) (hmΛ : (m : ℝ) ≤ L / m0) (hMm0 : M ≤ m0)
    (hm0L : m0 ≤ L) (ws : Fin (a + b + c) → ℝ) (hws_mono : StrictMono ws)
    (hws_gap : ∀ i j, i < j → L / (5 * M ^ 2) ≤ ws j - ws i)
    (hws_abs : ∀ r, |ws r| ≤ (1 / 1000 : ℝ) * (L / m0))
    (hI : ∀ w ∈ Set.Icc (ws 0) (ws ⟨a + b + c - 1, by omega⟩), 0 < recenterU L u0 w ∧
      1 / 2 ≤ recenterAlpha L u0 w ∧ exp (-(1 / 500 : ℝ) * (L / m0)) ≤ recenterBeta L u0 w)
    (hG1 : ∀ r, |curveG1 L K u0 (ws r)| ≤ 4 * exp ((1 / 500 : ℝ) * (L / m0)))
    (hG2 : 0 < c → ∀ r, |curveG2 L K u0 (ws r)| ≤ 4 * exp ((1 / 250 : ℝ) * (L / m0)))
    (hW : ∀ w ∈ Set.Icc (ws 0) (ws ⟨a + b + c - 1, by omega⟩), ∀ k ≤ a + b + c, 1 ≤ k →
      let W := realWronskian (min k a + min (k - a) b + (k - a - b))
        (realSystem2 (min k a) (min (k - a) b) (k - a - b)
          (curveG1 L K (recenterU L u0 w)) (curveG2 L K (recenterU L u0 w))) 0
      let E := prefixWronskian (a + b + c) (realExpSystem2 a b c) k 0
      1 / 2 * E ≤ W ∧ W ≤ 3 / 2 * E)
    (d : Fin (a + b + c) → ℝ) (hd_lo : ∃ s0, exp (-4 * (m : ℝ) * Real.log L) ≤ |d s0|)
    (hd_res : ∀ r, |∑ s, realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0) s (ws r) * d s| ≤
      exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * Real.log L)) : False := by
  let Λ : ℝ := L / m0; let N : ℕ := a + b + c
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hΛ1 : 1 ≤ Λ := le_trans (by
    have := (Real.le_log_iff_exp_le hLpos).2 (by linarith [Real.exp_one_lt_d9]); nlinarith) hΛL2
  have hΛL : Λ ≤ L := div_le_self hLpos.le (by linarith)
  have hlam0_pos : 0 < deriv (gReal L) u0 := lt_trans hLpos (lt_deriv_gReal L hu0 (by linarith))
  have htsI : ∀ r : Fin N, ws r ∈ Set.Icc (ws 0) (ws ⟨N - 1, by omega⟩) := fun r =>
    ⟨hws_mono.monotone (Fin.zero_le r),
      hws_mono.monotone (Fin.le_def.mpr (by have := r.isLt; simp; omega))⟩
  let Wst : ℝ → ℕ → ℝ := fun w k =>
    realWronskian (min k a + min (k - a) b + (k - a - b))
      (realSystem2 (min k a) (min (k - a) b) (k - a - b)
        (curveG1 L K (recenterU L u0 w)) (curveG2 L K (recenterU L u0 w))) 0
  have hdet_lo := det_ge_of_wronskian_factor (a := a) (b := b) (c := c) (curveG1 L K u0)
    (curveG2 L K u0) (isOpen_lt continuous_const (by fun_prop)) (contDiffOn_curveG1 L K u0)
    (contDiffOn_curveG2 L K u0) (fun w hw => (hI w hw).1) (recenterAlpha L u0) (recenterBeta L u0)
    Wst (αlo := 1 / 2) (βlo := exp (-(1 / 500 : ℝ) * Λ)) (by norm_num) (Real.exp_pos _)
    (fun w hw => (hI w hw).2.1) (fun w hw => (hI w hw).2.2) (fun w hw k hk => by
      rw [prefixWronskian_realSystem2 _ _ _ _ _ hk]
      have hlam : 0 < deriv (gReal L) (recenterU L u0 w) := by
        have ha := (hI w hw).2.1; unfold recenterAlpha at ha
        rw [le_div_iff₀ hlam0_pos] at ha; linarith
      exact realWronskian_realSystem2_recenter L K hu0 hlam0_pos (hI w hw).1 hlam _ _ _)
    (fun w hw k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hW0 : Wst w 0 = 1 := by
          dsimp [Wst]
          rw [← realWronskian_cast (by omega : 0 = min 0 a + min (0 - a) b + (0 - a - b))]; simp
        rw [prefixWronskian_zero, hW0]; norm_num
      · exact hW w hw k hk hk1)
    ws hws_mono.monotone htsI
  have hV_lo : (1 / (5 * L)) ^ (N ^ 2) ≤
      ∏ i : Fin N, ∏ j ∈ univ.filter (i < ·), (ws j - ws i) := by
    have hγ1 : (1 / (5 * L) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hM2 : M ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) (hMm0.trans hm0L) 2
    calc (1 / (5 * L)) ^ (N ^ 2) = ∏ _ : Fin N, (1 / (5 * L)) ^ N := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, sq]
      _ ≤ _ := prod_le_prod (fun _ _ => by positivity) fun i _ =>
          (pow_le_pow_of_le_one (by positivity) hγ1 ((card_filter_le _ _).trans
            (by simp [N]))).trans <| (prod_const _).symm.trans_le <|
              prod_le_prod (fun _ _ => by positivity) fun j hj =>
                le_trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
                  (hws_gap i j (mem_filter.mp hj).2)
  have hfact_le : ∏ k : Fin N, ((k : ℕ).factorial : ℝ) ≤ (N : ℝ) ^ (N ^ 2) :=
    (prod_le_prod (g := fun _ => (N : ℝ) ^ N) (fun _ _ => by positivity) fun k _ => by
      have hk := k.2; exact_mod_cast (Nat.factorial_le_pow k).trans <|
        (Nat.pow_le_pow_left hk.le k).trans (Nat.pow_le_pow_right (by omega) hk.le)).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, sq])
  have hlow : (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF a b N *
      exp (-(1 / 500 : ℝ) * Λ) ^ shapeG a b N * (1 / (5 * L)) ^ (N ^ 2) / (N : ℝ) ^ (N ^ 2) ≤
      (of fun r s : Fin N => realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0) s (ws r)).det := by
    have hcoef0 : 0 ≤ (1 / 9 : ℝ) ^ (N ^ 2) * (1 / 2 : ℝ) ^ shapeF a b N *
        exp (-(1 / 500 : ℝ) * Λ) ^ shapeG a b N := by positivity
    exact (div_le_div₀ (mul_nonneg hcoef0 (prod_sub_nonneg_of_monotone hws_mono.monotone))
      (mul_le_mul_of_nonneg_left hV_lo hcoef0) (by positivity) hfact_le).trans hdet_lo
  obtain ⟨s0, hs0⟩ := hd_lo; have hcram := cramer_mul_det_le
    (of fun r s : Fin N => realSystem2 a b c (curveG1 L K u0) (curveG2 L K u0) s (ws r)) d
    (M_max := Λ ^ N * (4 * exp ((1 / 250 : ℝ) * Λ)))
    (δ := exp (-50 * (m : ℝ) * Λ - 50 * (m : ℝ) ^ 2 * Real.log L))
    (by positivity) (Real.exp_pos _).le (fun r s => by
      have hs := s.2; have hx : |ws r| ≤ Λ := (hws_abs r).trans (by nlinarith)
      have hpow e (he : e ≤ N) : |ws r| ^ e ≤ Λ ^ N :=
        (pow_le_pow_left₀ (abs_nonneg _) hx e).trans (pow_le_pow_right₀ hΛ1 he)
      have hB : 1 ≤ 4 * exp ((1 / 250 : ℝ) * Λ) := by
        have := Real.one_le_exp (show (0 : ℝ) ≤ (1 / 250 : ℝ) * Λ by positivity); linarith
      simp only [of_apply, realSystem2]; split_ifs with h1 h2
      · rw [abs_pow]; exact (hpow _ hs.le).trans (le_mul_of_one_le_right (by positivity) hB)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (hpow _ (by omega)) ((hG1 r).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by norm_num))) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (hpow _ (by omega)) (hG2 (by omega) r) (abs_nonneg _) (by positivity))
    (fun r => by simpa using hd_res r) s0
  exact lw_numeric (N := N) (F := shapeF a b N) (G := shapeG a b N) hm hN hN1 (by
    rw [shapeF_eq, sq]; nlinarith [Nat.sub_le N a, show N - a - b ≤ N by omega,
      show a + b ≤ N by omega]) (by unfold shapeG; omega) hL hΛ1 hΛL hmΛ hs0 rfl rfl hlow hcram

/-! ### Step D Pólya-ECT + Cramer contradiction theorems (`dn = 2` and `dn = 1`) -/

/-- **Complete Step D contradiction (`dn = 2`).** -/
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
      Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * Real.log L)) : False :=
  false_of_local_wronskian_ratio_core (a := m + 2) (b := m + 1) (c := m)
    hm (by omega) (by omega) hu0 hu0_le hM hL hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
    (fun w hw => ⟨hu_pos w hw, hα_lo w hw, hβ_lo w hw⟩) hG1 (fun _ => hG2)
    (fun w hw k hk hk1 => by
      dsimp only; rw [prefixWronskian_realExpSystem2 _ _ _ hk]; exact hW_ratio w hw k hk hk1)
    d hd_lo hd_res

/-- **Complete Step D contradiction (`dn = 1`).** -/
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
      Real.exp (-50 * (m : ℝ) * (L / m0) - 50 * (m : ℝ) ^ 2 * Real.log L)) : False :=
  false_of_local_wronskian_ratio_core (a := m + 1) (b := m) (c := 0)
    hm (by omega) (by omega) hu0 hu0_le hM hL hΛL2 hmΛ hMm0 hm0L ws hws_mono hws_gap hws_abs
    (fun w hw => ⟨hu_pos w hw, hα_lo w hw, hβ_lo w hw⟩) hG1 (fun h => by omega)
    (fun w hw k hk hk1 => by
      dsimp only; rw [prefixWronskian_realExpSystem2 _ _ _ hk,
        show min (k - (m + 1)) m = k - (m + 1) by omega, show k - (m + 1) - m = 0 by omega,
        ← realSystem1_eq_realSystem2_zero, show realExpSystem2 (min k (m + 1)) (k - (m + 1)) 0 =
          realSystem1 (min k (m + 1)) (k - (m + 1)) exp from
            (realSystem1_eq_realSystem2_zero ..).symm]
      exact hW_ratio w hw k hk hk1)
    d hd_lo (fun r => by simpa [← realSystem1_eq_realSystem2_zero] using hd_res r)

end SingmastersConjecture.Outer.SqrtLogBound
