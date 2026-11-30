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

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# All-Order Exterior-MMP Hermite–Padé Wronskian Stability

This module formalizes Hermite's Type-I approximation matrix `M(w)` and its Mahler–Laplace
dual polynomial matrix `N(z)` purely algebraically over `Polynomial ℂ`, proves the Master
Contour Identity, the repaired finite-difference Laurent coefficient bounds, the zero-free
exterior and ratio bounds, and the Exterior-MMP Wronskian stability theorems for both `d_n = 2`
(`wronskian_stability_dn2`) and `d_n = 1` (`wronskian_stability_dn1`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Topology
open scoped BigOperators Matrix Polynomial Real

namespace SingmastersConjecture.Outer.SqrtLogBound

/-! ## Section 1: Complex Wronskians and Hermite–Padé Systems -/

/-- Complex Wronskian `W_n(f)(w) = det ((d^r / dw^r) f_s (w))_{0 ≤ r, s < n}`. -/
noncomputable def complexWronskian (n : ℕ) (f : Fin n → ℂ → ℂ) (w : ℂ) : ℂ :=
  Matrix.det (fun r s : Fin n => iteratedDeriv (r : ℕ) (f s) w)

/-- Confluent Hermite–Padé function system for `d_n = 1`:
`{1, w, ..., w^(m0-1), G1, w G1, ..., w^(m1-1) G1}`. -/
def hpSystem1 (m0 m1 : ℕ) (G1 : ℂ → ℂ) : Fin (m0 + m1) → ℂ → ℂ :=
  Fin.addCases (fun i w => w ^ (i : ℕ)) (fun i w => w ^ (i : ℕ) * G1 w)

/-- Confluent Hermite–Padé function system for `d_n = 2`:
`{1, w, ..., w^(m0-1), G1, w G1, ..., w^(m1-1) G1, G2, w G2, ..., w^(m2-1) G2}`. -/
def hpSystem2 (m0 m1 m2 : ℕ) (G1 G2 : ℂ → ℂ) : Fin (m0 + m1 + m2) → ℂ → ℂ :=
  Fin.addCases (hpSystem1 m0 m1 G1) (fun i w => w ^ (i : ℕ) * G2 w)

/-! ## Section 2: Algebraic Type-I Hermite Matrix and Mahler–Laplace Dual -/

/-- Truncated negative-binomial Taylor series of `(δ + τ)^(-m)` up to order `< N`. -/
noncomputable def hermiteInvSer (δ : ℂ) (m N : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range N,
    Polynomial.C ((-1 : ℂ) ^ r * (((m - 1 + r).choose r : ℕ) : ℂ) * δ⁻¹ ^ (m + r)) *
      Polynomial.X ^ r

/-- Product of `hermiteInvSer` over `c ≠ b`, giving `∏_{c ≠ b} (b - c + τ)^(-n_c)` mod `τ^(n_b)`. -/
noncomputable def hermiteSeries {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) :
    Polynomial ℂ :=
  ∏ c ∈ Finset.univ.erase b, hermiteInvSer ((b : ℂ) - (c : ℂ)) (n c) (n b)

/-- Type-I Hermite–Padé polynomial `Q_b(w)` of degree `≤ n_b - 1`. -/
noncomputable def hermiteQ {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n b),
    Polynomial.C ((hermiteSeries n b).coeff (n b - 1 - k) / (k.factorial : ℂ)) *
      Polynomial.X ^ k

/-- `(a, j)` entry `Q_j^{(a)}(w)` of the `(d + 1) × (d + 1)` Hermite Type-I matrix `M(w)`. -/
noncomputable def hermiteM {d : ℕ} (m : Fin (d + 1) → ℕ) (a j : Fin (d + 1)) :
    Polynomial ℂ :=
  hermiteQ (fun c => m c + if c = a then 1 else 0) j

/-- Auxiliary polynomial `Π_a(ζ) = (ζ - a)^(m_a - 1) * ∏_{c ≠ a} (ζ - c)^(m_c)`. -/
noncomputable def piPoly {d : ℕ} (m : Fin (d + 1) → ℕ) (a : Fin (d + 1)) : Polynomial ℂ :=
  ∏ c : Fin (d + 1), (Polynomial.X - Polynomial.C (c : ℂ)) ^ (m c - if c = a then 1 else 0)

/-- `(j, a)` entry `N_{j, a}(z)` of the Mahler–Laplace dual polynomial matrix `N(z)`. -/
noncomputable def mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) :
    Polynomial ℂ :=
  let Mtot : ℕ := ∑ c, m c
  Polynomial.C (m a : ℂ) * ∑ r ∈ Finset.range Mtot,
    Polynomial.C ((r.factorial : ℂ) *
      ((piPoly m a).comp (Polynomial.X + Polynomial.C (j : ℂ))).coeff r) *
      Polynomial.X ^ (Mtot - 1 - r)

/-- Truncated exponential polynomial `∑_{k < M} (j * X)^k / k!`. -/
noncomputable def expTrunc (M j : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range M, Polynomial.C ((j : ℂ) ^ k / (k.factorial : ℂ)) * Polynomial.X ^ k

private lemma coeff_hermiteInvSer {δ : ℂ} {m N r : ℕ} (hr : r < N) :
    (hermiteInvSer δ m N).coeff r =
      (-1 : ℂ) ^ r * (((m - 1 + r).choose r : ℕ) : ℂ) * δ⁻¹ ^ (m + r) := by
  simp only [hermiteInvSer, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hr)]

private lemma coeff_hermiteInvSer_mul_add_pow_one {δ : ℂ} (hδ : δ ≠ 0) {m N r : ℕ}
    (hm : 1 ≤ m) (hr : r < N) :
    (hermiteInvSer δ (m + 1) N * (Polynomial.C δ + Polynomial.X)).coeff r =
      (hermiteInvSer δ m N).coeff r := by
  rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
  rcases r with _ | r
  · rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_hermiteInvSer hr, coeff_hermiteInvSer hr]
    simp [pow_succ, hδ]
  · rw [Polynomial.coeff_mul_X]
    have hr1 : r < N := Nat.lt_of_succ_lt hr
    rw [coeff_hermiteInvSer hr, coeff_hermiteInvSer hr1, coeff_hermiteInvSer hr]
    have hch : ((m + r + 1).choose (r + 1) : ℂ) =
        ((m - 1 + (r + 1)).choose (r + 1) : ℕ) + ((m + r).choose r : ℕ) := by
      rw [show m - 1 + (r + 1) = m + r by omega]
      norm_cast
      rw [Nat.choose_succ_succ', add_comm]
    have hpow : δ⁻¹ ^ (m + 1 + (r + 1)) * δ = δ⁻¹ ^ (m + (r + 1)) := by
      have hexp : m + 1 + (r + 1) = (m + (r + 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
    have hm' : m + (r + 1) = m + 1 + r := by omega
    rw [show m + 1 - 1 + (r + 1) = m + r + 1 by omega,
      show m + 1 - 1 + r = m + r by omega, ← hm',
      mul_assoc ((-1 : ℂ) ^ (r + 1) * ↑((m + r + 1).choose (r + 1))), hpow]
    rw [show (-1 : ℂ) ^ (r + 1) * ↑((m + r + 1).choose (r + 1)) * δ⁻¹ ^ (m + (r + 1)) +
        (-1 : ℂ) ^ r * ↑((m + r).choose r) * δ⁻¹ ^ (m + (r + 1)) =
        (-1 : ℂ) ^ (r + 1) * (↑((m + r + 1).choose (r + 1)) - ↑((m + r).choose r)) *
          δ⁻¹ ^ (m + (r + 1)) by rw [pow_succ]; ring]
    rw [hch]
    ring

private lemma coeff_mul_eq_of_coeff_eq {N : ℕ} {f₁ f₂ g : Polynomial ℂ}
    (hf : ∀ r < N, f₁.coeff r = f₂.coeff r) {r : ℕ} (hr : r < N) :
    (f₁ * g).coeff r = (f₂ * g).coeff r := by
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij' : ij.1 + ij.2 = r := Finset.mem_antidiagonal.mp hij
  have hi : ij.1 < N := by omega
  rw [hf ij.1 hi]

private lemma coeff_mul_eq_of_coeff_eq_right {N : ℕ} {f g₁ g₂ : Polynomial ℂ}
    (hg : ∀ r < N, g₁.coeff r = g₂.coeff r) {r : ℕ} (hr : r < N) :
    (f * g₁).coeff r = (f * g₂).coeff r := by
  rw [mul_comm f g₁, mul_comm f g₂]
  exact coeff_mul_eq_of_coeff_eq hg hr

private lemma coeff_hermiteInvSer_mul_pow {δ : ℂ} (hδ : δ ≠ 0) {m N : ℕ} (hm : 1 ≤ m) :
    ∀ {r : ℕ}, r < N →
      (hermiteInvSer δ m N * (Polynomial.C δ + Polynomial.X) ^ m).coeff r =
        if r = 0 then 1 else 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro r hr
    rw [pow_one, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    rcases r with _ | r
    · rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_hermiteInvSer hr]
      simp [hδ]
    · rw [Polynomial.coeff_mul_X]
      have hr1 : r < N := Nat.lt_of_succ_lt hr
      rw [coeff_hermiteInvSer hr, coeff_hermiteInvSer hr1, if_neg (by omega)]
      simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega, pow_succ]
      rw [show (-1 : ℂ) ^ r * -1 * (δ⁻¹ ^ (1 + r) * δ⁻¹) * δ =
          -((-1 : ℂ) ^ r * δ⁻¹ ^ (1 + r) * (δ⁻¹ * δ)) by ring, inv_mul_cancel₀ hδ]
      ring
  | succ m hm ih =>
    intro r hr
    have hstep : ∀ s < N, (hermiteInvSer δ (m + 1) N * (Polynomial.C δ + Polynomial.X)).coeff s =
        (hermiteInvSer δ m N).coeff s :=
      fun s hs => coeff_hermiteInvSer_mul_add_pow_one hδ hm hs
    have hmul : ((hermiteInvSer δ (m + 1) N * (Polynomial.C δ + Polynomial.X)) *
        (Polynomial.C δ + Polynomial.X) ^ m).coeff r =
        (hermiteInvSer δ m N * (Polynomial.C δ + Polynomial.X) ^ m).coeff r :=
      coeff_mul_eq_of_coeff_eq hstep hr
    rw [pow_succ', ← mul_assoc, hmul, ih hr]

private lemma coeff_finset_prod_eq_one {ι : Type*} (s : Finset ι) (N : ℕ)
    (f g : ι → Polynomial ℂ)
    (hfg : ∀ c ∈ s, ∀ r < N, (f c * g c).coeff r = if r = 0 then 1 else 0) :
    ∀ r < N, ((∏ c ∈ s, f c) * (∏ c ∈ s, g c)).coeff r = if r = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _
    rcases r with _ | r <;> simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : ∀ r < N, (f a * g a).coeff r = if r = 0 then 1 else 0 :=
      hfg a (Finset.mem_insert_self a s)
    have hs' : ∀ r < N, ((∏ c ∈ s, f c) * ∏ c ∈ s, g c).coeff r = if r = 0 then 1 else 0 :=
      ih (fun c hc => hfg c (Finset.mem_insert_of_mem hc))
    have hre : (f a * ∏ c ∈ s, f c) * (g a * ∏ c ∈ s, g c) =
        (f a * g a) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c) := by ring
    rw [hre]
    have h1 : ∀ t < N, ((f a * g a) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c)).coeff t =
        ((1 : Polynomial ℂ) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c)).coeff t := by
      intro t ht
      refine coeff_mul_eq_of_coeff_eq (fun u hu => ?_) ht
      rw [ha' u hu]
      rcases u with _ | u <;> simp [Polynomial.coeff_one]
    rw [h1 r hr, one_mul, hs' r hr]

private lemma coeff_hermiteSeries_mul_prod {d : ℕ} {n : Fin (d + 1) → ℕ}
    (hn : ∀ c, 1 ≤ n c) (b : Fin (d + 1)) {r : ℕ} (hr : r < n b) :
    (hermiteSeries n b *
      ∏ c ∈ Finset.univ.erase b,
        (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c).coeff r =
      if r = 0 then 1 else 0 := by
  refine coeff_finset_prod_eq_one (Finset.univ.erase b) (n b)
    (fun c => hermiteInvSer ((b : ℂ) - (c : ℂ)) (n c) (n b))
    (fun c => (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c) ?_ r hr
  intro c hc s hs
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hδ : (b : ℂ) - (c : ℂ) ≠ 0 := by
    intro heq
    apply hcb
    ext
    have hcast : ((c : ℕ) : ℂ) = ((b : ℕ) : ℂ) := (sub_eq_zero.mp heq).symm
    exact Nat.cast_injective hcast
  exact coeff_hermiteInvSer_mul_pow hδ (hn c) hs

private lemma natDegree_hermiteQ_lt {d : ℕ} (n : Fin (d + 1) → ℕ) (hn : ∀ c, 1 ≤ n c)
    (b : Fin (d + 1)) : (hermiteQ n b).natDegree < n b := by
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hn b, fun k hk => ?_⟩
  have hk' : k < n b := Finset.mem_range.mp hk
  calc
    (Polynomial.C ((hermiteSeries n b).coeff (n b - 1 - k) / (k.factorial : ℂ)) *
        Polynomial.X ^ k).natDegree
      ≤ (Polynomial.X ^ k : Polynomial ℂ).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ = k := Polynomial.natDegree_X_pow k
    _ < n b := hk'

private lemma coeff_hermiteQ {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) {k : ℕ}
    (hk : k < n b) :
    (hermiteQ n b).coeff k = (hermiteSeries n b).coeff (n b - 1 - k) / (k.factorial : ℂ) := by
  simp only [hermiteQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)]

private lemma coeff_hermiteQ_ge {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) {k : ℕ}
    (hk : n b ≤ k) : (hermiteQ n b).coeff k = 0 := by
  simp only [hermiteQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_neg (by simp; omega)]

private lemma coeff_expTrunc {M j k : ℕ} (hk : k < M) :
    (expTrunc M j).coeff k = (j : ℂ) ^ k / (k.factorial : ℂ) := by
  simp only [expTrunc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)]

private lemma X_pow_dvd_of_coeff_zero {N : ℕ} {f : Polynomial ℂ}
    (hf : ∀ r < N, f.coeff r = 0) : Polynomial.X ^ N ∣ f := by
  rw [Polynomial.X_pow_dvd_iff]
  exact hf

private lemma linear_sub_C_pow_coprime {a b : ℂ} (hab : a ≠ b) (na nb : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C a) ^ na) ((Polynomial.X - Polynomial.C b) ^ nb) := by
  have h1 : IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc
      Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
        = Polynomial.C ((b - a)⁻¹ * (b - a)) := by
          simp only [map_mul, map_sub]
          ring
      _ = 1 := by simp [inv_mul_cancel₀ hba]
  exact h1.pow

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℂ) (H : Polynomial ℂ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsCoprime (f x) (f y))
    (hdvd : ∀ x ∈ s, f x ∣ H) : (∏ x ∈ s, f x) ∣ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_prod : IsCoprime (f a) (∏ x ∈ s, f x) := by
      refine IsCoprime.prod_right fun x hx => ?_
      exact hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
        (fun hax => ha (hax ▸ hx))
    exact hcop_prod.mul_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

private lemma coeff_comp_X_sub_C_lead (A : Polynomial ℂ) (b : ℂ) {m : ℕ} (hm : A.natDegree ≤ m) :
    (A.comp (Polynomial.X - Polynomial.C b)).coeff m = A.coeff m := by
  have h1 : A = ∑ r ∈ Finset.range (m + 1), Polynomial.C (A.coeff r) * Polynomial.X ^ r := by
    ext r
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hr : r ∈ Finset.range (m + 1)
    · rw [if_pos hr]
    · rw [if_neg hr]
      rw [Finset.mem_range, not_lt] at hr
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm hr)
  conv_lhs => rw [h1]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single m]
  · have hmon : ((Polynomial.X - Polynomial.C b) ^ m).Monic :=
      (Polynomial.monic_X_sub_C b).pow m
    have hdeg : ((Polynomial.X - Polynomial.C b) ^ m).natDegree = m := by
      rw [(Polynomial.monic_X_sub_C b).natDegree_pow m, Polynomial.natDegree_X_sub_C, mul_one]
    have hlead : ((Polynomial.X - Polynomial.C b) ^ m).coeff m = 1 := by
      nth_rw 2 [← hdeg]
      exact hmon.leadingCoeff
    rw [hlead, mul_one]
  · intro r hr hrne
    have hrlt : r < m := by
      rw [Finset.mem_range] at hr
      omega
    have hdeg : ((Polynomial.X - Polynomial.C b) ^ r).natDegree < m := by
      rw [(Polynomial.monic_X_sub_C b).natDegree_pow r, Polynomial.natDegree_X_sub_C, mul_one]
      exact hrlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · intro hm'
    simp at hm'

private lemma coeff_mul_top {f g : Polynomial ℂ} {p q : ℕ}
    (hf : f.natDegree ≤ p) (hg : g.natDegree ≤ q) :
    (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (p, q)]
  · intro ij hij hijne
    have hij' : ij.1 + ij.2 = p + q := Finset.mem_antidiagonal.mp hij
    by_cases h1 : p < ij.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
    · have h2 : q < ij.2 := by
        by_contra hle
        exact hijne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
  · intro h
    simp at h

private lemma hermiteQ_expTrunc_sum_coeff {d : ℕ} (n : Fin (d + 1) → ℕ) (hn : ∀ c, 1 ≤ n c)
    {k : ℕ} (hk : k < ∑ c, n c) :
    (∑ b : Fin (d + 1), hermiteQ n b * expTrunc (∑ c, n c) (b : ℕ)).coeff k =
      if k = (∑ c, n c) - 1 then (((∑ c, n c) - 1).factorial : ℂ)⁻¹ else 0 := by
  set N : ℕ := ∑ c, n c
  set P : Polynomial ℂ := Polynomial.X ^ k
  let A : Fin (d + 1) → Polynomial ℂ := fun b =>
    ∑ r ∈ Finset.range (n b),
      Polynomial.C (((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) *
        hermiteSeries n b).coeff r) * Polynomial.X ^ r
  let As : Fin (d + 1) → Polynomial ℂ := fun b =>
    (A b).comp (Polynomial.X - Polynomial.C (b : ℂ))
  let prodOther : Fin (d + 1) → Polynomial ℂ := fun b =>
    ∏ c ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (c : ℂ)) ^ n c
  let D : Polynomial ℂ := ∏ c : Fin (d + 1), (Polynomial.X - Polynomial.C (c : ℂ)) ^ n c
  let H : Polynomial ℂ := P - ∑ b : Fin (d + 1), As b * prodOther b
  have hNpos : 1 ≤ N :=
    (hn 0).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  have hA_deg : ∀ b, (A b).natDegree ≤ n b - 1 := by
    intro b
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have hr' := Finset.mem_range.mp hr
    omega
  have hAs_deg : ∀ b, (As b).natDegree ≤ n b - 1 := by
    intro b
    calc
      (As b).natDegree ≤ (A b).natDegree * (Polynomial.X - Polynomial.C (b : ℂ)).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ (n b - 1) * 1 := by
        gcongr
        · exact hA_deg b
        · exact (Polynomial.natDegree_X_sub_C (b : ℂ)).le
      _ = n b - 1 := mul_one _
  have hprod_monic : ∀ b, (prodOther b).Monic := fun b =>
    Polynomial.monic_prod_of_monic _ _ fun (c : Fin (d + 1)) _ =>
      (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c)
  have hprod_deg : ∀ b, (prodOther b).natDegree = N - n b := by
    intro b
    have hsub : n b ≤ N :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun (c : Fin (d + 1)) _ =>
      (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c))]
    simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, mul_one]
    have := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) n (Finset.mem_univ b)
    omega
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun (c : Fin (d + 1)) _ =>
      (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c)
  have hD_deg : D.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun (c : Fin (d + 1)) _ =>
      (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c))]
    simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, mul_one]
    rfl
  have hdvd : ∀ b : Fin (d + 1), (Polynomial.X - Polynomial.C (b : ℂ)) ^ n b ∣ H := by
    intro b
    suffices Polynomial.X ^ n b ∣ H.comp (Polynomial.X + Polynomial.C (b : ℂ)) by
      rcases this with ⟨q, hq⟩
      refine ⟨q.comp (Polynomial.X - Polynomial.C (b : ℂ)), ?_⟩
      have hq' := congr_arg (fun p => p.comp (Polynomial.X - Polynomial.C (b : ℂ))) hq
      simp only [Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X,
        Polynomial.mul_comp, Polynomial.X_pow_comp] at hq'
      exact hq'
    refine X_pow_dvd_of_coeff_zero fun r hr => ?_
    have hHcomp : H.comp (Polynomial.X + Polynomial.C (b : ℂ)) =
        P.comp (Polynomial.X + Polynomial.C (b : ℂ)) -
          ∑ b' : Fin (d + 1),
            (As b').comp (Polynomial.X + Polynomial.C (b : ℂ)) *
              (prodOther b').comp (Polynomial.X + Polynomial.C (b : ℂ)) := by
      simp only [H, Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp]
    rw [hHcomp, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have hterm_ne : ∀ b' ∈ (Finset.univ : Finset (Fin (d + 1))), b' ≠ b →
        ((As b').comp (Polynomial.X + Polynomial.C (b : ℂ)) *
          (prodOther b').comp (Polynomial.X + Polynomial.C (b : ℂ))).coeff r = 0 := by
      intro b' _ hb'
      have hbmem : b ∈ Finset.univ.erase b' := Finset.mem_erase.mpr ⟨hb'.symm, Finset.mem_univ b⟩
      have hdvd_b : (Polynomial.X - Polynomial.C (b : ℂ)) ^ n b ∣ prodOther b' :=
        Finset.dvd_prod_of_mem _ hbmem
      have hdvd_X :
          Polynomial.X ^ n b ∣ (prodOther b').comp (Polynomial.X + Polynomial.C (b : ℂ)) := by
        rcases hdvd_b with ⟨q, hq⟩
        refine ⟨q.comp (Polynomial.X + Polynomial.C (b : ℂ)), ?_⟩
        rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      have hdvd_mul : Polynomial.X ^ n b ∣
          (As b').comp (Polynomial.X + Polynomial.C (b : ℂ)) *
            (prodOther b').comp (Polynomial.X + Polynomial.C (b : ℂ)) :=
        dvd_mul_of_dvd_right hdvd_X _
      exact (Polynomial.X_pow_dvd_iff.mp hdvd_mul) r hr
    rw [Finset.sum_eq_single b hterm_ne (by simp)]
    have hAsb : (As b).comp (Polynomial.X + Polynomial.C (b : ℂ)) = A b := by
      simp [As, Polynomial.comp_assoc]
    have hprodb : (prodOther b).comp (Polynomial.X + Polynomial.C (b : ℂ)) =
        ∏ c ∈ Finset.univ.erase b, (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c := by
      simp only [prodOther, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [sub_eq_add_neg, map_add, map_neg]
      ring
    rw [hAsb, hprodb]
    have hA_coeff : ∀ s < n b, (A b).coeff s =
        ((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) * hermiteSeries n b).coeff s := by
      intro s hs
      simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hs)]
    have hmul1 : (A b * ∏ c ∈ Finset.univ.erase b,
        (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c).coeff r =
        (((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) * hermiteSeries n b) *
          ∏ c ∈ Finset.univ.erase b,
            (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c).coeff r :=
      coeff_mul_eq_of_coeff_eq hA_coeff hr
    have hmul2 : ((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) *
        (hermiteSeries n b * ∏ c ∈ Finset.univ.erase b,
          (Polynomial.C ((b : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c)).coeff r =
        ((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) * (1 : Polynomial ℂ)).coeff r := by
      refine coeff_mul_eq_of_coeff_eq_right (fun s hs => ?_) hr
      rw [coeff_hermiteSeries_mul_prod hn b hs]
      rcases s with _ | s <;> simp [Polynomial.coeff_one]
    rw [hmul1, mul_assoc, hmul2, mul_one, sub_self]
  have hDdvdH : D ∣ H := by
    refine prod_dvd_of_pairwise_coprime Finset.univ _ H ?_ (fun b _ => hdvd b)
    intro x _ y _ hxy
    apply linear_sub_C_pow_coprime
    intro hcast
    apply hxy
    ext
    exact Nat.cast_injective hcast
  have hHdeg : H.natDegree < N := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · calc
        P.natDegree = k := Polynomial.natDegree_X_pow k
        _ < N := hk
    · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hNpos, fun b _ => ?_⟩
      have hnb : 1 ≤ n b := hn b
      have hble : n b ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      calc
        (As b * prodOther b).natDegree ≤ (As b).natDegree + (prodOther b).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (n b - 1) + (N - n b) := add_le_add (hAs_deg b) (hprod_deg b).le
        _ < N := by omega
  have hH_zero : H = 0 := by
    by_contra hne
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hDdvdH hne) (hD_deg ▸ hHdeg)
  have hP_eq : P = ∑ b : Fin (d + 1), As b * prodOther b := sub_eq_zero.mp hH_zero
  have hP_coeff : P.coeff (N - 1) =
      ∑ b : Fin (d + 1),
        ((P.comp (Polynomial.X + Polynomial.C (b : ℂ))) * hermiteSeries n b).coeff (n b - 1) := by
    conv_lhs => rw [hP_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hnb : 1 ≤ n b := hn b
    have hble : n b ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    have hNsub : N - 1 = (n b - 1) + (N - n b) := by omega
    rw [hNsub, coeff_mul_top (hAs_deg b) (hprod_deg b).le, ← hprod_deg b,
      Polynomial.coeff_natDegree, (hprod_monic b).leadingCoeff, mul_one,
      coeff_comp_X_sub_C_lead _ _ (hA_deg b)]
    simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
  have hLHS : (∑ b : Fin (d + 1), hermiteQ n b * expTrunc N (b : ℕ)).coeff k =
      ((k.factorial : ℂ)⁻¹) * P.coeff (N - 1) := by
    rw [hP_coeff, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hPk : P.comp (Polynomial.X + Polynomial.C (b : ℂ)) =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C (((k.choose i : ℕ) : ℂ) * (b : ℂ) ^ (k - i)) * Polynomial.X ^ i := by
      simp only [P, Polynomial.X_pow_comp]
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_pow, Polynomial.C_eq_natCast]
      ring
    rw [hPk, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hkiN : k - i < N := lt_of_le_of_lt (Nat.sub_le k i) hk
    rw [coeff_expTrunc hkiN]
    by_cases hin : i < n b
    · rw [coeff_hermiteQ n b hin]
      have hc1 : (Polynomial.C (((k.choose i : ℕ) : ℂ) * (b : ℂ) ^ (k - i)) *
          Polynomial.X ^ i * hermiteSeries n b).coeff (n b - 1) =
          ((k.choose i : ℕ) : ℂ) * (b : ℂ) ^ (k - i) *
            (hermiteSeries n b).coeff (n b - 1 - i) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        rw [if_pos (by omega)]
      rw [hc1]
      have hfac : ((k.factorial : ℂ)⁻¹) * ((k.choose i : ℕ) : ℂ) =
          ((i.factorial : ℂ) * ((k - i).factorial : ℂ))⁻¹ := by
        have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
            (k.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
        have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hki0 : ((k - i).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
        have hch0 : ((k.choose i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
        rw [← hch]
        field_simp [hi0, hki0, hch0]
      calc
        (hermiteSeries n b).coeff (n b - 1 - i) / (i.factorial : ℂ) *
            ((b : ℂ) ^ (k - i) / ((k - i).factorial : ℂ))
          = ((i.factorial : ℂ) * ((k - i).factorial : ℂ))⁻¹ *
              (b : ℂ) ^ (k - i) * (hermiteSeries n b).coeff (n b - 1 - i) := by ring
        _ = (k.factorial : ℂ)⁻¹ *
              (((k.choose i : ℕ) : ℂ) * (b : ℂ) ^ (k - i) *
                (hermiteSeries n b).coeff (n b - 1 - i)) := by
          rw [← hfac]; ring
    · have hin' : n b ≤ i := not_lt.mp hin
      rw [coeff_hermiteQ_ge n b hin', zero_mul]
      have hin1 : ¬ i ≤ n b - 1 := by
        have hnb := hn b
        omega
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp [hin1]
  rw [hLHS]
  simp only [P, Polynomial.coeff_X_pow]
  split_ifs with heq1 heq2
  · subst heq2; simp
  · omega
  · omega
  · ring

private lemma natDegree_piPoly {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a : Fin (d + 1)) : (piPoly m a).natDegree = (∑ c, m c) - 1 := by
  have hmon : ∀ c ∈ (Finset.univ : Finset (Fin (d + 1))),
      ((Polynomial.X - Polynomial.C (c : ℂ)) ^ (m c - if c = a then 1 else 0)).Monic :=
    fun c _ => (Polynomial.monic_X_sub_C (c : ℂ)).pow _
  rw [piPoly, Polynomial.natDegree_prod_of_monic _ _ hmon]
  simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
    Polynomial.natDegree_X_sub_C, mul_one]
  have ha : 1 ≤ m a := hm a
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ a)
  have hsum2 := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1)))
    (fun c => m c - if c = a then 1 else 0) (Finset.mem_univ a)
  simp only [↓reduceIte] at hsum2
  have heq : ∑ c ∈ Finset.univ.erase a, (m c - if c = a then 1 else 0) =
      ∑ c ∈ Finset.univ.erase a, m c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    simp [Finset.ne_of_mem_erase hc]
  omega

private lemma coeff_mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) {r : ℕ}
    (hr : r < ∑ c, m c) :
    (mahlerN m j a).coeff r = (m a : ℂ) * (((∑ c, m c) - 1 - r).factorial : ℂ) *
      ((piPoly m a).comp (Polynomial.X + Polynomial.C (j : ℂ))).coeff ((∑ c, m c) - 1 - r) := by
  set Mtot : ℕ := ∑ c, m c
  simp only [mahlerN, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hmem : Mtot - 1 - r ∈ Finset.range Mtot := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (Mtot - 1 - r)]
  · rw [if_pos (by omega), mul_assoc]
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]
  · intro hnot
    exact absurd hmem hnot

private lemma coeff_mahlerN_ge {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) {r : ℕ}
    (hr : ∑ c, m c ≤ r) : (mahlerN m j a).coeff r = 0 := by
  set Mtot : ℕ := ∑ c, m c
  simp only [mahlerN, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hzero : ∀ b ∈ Finset.range Mtot,
      (if r = Mtot - 1 - b then
        (b.factorial : ℂ) * ((piPoly m a).comp (Polynomial.X + Polynomial.C (j : ℂ))).coeff b
      else 0) = 0 := by
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma mahlerN_natDegree_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j a : Fin (d + 1)) :
    (mahlerN m j a).natDegree ≤
      if j = a then (∑ c, m c) - m j else (∑ c, m c) - m j - 1 := by
  let Mtot : ℕ := ∑ c, m c
  let k : ℕ := m j - if j = a then 1 else 0
  have hmle : m j ≤ Mtot :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hmj : 1 ≤ m j := hm j
  have hk_dvd : Polynomial.X ^ k ∣ (piPoly m a).comp (Polynomial.X + Polynomial.C (j : ℂ)) := by
    have hdvd : (Polynomial.X - Polynomial.C (j : ℂ)) ^ k ∣ piPoly m a :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X + Polynomial.C (j : ℂ)), ?_⟩
    rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
  by_cases hM : Mtot ≤ r
  · exact coeff_mahlerN_ge m j a hM
  · push Not at hM
    rw [coeff_mahlerN m j a hM]
    have hlt : Mtot - 1 - r < k := by
      dsimp only [Mtot, k] at hr ⊢
      by_cases hja : j = a
      · rw [if_pos hja] at hr ⊢; omega
      · rw [if_neg hja] at hr ⊢; omega
    rw [(Polynomial.X_pow_dvd_iff.mp hk_dvd) _ hlt, mul_zero]

private lemma hermiteM_natDegree_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a j : Fin (d + 1)) :
    (hermiteM m a j).natDegree ≤ if j = a then m j else m j - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  have hmj := hm j
  refine coeff_hermiteQ_ge _ j ?_
  by_cases hja : j = a
  · rw [if_pos hja] at hk ⊢; omega
  · rw [if_neg hja] at hk ⊢; omega

private lemma coeff_mahlerN_diag {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a : Fin (d + 1)) :
    (mahlerN m a a).coeff ((∑ c, m c) - m a) =
      ((m a).factorial : ℂ) *
        ∏ c ∈ Finset.univ.erase a, ((a : ℂ) - (c : ℂ)) ^ m c := by
  set Mtot : ℕ := ∑ c, m c
  have hma : 1 ≤ m a := hm a
  have hle : m a ≤ Mtot :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [coeff_mahlerN m a a (by omega)]
  have hsub : Mtot - 1 - (Mtot - m a) = m a - 1 := by omega
  rw [hsub]
  have hpi : (piPoly m a).comp (Polynomial.X + Polynomial.C (a : ℂ)) =
      Polynomial.X ^ (m a - 1) *
        ∏ c ∈ Finset.univ.erase a, (Polynomial.X + Polynomial.C ((a : ℂ) - (c : ℂ))) ^ m c := by
    rw [piPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [if_true, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    congr 1
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [if_neg (Finset.ne_of_mem_erase hc), Nat.sub_zero]
    congr 1
    simp only [sub_eq_add_neg, map_add, map_neg]
    ring
  rw [hpi, Polynomial.coeff_X_pow_mul']
  rw [if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add]
  have hfac : (m a : ℂ) * ((m a - 1).factorial : ℂ) = ((m a).factorial : ℂ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  rw [← hfac, mul_assoc]

private lemma coeff_hermiteM_diag {d : ℕ} (m : Fin (d + 1) → ℕ) (a : Fin (d + 1)) :
    (hermiteM m a a).coeff (m a) =
      (((m a).factorial : ℂ) *
        ∏ c ∈ Finset.univ.erase a, ((a : ℂ) - (c : ℂ)) ^ m c)⁻¹ := by
  have hlt : m a < m a + if a = a then 1 else 0 := by simp
  rw [hermiteM, coeff_hermiteQ _ a hlt]
  have hsub : (m a + if a = a then 1 else 0) - 1 - m a = 0 := by simp
  rw [hsub, hermiteSeries, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have h0 : ∀ c ∈ Finset.univ.erase a,
      (hermiteInvSer ((a : ℂ) - (c : ℂ)) (m c + if c = a then 1 else 0)
        (m a + if a = a then 1 else 0)).eval 0 =
        (((a : ℂ) - (c : ℂ)) ^ m c)⁻¹ := by
    intro c hc
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hermiteInvSer (by simp)]
    rw [if_neg (Finset.ne_of_mem_erase hc)]
    simp [inv_pow]
  rw [Finset.prod_congr rfl h0, Finset.prod_inv_distrib]
  ring

private lemma coeff_mahlerN_cong {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j a : Fin (d + 1)) {r : ℕ} (hr : r < ∑ c, m c) :
    (mahlerN m j a).coeff r = (mahlerN m 0 a * expTrunc (∑ c, m c) (j : ℕ)).coeff r := by
  set Mtot : ℕ := ∑ c, m c
  set P : Polynomial ℂ := piPoly m a
  have hPdeg : P.natDegree = Mtot - 1 := natDegree_piPoly m hm a
  have hP_eq : P = ∑ s ∈ Finset.range Mtot, Polynomial.C (P.coeff s) * Polynomial.X ^ s := by
    ext s
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hs : s ∈ Finset.range Mtot
    · rw [if_pos hs]
    · rw [if_neg hs]
      rw [Finset.mem_range, not_lt] at hs
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcomp_coeff : ∀ k < Mtot,
      (P.comp (Polynomial.X + Polynomial.C (j : ℂ))).coeff k =
        ∑ s ∈ Finset.Ico k Mtot, P.coeff s * ((s.choose k : ℕ) : ℂ) * (j : ℂ) ^ (s - k) := by
    intro k hk
    conv_lhs => rw [hP_eq]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [← Finset.sum_range_add_sum_Ico _ hk.le]
    have hlow :
        ∑ s ∈ Finset.range k, P.coeff s * ((Polynomial.X + Polynomial.C (j : ℂ)) ^ s).coeff k =
          0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hdeg : ((Polynomial.X + Polynomial.C (j : ℂ)) ^ s).natDegree < k := by
        rw [(Polynomial.monic_X_add_C (j : ℂ)).natDegree_pow s, Polynomial.natDegree_X_add_C,
          mul_one]
        exact hs
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : k ≤ s := (Finset.mem_Ico.mp hs).1
    have hexp : ((Polynomial.X + Polynomial.C (j : ℂ)) ^ s).coeff k =
        ((s.choose k : ℕ) : ℂ) * (j : ℂ) ^ (s - k) := by
      rw [add_pow]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast]
      rw [Finset.sum_eq_single k]
      · rw [mul_comm (Polynomial.X ^ k), ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow,
          if_pos rfl, mul_comm]
      · intro i _ hne
        rw [mul_comm (Polynomial.X ^ i), ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow,
          if_neg hne.symm, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hsk)) hnot
    rw [hexp, mul_assoc]
  rw [coeff_mahlerN m j a hr, hcomp_coeff (Mtot - 1 - r) (by omega)]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => (mahlerN m 0 a).coeff x * (expTrunc Mtot (j : ℕ)).coeff y)]
  have hRHS :
      ∑ x ∈ Finset.range (r + 1), (mahlerN m 0 a).coeff x * (expTrunc Mtot (j : ℕ)).coeff (r - x) =
      ∑ u ∈ Finset.range (r + 1),
        (m a : ℂ) * ((Mtot - 1 - (r - u)).factorial : ℂ) *
          P.coeff (Mtot - 1 - (r - u)) * ((j : ℂ) ^ u / (u.factorial : ℂ)) := by
    rw [← Finset.sum_range_reflect (fun x =>
      (mahlerN m 0 a).coeff x * (expTrunc Mtot (j : ℕ)).coeff (r - x)) (r + 1)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hsub_rr : r - (r - u) = u := by omega
    have hruM : r - u < Mtot := by omega
    have huM : u < Mtot := by omega
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [hsub_rr, coeff_mahlerN m 0 a hruM, coeff_expTrunc huM]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Polynomial.C_0, add_zero,
      Polynomial.comp_X]
    rfl
  rw [hRHS, Finset.mul_sum]
  set k : ℕ := Mtot - 1 - r
  have hIco : Finset.Ico k Mtot = (Finset.range (r + 1)).image (fun u => k + u) := by
    ext s
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨s - k, by omega, by omega⟩
    · rintro ⟨u, hu, rfl⟩
      omega
  rw [hIco, Finset.sum_image (by intro x _ y _ hab; dsimp only at hab; omega)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hsub1 : Mtot - 1 - (r - u) = k + u := by omega
  have hsub2 : k + u - k = u := by omega
  rw [hsub1, hsub2]
  have hch : ((k + u).choose k : ℂ) * (k.factorial : ℂ) * (u.factorial : ℂ) =
      ((k + u).factorial : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + u by omega)
    rw [show k + u - k = u by omega] at this
    exact_mod_cast this
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hu0 : (u.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rw [← hch]
  field_simp [hk0, hu0]

/-- `Lemma A.1(2)`: `M(z) * N(z) = z^{Mtot} * I` as polynomial matrices. -/
private lemma hermiteM_mul_mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (b a : Fin (d + 1)) :
    ∑ j : Fin (d + 1), hermiteM m b j * mahlerN m j a =
      if b = a then Polynomial.X ^ (∑ c, m c) else 0 := by
  set Mtot : ℕ := ∑ c, m c
  set S : Polynomial ℂ := ∑ j : Fin (d + 1), hermiteM m b j * mahlerN m j a
  have hzero_lt : ∀ r < Mtot, S.coeff r = 0 := by
    intro r hr
    have hcong : S.coeff r =
        (mahlerN m 0 a *
          ∑ j : Fin (d + 1), hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)).coeff r := by
      have h1 : S.coeff r =
          (∑ j : Fin (d + 1),
            hermiteM m b j * (mahlerN m 0 a * expTrunc Mtot (j : ℕ))).coeff r := by
        simp only [S, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact coeff_mul_eq_of_coeff_eq_right (fun s hs => coeff_mahlerN_cong m hm j a hs) hr
      have h2 :
          (∑ j : Fin (d + 1),
            hermiteM m b j * (mahlerN m 0 a * expTrunc Mtot (j : ℕ))).coeff r =
          (mahlerN m 0 a *
            ∑ j : Fin (d + 1), hermiteM m b j * expTrunc Mtot (j : ℕ)).coeff r := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h3 :
          (mahlerN m 0 a *
            ∑ j : Fin (d + 1), hermiteM m b j * expTrunc Mtot (j : ℕ)).coeff r =
          (mahlerN m 0 a *
            ∑ j : Fin (d + 1), hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)).coeff r := by
        refine coeff_mul_eq_of_coeff_eq_right (fun s hs => ?_) hr
        simp only [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine coeff_mul_eq_of_coeff_eq_right (fun t ht => ?_) hs
        rw [coeff_expTrunc ht, coeff_expTrunc (Nat.lt_succ_of_lt ht)]
      exact h1.trans (h2.trans h3)
    rw [hcong, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij' : ij.1 + ij.2 = r := Finset.mem_antidiagonal.mp hij
    have hij2 : ij.2 < Mtot := by omega
    let n : Fin (d + 1) → ℕ := fun c => m c + if c = b then 1 else 0
    have hn : ∀ c, 1 ≤ n c := fun c => by simp only [n]; have := hm c; omega
    have hsum_n : ∑ c, n c = Mtot + 1 := by
      simp only [n, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hzero := hermiteQ_expTrunc_sum_coeff n hn (k := ij.2) (by rw [hsum_n]; omega)
    rw [hsum_n, Nat.add_sub_cancel, if_neg (by omega)] at hzero
    change _ * (∑ j, hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)).coeff ij.2 = 0
    have heq : (∑ j, hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)) =
        ∑ j, hermiteQ n j * expTrunc (∑ c, n c) (j : ℕ) := by
      rw [hsum_n]; rfl
    rw [← hsum_n] at hzero
    rw [heq, hzero, mul_zero]
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl]
    have hdeg : S.natDegree ≤ Mtot := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := hermiteM_natDegree_le m hm b j
      have h2 := mahlerN_natDegree_le m hm j b
      have hmj : 1 ≤ m j := hm j
      have hle : m j ≤ Mtot :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp only [Mtot] at hle ⊢
      by_cases hjb : j = b
      · rw [if_pos hjb] at h1 h2; omega
      · rw [if_neg hjb] at h1 h2; omega
    have htop : S.coeff Mtot = 1 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single b]
      · have h1 := hermiteM_natDegree_le m hm b b
        have h2 := mahlerN_natDegree_le m hm b b
        have hmb : 1 ≤ m b := hm b
        have hle : m b ≤ Mtot :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        dsimp only [Mtot] at hle ⊢
        rw [if_pos rfl] at h1 h2
        have h1' : (hermiteM m b b).natDegree ≤ m b := h1
        have h2' : (mahlerN m b b).natDegree ≤ (∑ c, m c) - m b := h2
        rw [show (∑ c, m c) = m b + ((∑ c, m c) - m b) by omega, coeff_mul_top h1' h2',
          coeff_hermiteM_diag m b]
        have hdiag := coeff_mahlerN_diag m hm b
        rw [hdiag]
        have hprod_ne : ((m b).factorial : ℂ) *
            ∏ c ∈ Finset.univ.erase b, ((b : ℂ) - (c : ℂ)) ^ m c ≠ 0 := by
          refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
          rw [Finset.prod_ne_zero_iff]
          intro c hc
          refine pow_ne_zero _ ?_
          intro heq
          apply Finset.ne_of_mem_erase hc
          ext
          exact (Nat.cast_injective (sub_eq_zero.mp heq)).symm
        exact inv_mul_cancel₀ hprod_ne
      · intro j _ hjb
        have h1 := hermiteM_natDegree_le m hm b j
        have h2 := mahlerN_natDegree_le m hm j b
        have hmj : 1 ≤ m j := hm j
        have hle : m j ≤ Mtot :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [if_neg hjb] at h1 h2
        dsimp only [Mtot] at hle ⊢
        have hdeg_lt : (hermiteM m b j * mahlerN m j b).natDegree < Mtot :=
          Polynomial.natDegree_mul_le.trans_lt (by omega)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
      · intro hnot; exact absurd (Finset.mem_univ b) hnot
    ext r
    simp only [Polynomial.coeff_X_pow]
    rcases lt_trichotomy r Mtot with hlt | rfl | hgt
    · rw [if_neg hlt.ne, hzero_lt r hlt]
    · rw [if_pos rfl, htop]
    · rw [if_neg hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)]
  · rw [if_neg hba]
    have hdeg_lt : S.natDegree < Mtot := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨?_, fun j _ => ?_⟩
      · calc
          0 < 1 := zero_lt_one
          _ ≤ m 0 := hm 0
          _ ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have h1 := hermiteM_natDegree_le m hm b j
        have h2 := mahlerN_natDegree_le m hm j a
        have hmj : 1 ≤ m j := hm j
        have hle : m j ≤ Mtot :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp only [Mtot] at hle ⊢
        by_cases hjb : j = b <;> by_cases hja : j = a
        · exact absurd (hjb.symm.trans hja) hba
        · rw [if_pos hjb] at h1; rw [if_neg hja] at h2
          have hma : 1 ≤ m a := hm a
          have hadd : m j + m a ≤ ∑ c, m c := by
            refine Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              (Finset.mem_univ a) (fun heq => hja heq)
          omega
        · rw [if_neg hjb] at h1; rw [if_pos hja] at h2; omega
        · rw [if_neg hjb] at h1; rw [if_neg hja] at h2; omega
    ext r
    rw [Polynomial.coeff_zero]
    by_cases hr : r < Mtot
    · exact hzero_lt r hr
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_lt (not_lt.mp hr))

/-- `Lemma A.1(2)` (commuted): `N(z) * M(z) = z^{Mtot} * I` as polynomial matrices. -/
private lemma mahlerN_mul_hermiteM {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j l : Fin (d + 1)) :
    ∑ a : Fin (d + 1), mahlerN m j a * hermiteM m a l =
      if j = l then Polynomial.X ^ (∑ c, m c) else 0 := by
  set Mtot : ℕ := ∑ c, m c
  have heval : ∀ z : ℂ, z ≠ 0 →
      (∑ a : Fin (d + 1), mahlerN m j a * hermiteM m a l).eval z =
        (if j = l then Polynomial.X ^ Mtot else (0 : Polynomial ℂ)).eval z := by
    intro z hz
    have hzM : z ^ Mtot ≠ 0 := pow_ne_zero Mtot hz
    let Mz : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun b k => (hermiteM m b k).eval z
    let Nz : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      fun k a => (z ^ Mtot)⁻¹ * (mahlerN m k a).eval z
    have hMN : Mz * Nz = 1 := by
      ext b a
      simp only [Mz, Nz, Matrix.one_apply]
      have h := congr_arg (fun p => Polynomial.eval z p) (hermiteM_mul_mahlerN m hm b a)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
      calc
        (Mz * Nz) b a =
            ∑ k, (hermiteM m b k).eval z * ((z ^ Mtot)⁻¹ * (mahlerN m k a).eval z) := rfl
        _ = (z ^ Mtot)⁻¹ * ∑ k, (hermiteM m b k).eval z * (mahlerN m k a).eval z := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (z ^ Mtot)⁻¹ *
              (if b = a then Polynomial.X ^ Mtot else (0 : Polynomial ℂ)).eval z := by
            rw [h]
        _ = if b = a then 1 else 0 := by
            split_ifs <;> simp [hzM]
    have hdet : IsUnit Mz.det := Matrix.isUnit_det_of_right_inverse hMN
    have hNM : Nz * Mz = 1 := by
      have hNz : Nz = Mz⁻¹ := by
        calc
          Nz = 1 * Nz := (Matrix.one_mul _).symm
          _ = (Mz⁻¹ * Mz) * Nz := by rw [Matrix.nonsing_inv_mul _ hdet]
          _ = Mz⁻¹ * (Mz * Nz) := Matrix.mul_assoc _ _ _
          _ = Mz⁻¹ := by rw [hMN, Matrix.mul_one]
      rw [hNz, Matrix.nonsing_inv_mul _ hdet]
    have hjl := congr_fun (congr_fun hNM j) l
    rw [Matrix.mul_apply] at hjl
    dsimp only [Mz, Nz] at hjl
    simp only [Matrix.one_apply] at hjl
    have hjl' : (z ^ Mtot)⁻¹ * ∑ a, (mahlerN m j a).eval z * (hermiteM m a l).eval z =
        if j = l then 1 else 0 := by
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using hjl
    have hmul := congr_arg (fun t => z ^ Mtot * t) hjl'
    simp only [← mul_assoc, mul_inv_cancel₀ hzM, one_mul] at hmul
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
    rw [hmul]
    split_ifs <;> simp
  refine Polynomial.funext fun z => ?_
  by_cases hz : z = 0
  · subst hz
    have hcont : Continuous (fun w : ℂ =>
        (∑ a : Fin (d + 1), mahlerN m j a * hermiteM m a l).eval w) :=
      Polynomial.continuous _
    have hcont2 : Continuous (fun w : ℂ =>
        (if j = l then Polynomial.X ^ Mtot else (0 : Polynomial ℂ)).eval w) :=
      Polynomial.continuous _
    have hlimR : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hlim : Filter.Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
        Filter.atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hlimR
    have hne : ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := fun n =>
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hev : ∀ n : ℕ,
        (∑ a : Fin (d + 1), mahlerN m j a * hermiteM m a l).eval
          ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) =
          (if j = l then Polynomial.X ^ Mtot else (0 : Polynomial ℂ)).eval
            ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := fun n => heval _ (hne n)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
      ((hcont2.continuousAt.tendsto.comp hlim).congr'
        (Filter.Eventually.of_forall fun n => (hev n).symm))
  · exact heval z hz

/-! ## Section 3: Analytic Taylor Helpers and Master Contour Identity (`Theorem A.2`) -/

private lemma contDiffAt_poly_eval (p : Polynomial ℂ) (n : WithTop ℕ∞) (z : ℂ) :
    ContDiffAt ℂ n (fun x : ℂ => p.eval x) z :=
  p.differentiable.contDiff.contDiffAt.of_le le_top

private lemma contDiffAt_cexp_const_mul (c : ℂ) (n : WithTop ℕ∞) (z : ℂ) :
    ContDiffAt ℂ n (fun x : ℂ => Complex.exp (c * x)) z :=
  ((Complex.differentiable_exp.comp
    ((differentiable_const c).mul differentiable_id)).contDiff.contDiffAt).of_le le_top

private lemma contDiffAt_mahlerN_sub {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1))
    (n : WithTop ℕ∞) (z : ℂ) :
    ContDiffAt ℂ n (fun x : ℂ =>
      (mahlerN m j a).eval x - (mahlerN m 0 a).eval x * Complex.exp ((j : ℂ) * x)) z :=
  (contDiffAt_poly_eval _ n z).sub
    ((contDiffAt_poly_eval _ n z).mul (contDiffAt_cexp_const_mul (j : ℂ) n z))

private lemma iteratedDeriv_eval_polynomial (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => p.eval z) 0 = (k.factorial : ℂ) * p.coeff k := by
  have hp : p = ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    have h0 := p.as_sum_range
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h0
    exact h0
  have heval : (fun z : ℂ => p.eval z) =
      fun z : ℂ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    ext z
    conv_lhs => rw [hp]
    simp [Polynomial.eval_finsetSum]
  rw [heval, iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul (contDiffAt_id.pow i))]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hk : k ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hne
      simp [hne.symm]
    · intro hnot; exact absurd hk hnot
  · refine (Finset.sum_eq_zero fun i hi => ?_).trans ?_
    · have hne : k ≠ i := fun h => hk (h ▸ hi)
      simp [hne]
    · rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]

private lemma iteratedDeriv_cexp (k : ℕ) (z : ℂ) :
    iteratedDeriv k Complex.exp z = Complex.exp z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Complex.deriv_exp, ih]

private lemma iteratedDeriv_cexp_nat_mul (j k : ℕ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp ((j : ℂ) * z)) 0 = (j : ℂ) ^ k := by
  have h := congr_fun
    (iteratedDeriv_comp_const_mul (n := k) Complex.differentiable_exp.contDiff (j : ℂ)) 0
  rw [h, iteratedDeriv_cexp, mul_zero, Complex.exp_zero, mul_one]

private lemma iteratedDeriv_polynomial_mul_cexp (P : Polynomial ℂ) {j M k : ℕ} (hk : k < M) :
    iteratedDeriv k (fun z : ℂ => P.eval z * Complex.exp ((j : ℂ) * z)) 0 =
      (k.factorial : ℂ) * (P * expTrunc M j).coeff k := by
  have hP : ContDiffAt ℂ k (fun z : ℂ => P.eval z) 0 := contDiffAt_poly_eval P k 0
  have hE : ContDiffAt ℂ k (fun z : ℂ => Complex.exp ((j : ℂ) * z)) 0 :=
    contDiffAt_cexp_const_mul (j : ℂ) k 0
  rw [iteratedDeriv_fun_mul hP hE]
  simp_rw [iteratedDeriv_eval_polynomial, iteratedDeriv_cexp_nat_mul]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => P.coeff a * (expTrunc M j).coeff b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hkiM : k - i < M := by omega
  rw [coeff_expTrunc hkiM]
  have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hki0 : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hch]
  field_simp [hki0]

private lemma iteratedDeriv_mahlerN_sub_zero {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j a : Fin (d + 1)) {k : ℕ} (hk : k < ∑ c, m c) :
    iteratedDeriv k (fun z : ℂ =>
      (mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
  have h1 : ContDiffAt ℂ k (fun z : ℂ => (mahlerN m j a).eval z) 0 :=
    contDiffAt_poly_eval _ k 0
  have h2 : ContDiffAt ℂ k (fun z : ℂ => (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) 0 :=
    (contDiffAt_poly_eval _ k 0).mul (contDiffAt_cexp_const_mul (j : ℂ) k 0)
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_eval_polynomial,
    iteratedDeriv_polynomial_mul_cexp _ hk]
  have hcong := coeff_mahlerN_cong m hm j a hk
  change (mahlerN m j a).coeff k = (mahlerN m 0 a * expTrunc (∑ c, m c) (j : ℕ)).coeff k at hcong
  rw [hcong, sub_self]

private lemma iteratedDeriv_mul_eq_zero_of_lt {M : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ M f 0) (hg : ContDiffAt ℂ M g 0)
    (hf0 : ∀ k < M, iteratedDeriv k f 0 = 0) {k : ℕ} (hk : k < M) :
    iteratedDeriv k (fun z : ℂ => f z * g z) 0 = 0 := by
  rw [iteratedDeriv_fun_mul
    (hf.of_le (by exact_mod_cast hk.le)) (hg.of_le (by exact_mod_cast hk.le))]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf0 i (lt_of_le_of_lt hik hk), mul_zero, zero_mul]

private noncomputable def divZPow : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => dslope (divZPow k f) 0

private lemma divZPow_props {ρ0 : ℝ} (hρ0 : 0 < ρ0) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (ball 0 ρ0)) :
    ∀ k : ℕ, (∀ j < k, iteratedDeriv j H 0 = 0) →
      DifferentiableOn ℂ (divZPow k H) (ball 0 ρ0) ∧
      (∀ z : ℂ, z ≠ 0 → divZPow k H z = H z / z ^ k) ∧
      (∀ z : ℂ, z ^ k * divZPow k H z = H z) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hH, fun z _ => by simp [divZPow], fun z => by simp [divZPow]⟩
  | succ k ih =>
    intro hk
    obtain ⟨hd_k, hdiv_k, hmul_k⟩ := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    have h0mem : (0 : ℂ) ∈ ball 0 ρ0 := mem_ball_self hρ0
    have hnhds : ball (0 : ℂ) ρ0 ∈ 𝓝 0 := isOpen_ball.mem_nhds h0mem
    have hg_cont : ContDiffAt ℂ k (divZPow k H) 0 :=
      ((hd_k.contDiffOn isOpen_ball).contDiffAt hnhds).of_le le_top
    have hg0 : divZPow k H 0 = 0 := by
      have hderiv_eq : iteratedDeriv k (fun z : ℂ => z ^ k * divZPow k H z) 0 =
          iteratedDeriv k H 0 := by
        congr 1; ext z; exact hmul_k z
      have hk0 : iteratedDeriv k H 0 = 0 := hk k (Nat.lt_succ_self k)
      rw [hk0] at hderiv_eq
      rw [iteratedDeriv_fun_mul (by fun_prop) hg_cont] at hderiv_eq
      have hsum_single :
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℂ) * iteratedDeriv i (fun z : ℂ => z ^ k) 0 *
              iteratedDeriv (k - i) (divZPow k H) 0 =
            (k.factorial : ℂ) * divZPow k H 0 := by
        have hpow_z : ∀ i : ℕ, iteratedDeriv i (fun z : ℂ => z ^ k) 0 =
            if i = k then (k.factorial : ℂ) else 0 := by
          intro i
          rw [show (fun z : ℂ => z ^ k) = fun z : ℂ => (Polynomial.X ^ k : ℂ[X]).eval z by
            ext z; simp, iteratedDeriv_eval_polynomial, Polynomial.coeff_X_pow]
          split_ifs with hik <;> simp [hik]
        simp_rw [hpow_z]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
      rw [hsum_single] at hderiv_eq
      have hfac0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact (mul_eq_zero.mp hderiv_eq).resolve_left hfac0
    have hd_succ : DifferentiableOn ℂ (divZPow (k + 1) H) (ball 0 ρ0) :=
      (Complex.differentiableOn_dslope hnhds).mpr hd_k
    have hdiv_succ : ∀ z : ℂ, z ≠ 0 → divZPow (k + 1) H z = H z / z ^ (k + 1) := by
      intro z hz
      rw [divZPow, dslope_of_ne _ hz, slope_def_module, sub_zero, hg0, sub_zero, smul_eq_mul,
        hdiv_k z hz, pow_succ]
      field_simp [hz]
    have hmul_succ : ∀ z : ℂ, z ^ (k + 1) * divZPow (k + 1) H z = H z := by
      intro z
      by_cases hz : z = 0
      · subst hz
        simp only [zero_pow (Nat.succ_ne_zero k), zero_mul]
        exact (hk 0 (Nat.zero_lt_succ k)).symm.trans (by simp)
      · rw [hdiv_succ z hz, mul_div_cancel₀ _ (pow_ne_zero _ hz)]
    exact ⟨hd_succ, hdiv_succ, hmul_succ⟩

private lemma cauchy_truncation_eq {M : ℕ} (_hM : 1 ≤ M) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    {H : ℂ → ℂ} (hH : DiffContOnCl ℂ H (ball 0 ρ0))
    (hderiv : ∀ k < M, iteratedDeriv k H 0 = 0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    H w = w ^ M *
      ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), H z / (z ^ M * (z - w))) := by
  obtain ⟨hd, hdiv, hmul⟩ := divZPow_props hρ0 H hH.differentiableOn M hderiv
  have hcont : ContinuousOn (divZPow M H) (closedBall 0 ρ0) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hd.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ0))).continuousWithinAt
    · have hcont_div : ContinuousWithinAt (fun u : ℂ => H u / u ^ M) (closedBall 0 ρ0) z :=
        (hH.continuousOn_ball z hz).div
          (continuousAt_id.pow M).continuousWithinAt (pow_ne_zero M hz0)
      have hev : (fun u : ℂ => H u / u ^ M) =ᶠ[𝓝[closedBall 0 ρ0] z] divZPow M H := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with u hu
        exact (hdiv u hu).symm
      exact hcont_div.congr_of_eventuallyEq hev.symm (hdiv z hz0)
  have hdc : DiffContOnCl ℂ (divZPow M H) (ball 0 ρ0) :=
    ⟨hd, by rwa [closure_ball 0 hρ0.ne']⟩
  have hcif := hdc.circleIntegral_sub_inv_smul hw
  have hcongr : (∮ z in C(0, ρ0), (z - w)⁻¹ • divZPow M H z) =
      ∮ z in C(0, ρ0), H z / (z ^ M * (z - w)) := by
    refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact hρ0.ne hz
    rw [smul_eq_mul, hdiv z hz0]
    field_simp [hz0]
  rw [hcongr] at hcif
  have hmul_eq := congr_arg (fun t => w ^ M * ((2 * π * I : ℂ)⁻¹ * t)) hcif
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hrhs : w ^ M * ((2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ) • divZPow M H w)) = H w := by
    rw [smul_eq_mul, ← mul_assoc (2 * π * I : ℂ)⁻¹ (2 * π * I) (divZPow M H w),
      inv_mul_cancel₀ h2pi, one_mul, hmul w]
  exact hrhs.symm.trans hmul_eq.symm

private lemma circleIntegral_monomial_div_pow_sub_eq_zero {M k : ℕ} (hk : k < M)
    {ρ0 : ℝ} (hρ0 : 0 < ρ0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    (∮ z in C(0, ρ0), z ^ k / (z ^ M * (z - w))) = 0 := by
  set n : ℕ := M - k
  have hn : 1 ≤ n := by omega
  have hM : M = k + n := by omega
  have hcongr : (∮ z in C(0, ρ0), z ^ k / (z ^ M * (z - w))) =
      ∮ z in C(0, ρ0), 1 / (z ^ n * (z - w)) := by
    refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
    rw [hM, pow_add]
    field_simp [hz0]
  rw [hcongr]
  by_cases hw0 : w = 0
  · subst hw0
    have hcongr0 : (∮ z in C(0, ρ0), 1 / (z ^ n * (z - 0))) =
        ∮ z in C(0, ρ0), (z - 0) ^ (-(n + 1 : ℤ)) := by
      refine circleIntegral.integral_congr hρ0.le fun z hz => ?_
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
      simp only [sub_zero, zpow_neg, zpow_add₀ hz0, zpow_natCast, zpow_one]
      ring
    rw [hcongr0]
    exact circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 ρ0
  · have hwn0 : w ^ n ≠ 0 := pow_ne_zero n hw0
    suffices h : w ^ n * (∮ z in C(0, ρ0), 1 / (z ^ n * (z - w))) = 0 from
      (mul_eq_zero.mp h).resolve_left hwn0
    have hid : ∀ z ∈ sphere (0 : ℂ) ρ0,
        w ^ n * (1 / (z ^ n * (z - w))) =
          (z - w)⁻¹ - ∑ r ∈ Finset.range n, w ^ r * (z - 0) ^ (-(r + 1 : ℤ)) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (fun h => by
        rw [mem_sphere_zero_iff_norm] at h
        rw [mem_ball_zero_iff] at hw
        linarith))
      have hgeom : (z - w) * ∑ r ∈ Finset.range n, w ^ r * z ^ (n - 1 - r) = z ^ n - w ^ n := by
        have h := geom_sum₂_mul z w n
        have hsum : ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) =
            ∑ r ∈ Finset.range n, w ^ r * z ^ (n - 1 - r) := by
          rw [← Finset.sum_range_reflect (fun r => w ^ r * z ^ (n - 1 - r)) n]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i < n := Finset.mem_range.mp hi
          rw [Nat.sub_sub_self (by omega), mul_comm]
        rw [mul_comm, ← hsum]
        exact h
      have hsum_zpow : ∑ r ∈ Finset.range n, w ^ r * (z - 0) ^ (-(r + 1 : ℤ)) =
          (∑ r ∈ Finset.range n, w ^ r * z ^ (n - 1 - r)) / z ^ n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrn : r < n := Finset.mem_range.mp hr
        simp only [sub_zero, zpow_neg, zpow_add₀ hz0, zpow_natCast, zpow_one]
        have hexp : n = (n - 1 - r) + (r + 1) := by omega
        have hzp : z ^ n = z ^ (n - 1 - r) * (z ^ r * z) := by
          rw [← pow_succ, ← pow_add, ← hexp]
        rw [hzp]
        field_simp [hz0]
      rw [hsum_zpow]
      have hmul_lhs : (z ^ n * (z - w)) *
          ((z - w)⁻¹ - (∑ r ∈ Finset.range n, w ^ r * z ^ (n - 1 - r)) / z ^ n) = w ^ n := by
        rw [mul_sub]
        have h1 : z ^ n * (z - w) * (z - w)⁻¹ = z ^ n := by
          rw [mul_assoc, mul_inv_cancel₀ hzw, mul_one]
        have h2 : z ^ n * (z - w) * ((∑ r ∈ Finset.range n, w ^ r * z ^ (n - 1 - r)) / z ^ n) =
            z ^ n - w ^ n := by
          rw [← hgeom]
          field_simp [pow_ne_zero n hz0]
        rw [h1, h2]
        ring
      rw [← hmul_lhs]
      field_simp [pow_ne_zero n hz0, hzw]
    rw [← circleIntegral.integral_const_mul, circleIntegral.integral_congr hρ0.le hid]
    have hi1 : CircleIntegrable (fun z : ℂ => (z - w)⁻¹) 0 ρ0 := by
      rw [circleIntegrable_sub_inv_iff]
      right
      rw [abs_of_pos hρ0]
      intro hmem
      rw [mem_sphere_zero_iff_norm] at hmem
      rw [mem_ball_zero_iff] at hw
      linarith
    have hi2_term : ∀ r ∈ Finset.range n,
        CircleIntegrable (fun z : ℂ => w ^ r * (z - 0) ^ (-(r + 1 : ℤ))) 0 ρ0 := by
      intro r _
      refine CircleIntegrable.const_smul ?_
      rw [circleIntegrable_sub_zpow_iff]
      right; right
      rw [abs_of_pos hρ0, mem_sphere_zero_iff_norm, norm_zero]
      exact hρ0.ne
    have hi2 : CircleIntegrable
        (fun z : ℂ => ∑ r ∈ Finset.range n, w ^ r * (z - 0) ^ (-(r + 1 : ℤ))) 0 ρ0 :=
      CircleIntegrable.fun_sum (Finset.range n) hi2_term
    rw [circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_sub_inv_of_mem_ball hw,
      circleIntegral.integral_fun_sum hi2_term]
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
      have hsub1 : (∮ z in C(0, ρ0), (z - 0) ^ (-1 : ℤ)) = ∮ z in C(0, ρ0), (z - 0)⁻¹ :=
        circleIntegral.integral_congr hρ0.le fun z _ => zpow_neg_one (z - 0)
      rw [hsub1, circleIntegral.integral_sub_center_inv 0 hρ0.ne', sub_self]
    · intro r _ hr0
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 ρ0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma circleIntegral_poly_div_pow_sub_eq_zero {M : ℕ} {P : Polynomial ℂ}
    (hP : P.natDegree < M) {ρ0 : ℝ} (hρ0 : 0 < ρ0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    (∮ z in C(0, ρ0), P.eval z / (z ^ M * (z - w))) = 0 := by
  have hPeq : P = ∑ k ∈ Finset.range M, Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hk : k ∈ Finset.range M
    · rw [if_pos hk]
    · rw [if_neg hk]
      rw [Finset.mem_range, not_lt] at hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hP hk)
  have hcongr : (∮ z in C(0, ρ0), P.eval z / (z ^ M * (z - w))) =
      ∮ z in C(0, ρ0), ∑ k ∈ Finset.range M, P.coeff k * (z ^ k / (z ^ M * (z - w))) := by
    refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
    conv_lhs => rw [hPeq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ k ∈ Finset.range M,
      CircleIntegrable (fun z : ℂ => P.coeff k * (z ^ k / (z ^ M * (z - w)))) 0 ρ0 := by
    intro k _
    refine CircleIntegrable.const_smul ?_
    refine ContinuousOn.circleIntegrable hρ0.le ?_
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by
      intro h; subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw; linarith)
    exact ((continuousAt_id.pow k).div
      ((continuousAt_id.pow M).mul (continuousAt_id.sub continuousAt_const))
      (mul_ne_zero (pow_ne_zero M hz0) hzw)).continuousWithinAt
  rw [hcongr, circleIntegral.integral_fun_sum hint]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [circleIntegral.integral_const_mul,
    circleIntegral_monomial_div_pow_sub_eq_zero (Finset.mem_range.mp hk) hρ0 hw, mul_zero]

private lemma diffContOnCl_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (U : Set ℂ)
    (hg : ∀ i ∈ s, DiffContOnCl ℂ (g i) U) :
    DiffContOnCl ℂ (fun z => ∑ i ∈ s, g i z) U := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using diffContOnCl_const (c := (0 : ℂ)) (s := U)
  | insert a s ha ih =>
    have hg' : (fun z => ∑ i ∈ insert a s, g i z) = fun z => g a z + ∑ i ∈ s, g i z := by
      ext z; exact Finset.sum_insert ha
    rw [hg']
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- `Theorem A.2` (`⋆_HP`): Exact Master Contour Identity on `|z| = ρ0` for any `w ∈ ball 0 ρ0`,
`w ≠ 0`. -/
private lemma master_contour_identity {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (B : Fin (d + 1) → Polynomial ℂ) (hB : ∀ j, (B j).natDegree < m j)
    (F : Fin (d + 1) → ℂ → ℂ) (hF : ∀ j, DiffContOnCl ℂ (F j) (ball 0 ρ0))
    (hcong : ∀ k < ∑ c, m c,
      iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), F j z * Complex.exp ((j : ℂ) * z)) 0 = 0)
    (l : Fin (d + 1)) {w : ℂ} (hw : w ∈ ball 0 ρ0) (hw0 : w ≠ 0) :
    (B l).eval w = F l w - (2 * π * I : ℂ)⁻¹ *
      ∮ z in C(0, ρ0),
        (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
          F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
          (z ^ (∑ c, m c) * (z - w)) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm 0).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  have h0nhds : ball (0 : ℂ) ρ0 ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hρ0)
  have hF_smooth : ∀ j, ContDiffAt ℂ Mtot (F j) 0 := fun j =>
    ((hF j).differentiableOn.contDiffOn isOpen_ball |>.contDiffAt h0nhds).of_le le_top
  let P : Fin (d + 1) → Polynomial ℂ := fun a =>
    ∑ j : Fin (d + 1), B j * mahlerN m j a
  have hP_deg : ∀ a, (P a).natDegree < Mtot := by
    intro a
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hMtot, fun j _ => ?_⟩
    have h1 := hB j
    have h2 := mahlerN_natDegree_le m hm j a
    have hmj : 1 ≤ m j := hm j
    have hle : m j ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    refine Polynomial.natDegree_mul_le.trans_lt ?_
    dsimp only [Mtot] at hle ⊢
    by_cases hja : j = a
    · rw [if_pos hja] at h2; omega
    · rw [if_neg hja] at h2; omega
  let H : Fin (d + 1) → ℂ → ℂ := fun a z =>
    (P a).eval z - ∑ j : Fin (d + 1), F j z * (mahlerN m j a).eval z
  have hH_dc : ∀ a, DiffContOnCl ℂ (H a) (ball 0 ρ0) := by
    intro a
    refine DiffContOnCl.sub (P a).differentiable.diffContOnCl ?_
    refine diffContOnCl_finset_sum Finset.univ _ _ fun j _ => ?_
    refine ⟨(hF j).differentiableOn.mul (mahlerN m j a).differentiable.differentiableOn, ?_⟩
    rw [closure_ball 0 hρ0.ne']
    exact (hF j).continuousOn_ball.mul (mahlerN m j a).continuous.continuousOn
  have hH_deriv : ∀ a, ∀ k < Mtot, iteratedDeriv k (H a) 0 = 0 := by
    intro a k hk
    let err : ℂ → ℂ := fun z =>
      ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
        ∑ j : Fin (d + 1), F j z * Complex.exp ((j : ℂ) * z)
    have herr_smooth : ContDiffAt ℂ Mtot err 0 := by
      refine ContDiffAt.sub ?_ ?_
      · refine ContDiffAt.sum fun j _ => ?_
        exact (contDiffAt_poly_eval _ Mtot 0).mul (contDiffAt_cexp_const_mul (j : ℂ) Mtot 0)
      · refine ContDiffAt.sum fun j _ => ?_
        exact (hF_smooth j).mul (contDiffAt_cexp_const_mul (j : ℂ) Mtot 0)
    have hHa_eq : H a = fun z =>
        (∑ j : Fin (d + 1), (B j).eval z *
          ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) -
        (∑ j : Fin (d + 1), F j z *
          ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) +
        err z * (mahlerN m 0 a).eval z := by
      ext z
      have h1 :
          (∑ j : Fin (d + 1), (B j).eval z *
            ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) -
          (∑ j : Fin (d + 1), F j z *
            ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) +
          err z * (mahlerN m 0 a).eval z =
          ∑ j : Fin (d + 1),
            ((B j).eval z * (mahlerN m j a).eval z - F j z * (mahlerN m j a).eval z) := by
        simp only [err, sub_mul, Finset.sum_mul]
        simp_rw [← Finset.sum_sub_distrib]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simpa [H, P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Finset.sum_sub_distrib] using
        h1.symm
    rw [hHa_eq]
    have hs1 : ContDiffAt ℂ k (fun z : ℂ => ∑ j : Fin (d + 1), (B j).eval z *
        ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul (contDiffAt_mahlerN_sub m j a k 0)
    have hs2 : ContDiffAt ℂ k (fun z : ℂ => ∑ j : Fin (d + 1), F j z *
        ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact ((hF_smooth j).of_le (by exact_mod_cast hk.le)).mul (contDiffAt_mahlerN_sub m j a k 0)
    have hs3 : ContDiffAt ℂ k (fun z : ℂ => err z * (mahlerN m 0 a).eval z) 0 :=
      (herr_smooth.of_le (by exact_mod_cast hk.le)).mul (contDiffAt_poly_eval _ k 0)
    rw [iteratedDeriv_fun_add (hs1.sub hs2) hs3, iteratedDeriv_fun_sub hs1 hs2]
    have hterm1 : iteratedDeriv k (fun z : ℂ => ∑ j : Fin (d + 1), (B j).eval z *
        ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) 0 = 0 := by
      rw [iteratedDeriv_fun_sum (fun j _ =>
        (contDiffAt_poly_eval _ k 0).mul (contDiffAt_mahlerN_sub m j a k 0))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show (fun z => (B j).eval z *
          ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) =
          (fun z => ((mahlerN m j a).eval z -
            (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) * (B j).eval z) by
        ext z; ring]
      exact iteratedDeriv_mul_eq_zero_of_lt (contDiffAt_mahlerN_sub m j a Mtot 0)
        (contDiffAt_poly_eval _ Mtot 0)
        (fun s hs => iteratedDeriv_mahlerN_sub_zero m hm j a hs) hk
    have hterm2 : iteratedDeriv k (fun z : ℂ => ∑ j : Fin (d + 1), F j z *
        ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) 0 = 0 := by
      rw [iteratedDeriv_fun_sum (fun j _ =>
        ((hF_smooth j).of_le (by exact_mod_cast hk.le)).mul (contDiffAt_mahlerN_sub m j a k 0))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show (fun z => F j z *
          ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z))) =
          (fun z => ((mahlerN m j a).eval z -
            (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) * F j z) by
        ext z; ring]
      exact iteratedDeriv_mul_eq_zero_of_lt (contDiffAt_mahlerN_sub m j a Mtot 0) (hF_smooth j)
        (fun s hs => iteratedDeriv_mahlerN_sub_zero m hm j a hs) hk
    have hterm3 : iteratedDeriv k (fun z : ℂ => err z * (mahlerN m 0 a).eval z) 0 = 0 :=
      iteratedDeriv_mul_eq_zero_of_lt herr_smooth (contDiffAt_poly_eval _ Mtot 0) hcong hk
    rw [hterm1, hterm2, hterm3, sub_zero, add_zero]
  have hPa_eq : ∀ a : Fin (d + 1),
      (P a).eval w = ∑ j : Fin (d + 1), F j w * (mahlerN m j a).eval w -
        w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
          (∑ j : Fin (d + 1), F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w))) := by
    intro a
    have hcauchy := cauchy_truncation_eq hMtot hρ0 (hH_dc a) (hH_deriv a) hw
    have hint1 : CircleIntegrable (fun z : ℂ => (P a).eval z / (z ^ Mtot * (z - w))) 0 ρ0 := by
      refine ContinuousOn.circleIntegrable hρ0.le fun z hz => ?_
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by
        intro h; subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw
        linarith)
      exact ((P a).continuous.continuousAt.div
        ((continuousAt_id.pow Mtot).mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero (pow_ne_zero Mtot hz0) hzw)).continuousWithinAt
    have hint2 : CircleIntegrable
        (fun z : ℂ => (∑ j : Fin (d + 1), F j z * (mahlerN m j a).eval z) /
          (z ^ Mtot * (z - w))) 0 ρ0 := by
      refine ContinuousOn.circleIntegrable hρ0.le fun z hz => ?_
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by
        intro h; subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw
        linarith)
      have hnum : ContinuousOn (fun z : ℂ => ∑ j, F j z * (mahlerN m j a).eval z)
          (sphere 0 ρ0) :=
        continuousOn_finsetSum _ fun j _ =>
          ((hF j).continuousOn_ball.mono sphere_subset_closedBall).mul
            (mahlerN m j a).continuous.continuousOn
      exact (hnum z hz).div ((continuousAt_id.pow Mtot).mul
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
        (mul_ne_zero (pow_ne_zero Mtot hz0) hzw)
    have hsplit : (∮ z in C(0, ρ0), H a z / (z ^ Mtot * (z - w))) =
        (∮ z in C(0, ρ0), (P a).eval z / (z ^ Mtot * (z - w))) -
          ∮ z in C(0, ρ0), (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)) := by
      rw [← circleIntegral.integral_sub hint1 hint2]
      refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
      simp only [H, sub_div]
    have hp0 := circleIntegral_poly_div_pow_sub_eq_zero (hP_deg a) hρ0 hw
    rw [hsplit, hp0, zero_sub, mul_neg, mul_neg] at hcauchy
    dsimp only [H] at hcauchy
    linear_combination hcauchy
  have hNM_w : ∀ j : Fin (d + 1),
      ∑ a : Fin (d + 1), (mahlerN m j a).eval w * (hermiteM m a l).eval w =
        if j = l then w ^ Mtot else 0 := by
    intro j
    have h := congr_arg (fun p => Polynomial.eval w p) (mahlerN_mul_hermiteM m hm j l)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
    rw [h]
    dsimp only [Mtot]
    split_ifs <;> simp
  have hsum_w : w ^ Mtot * (B l).eval w =
      w ^ Mtot * (F l w - (2 * π * I : ℂ)⁻¹ *
        ∮ z in C(0, ρ0),
          (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
            F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
            (z ^ Mtot * (z - w))) := by
    have hLHS : ∑ a : Fin (d + 1), (P a).eval w * (hermiteM m a l).eval w =
        w ^ Mtot * (B l).eval w := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin (d + 1),
          ∑ a : Fin (d + 1), (B j).eval w * (mahlerN m j a).eval w * (hermiteM m a l).eval w =
            (B j).eval w *
              ∑ a : Fin (d + 1), (mahlerN m j a).eval w * (hermiteM m a l).eval w := by
        intro j
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [hterm, hNM_w]
      simp [mul_comm]
    have hRHS1 : ∑ a : Fin (d + 1),
        (∑ j : Fin (d + 1), F j w * (mahlerN m j a).eval w) * (hermiteM m a l).eval w =
        w ^ Mtot * F l w := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin (d + 1),
          ∑ a : Fin (d + 1), F j w * (mahlerN m j a).eval w * (hermiteM m a l).eval w =
            F j w * ∑ a : Fin (d + 1), (mahlerN m j a).eval w * (hermiteM m a l).eval w := by
        intro j
        simp_rw [mul_assoc, ← Finset.mul_sum]
      simp_rw [hterm, hNM_w]
      simp [mul_comm]
    have hint_a : ∀ a : Fin (d + 1),
        CircleIntegrable
          (fun z : ℂ => (hermiteM m a l).eval w *
            ((∑ j : Fin (d + 1), F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w))))
          0 ρ0 := by
      intro a
      refine CircleIntegrable.const_smul ?_
      refine ContinuousOn.circleIntegrable hρ0.le fun z hz => ?_
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact hρ0.ne hz
      have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by
        intro h; subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw
        linarith)
      have hnum : ContinuousOn (fun z : ℂ => ∑ j, F j z * (mahlerN m j a).eval z)
          (sphere 0 ρ0) :=
        continuousOn_finsetSum _ fun j _ =>
          ((hF j).continuousOn_ball.mono sphere_subset_closedBall).mul
            (mahlerN m j a).continuous.continuousOn
      exact (hnum z hz).div ((continuousAt_id.pow Mtot).mul
        (continuousAt_id.sub continuousAt_const)).continuousWithinAt
        (mul_ne_zero (pow_ne_zero Mtot hz0) hzw)
    have hRHS2 :
        ∑ a : Fin (d + 1), (w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
          (∑ j : Fin (d + 1), F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) *
          (hermiteM m a l).eval w =
        w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
          (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
            F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
            (z ^ Mtot * (z - w))) := by
      have h1 : ∀ a,
          (w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
            (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) *
            (hermiteM m a l).eval w =
          w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
            (hermiteM m a l).eval w *
              ((∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) := by
        intro a
        rw [circleIntegral.integral_const_mul]
        ring
      simp_rw [h1, ← Finset.mul_sum, ← circleIntegral.integral_fun_sum (fun a _ => hint_a a)]
      congr 2
      refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
      simp only [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    calc
      w ^ Mtot * (B l).eval w
        = ∑ a : Fin (d + 1), (P a).eval w * (hermiteM m a l).eval w := hLHS.symm
      _ = ∑ a : Fin (d + 1),
            (∑ j, F j w * (mahlerN m j a).eval w -
              w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
                (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) *
            (hermiteM m a l).eval w := by
          refine Finset.sum_congr rfl fun a _ => by rw [hPa_eq a]
      _ = (∑ a, (∑ j, F j w * (mahlerN m j a).eval w) * (hermiteM m a l).eval w) -
            (∑ a, (w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
              (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) *
              (hermiteM m a l).eval w) := by
          simp only [sub_mul, Finset.sum_sub_distrib]
      _ = w ^ Mtot * F l w -
            w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
              (∑ a, ∑ j, F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
                (z ^ Mtot * (z - w))) := by
          rw [hRHS1, hRHS2]
      _ = w ^ Mtot * (F l w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
            (∑ a, ∑ j, F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
              (z ^ Mtot * (z - w))) := by ring
  exact mul_left_cancel₀ (pow_ne_zero Mtot hw0) hsum_w

/-! ## Section 4: Repaired Finite-Difference Laurent Product Bounds (`Lemma A.3`) -/

private lemma sum_neg_one_pow_mul_choose_mul_choose (p n d : ℕ) :
    ∑ u ∈ Finset.range (p + 1),
      (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * (((n + u).choose d : ℕ) : ℂ) =
      if p ≤ d then (n.choose (d - p) : ℂ) else 0 := by
  induction p generalizing n d with
  | zero =>
    simp
  | succ p ih =>
    have hsplit :
        ∑ u ∈ Finset.range (p + 2),
          (-1 : ℂ) ^ (p + 1 - u) * ((p + 1).choose u : ℂ) * (((n + u).choose d : ℕ) : ℂ) =
          (∑ u ∈ Finset.range (p + 1),
            (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * ((((n + 1) + u).choose d : ℕ) : ℂ)) -
          (∑ u ∈ Finset.range (p + 1),
            (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * (((n + u).choose d : ℕ) : ℂ)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
        pow_zero, one_mul, Nat.sub_zero, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
        pow_zero, one_mul, Nat.sub_zero, add_zero]
      have hmid :
          ∑ i ∈ Finset.range p,
            (-1 : ℂ) ^ (p + 1 - (i + 1)) * ((p + 1).choose (i + 1) : ℂ) *
              (((n + (i + 1)).choose d : ℕ) : ℂ) =
          (∑ i ∈ Finset.range p,
            (-1 : ℂ) ^ (p - i) * (p.choose i : ℂ) * (((n + (i + 1)).choose d : ℕ) : ℂ)) -
          (∑ i ∈ Finset.range p,
            (-1 : ℂ) ^ (p - (i + 1)) * (p.choose (i + 1) : ℂ) *
              (((n + (i + 1)).choose d : ℕ) : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hip : i < p := Finset.mem_range.mp hi
        have hp1 : (-1 : ℂ) ^ (p + 1 - (i + 1)) = (-1 : ℂ) ^ (p - i) := by
          rw [Nat.succ_sub_succ]
        have hneg : (-1 : ℂ) ^ (p - i) = - (-1 : ℂ) ^ (p - (i + 1)) := by
          rw [show p - i = (p - (i + 1)) + 1 by omega, pow_succ]
          ring
        rw [hp1, Nat.choose_succ_succ', Nat.cast_add, add_comm (p.choose i : ℂ)]
        linear_combination (p.choose (i + 1) : ℂ) * (((n + (i + 1)).choose d : ℕ) : ℂ) * hneg
      rw [hmid]
      have hpow1 : (-1 : ℂ) ^ (p + 1) = - (-1 : ℂ) ^ p := by rw [pow_succ]; ring
      have hsub_eq : ∑ i ∈ Finset.range p,
          (-1 : ℂ) ^ (p - i) * (p.choose i : ℂ) * (((n + 1 + i).choose d : ℕ) : ℂ) =
          ∑ i ∈ Finset.range p,
            (-1 : ℂ) ^ (p - i) * (p.choose i : ℂ) * (((n + (i + 1)).choose d : ℕ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show n + 1 + i = n + (i + 1) by omega]
      rw [hpow1, hsub_eq, show n + 1 + p = n + (p + 1) by omega]
      ring
    rw [hsplit]
    rcases d with _ | d
    · simp
    · have hdiff :
          (∑ u ∈ Finset.range (p + 1),
            (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * ((((n + 1) + u).choose (d + 1) : ℕ) : ℂ)) -
          (∑ u ∈ Finset.range (p + 1),
            (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * (((n + u).choose (d + 1) : ℕ) : ℂ)) =
          ∑ u ∈ Finset.range (p + 1),
            (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * (((n + u).choose d : ℕ) : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [show n + 1 + u = (n + u) + 1 by omega, Nat.choose_succ_succ', Nat.cast_add]
        ring
      rw [hdiff, ih n d]
      by_cases hpd : p ≤ d
      · rw [if_pos hpd, if_pos (Nat.succ_le_succ hpd), Nat.succ_sub_succ]
      · rw [if_neg hpd, if_neg (by omega)]

private lemma eight_mul_choose_le_three_mul_two_pow :
    ∀ k ≥ 3, ∀ p : ℕ, 8 * k.choose p ≤ 3 * 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro p
    rcases p with _ | _ | _ | _ | p <;> simp [Nat.choose_eq_zero_of_lt]
  | succ k hk ih =>
    intro p
    rcases p with _ | p
    · have hpow : 8 ≤ 3 * 2 ^ (k + 1) := by
        have h3 : (2 ^ 3 : ℕ) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simpa using hpow
    · rw [Nat.choose_succ_succ', mul_add, pow_succ]
      linarith [ih p, ih (p + 1)]

private noncomputable def geomPoly (M : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range M, Polynomial.X ^ r

private lemma coeff_geomPoly {M r : ℕ} :
    (geomPoly M).coeff r = if r < M then 1 else 0 := by
  simp only [geomPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma coeff_geomPoly_pow_le {M p b : ℕ} (hp : 1 ≤ p) :
    ((geomPoly M) ^ p).coeff b ≤ (((p + b - 1).choose b : ℕ) : ℝ) := by
  induction p, hp using Nat.le_induction generalizing b with
  | base =>
    rw [pow_one, coeff_geomPoly]
    simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one]
    split_ifs <;> norm_num
  | succ p hp ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((geomPoly M) ^ p).coeff i * (geomPoly M).coeff j)]
    calc
      ∑ i ∈ Finset.range (b + 1), ((geomPoly M) ^ p).coeff i * (geomPoly M).coeff (b - i)
        ≤ ∑ i ∈ Finset.range (b + 1), (((p + i - 1).choose i : ℕ) : ℝ) * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul (ih) ?_ (by rw [coeff_geomPoly]; split_ifs <;> norm_num)
            (Nat.cast_nonneg _)
          rw [coeff_geomPoly]
          split_ifs <;> norm_num
      _ = ∑ i ∈ Finset.range (b + 1), (((i + (p - 1)).choose i : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_one, show p + i - 1 = i + (p - 1) by omega]
      _ = (((p + b).choose b : ℕ) : ℝ) := by
          norm_cast
          clear ih
          induction b with
          | zero => simp
          | succ b ihb =>
            rw [Finset.sum_range_succ, ihb]
            have hexp1 : b + 1 + (p - 1) = p + b := by omega
            have hexp2 : p + (b + 1) = (p + b) + 1 := by omega
            rw [hexp1, hexp2, Nat.choose_succ_succ', add_comm ((p + b).choose b)]
      _ = (((p + 1 + b - 1).choose b : ℕ) : ℝ) := by
          rw [show p + 1 + b - 1 = p + b by omega]

private lemma coeff_geomPoly_pow_succ_le {M p b : ℕ} :
    ((geomPoly M) ^ (p + 1)).coeff b ≤ (((p + b).choose b : ℕ) : ℝ) := by
  have h := coeff_geomPoly_pow_le (M := M) (p := p + 1) (b := b) (by omega)
  simpa only [Nat.add_sub_assoc (by omega : 1 ≤ p + 1), Nat.add_sub_self_right,
    show p + 1 + b - 1 = p + b by omega] using h

private lemma nat_mul_choose_succ (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  by_cases hkn : k ≤ n
  · have hpos : 0 < k.factorial * (n - k).factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have h1 : (n + 1) * n.choose k * (k.factorial * (n - k).factorial) =
        (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
    rw [h1, Nat.choose_mul_factorial_mul_factorial hkn, ← Nat.factorial_succ]
    have h2 : (k + 1) * (n + 1).choose (k + 1) * (k.factorial * (n - k).factorial) =
        (n + 1).choose (k + 1) * (k + 1).factorial * ((n + 1) - (k + 1)).factorial := by
      rw [Nat.succ_sub_succ, Nat.factorial_succ]
      ring
    rw [h2, Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)]
  · have hnk : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hnk),
      mul_zero, mul_zero]

private lemma diag_comb_sum_le {k D m : ℕ} (hk : 2 ≤ k) :
    ∑ p ∈ Finset.range k,
      (if p = 0 then (0 : ℝ)
      else ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) *
        (D : ℝ) ^ p * (m : ℝ) ^ (k - p)) ≤
      (3 / 32 : ℝ) * (2 * ((D + m : ℕ) : ℝ)) ^ k := by
  by_cases hk2 : k = 2
  · subst hk2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, zero_add, one_ne_zero, Nat.sub_self, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one,
      show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_add]
    have hdm : 4 * (D : ℝ) * (m : ℝ) ≤ ((D : ℝ) + (m : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((D : ℝ) - (m : ℝ))]
    have hmul2 : (2 * ((D : ℝ) + (m : ℝ))) ^ 2 = 4 * ((D : ℝ) + (m : ℝ)) ^ 2 := by ring
    have hpos : (0 : ℝ) ≤ (D : ℝ) * (m : ℝ) := by positivity
    linarith
  · have hk3 : 3 ≤ k := by omega
    have hterm : ∀ p ∈ Finset.range k,
        (if p = 0 then (0 : ℝ)
        else ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) *
          (D : ℝ) ^ p * (m : ℝ) ^ (k - p)) ≤
          (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) := by
      intro p hp
      have hpk : p < k := Finset.mem_range.mp hp
      by_cases hp0 : p = 0
      · rw [if_pos hp0]
        positivity
      · rw [if_neg hp0]
        have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        have h1 : k * (k - 1).choose (p - 1) = p * k.choose p := by
          have hs := nat_mul_choose_succ (k - 1) (p - 1)
          rwa [show k - 1 + 1 = k by omega, show p - 1 + 1 = p by omega] at hs
        have h2 : k * (k - 1).choose p = (k - p) * k.choose p := by
          have hs := nat_mul_choose_succ (k - 1) (k - 1 - p)
          have hsym1 : (k - 1).choose (k - 1 - p) = (k - 1).choose p :=
            Nat.choose_symm (by omega)
          have hsym2 : k.choose (k - p) = k.choose p := Nat.choose_symm (by omega)
          rw [show k - 1 + 1 = k by omega, show k - 1 - p + 1 = k - p by omega,
            hsym1, hsym2] at hs
          exact hs
        have h4 : 4 * (p * (k - p)) ≤ k * k := by
          zify [hp1, hpk.le]
          nlinarith [sq_nonneg ((p : ℤ) - ((k : ℤ) - p))]
        have h8 : 8 * k.choose p ≤ 3 * 2 ^ k :=
          eight_mul_choose_le_three_mul_two_pow k hk3 p
        have hnat_mul :
            (k * k) * (32 * ((k - 1).choose p * (k - 1).choose (p - 1))) ≤
              (k * k) * (3 * 2 ^ k * k.choose p) := by
          calc
            (k * k) * (32 * ((k - 1).choose p * (k - 1).choose (p - 1)))
              = 32 * ((k * (k - 1).choose (p - 1)) * (k * (k - 1).choose p)) := by ring
            _ = 32 * ((p * k.choose p) * ((k - p) * k.choose p)) := by rw [h1, h2]
            _ = (4 * (p * (k - p))) * (8 * k.choose p) * k.choose p := by ring
            _ ≤ (k * k) * (3 * 2 ^ k) * k.choose p := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h8)
            _ = (k * k) * (3 * 2 ^ k * k.choose p) := by ring
        have hnat : 32 * ((k - 1).choose p * (k - 1).choose (p - 1)) ≤
            3 * 2 ^ k * k.choose p :=
          Nat.le_of_mul_le_mul_left hnat_mul (by positivity)
        have hreal : ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) ≤
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) := by
          have hr : (32 : ℝ) * (((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ)) ≤
              3 * 2 ^ k * ((k.choose p : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hdm : 0 ≤ (D : ℝ) ^ p * (m : ℝ) ^ (k - p) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hreal hdm
    calc
      ∑ p ∈ Finset.range k,
          (if p = 0 then (0 : ℝ)
          else ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) *
            (D : ℝ) ^ p * (m : ℝ) ^ (k - p))
        ≤ ∑ p ∈ Finset.range k,
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.range (k + 1),
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) := by
          rw [Finset.sum_range_succ]
          refine le_add_of_nonneg_right ?_
          positivity
      _ = (3 / 32 : ℝ) * 2 ^ k *
            ∑ p ∈ Finset.range (k + 1), (D : ℝ) ^ p * (m : ℝ) ^ (k - p) * (k.choose p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = (3 / 32 : ℝ) * (2 * ((D + m : ℕ) : ℝ)) ^ k := by
          rw [← add_pow (D : ℝ) (m : ℝ) k, Nat.cast_add, mul_pow]
          ring

private lemma offdiag_comb_sum_le (s D m : ℕ) :
    ∑ p ∈ Finset.range (s + 1),
      ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) ≤
      (2 * ((D + m : ℕ) : ℝ)) ^ s := by
  have hterm : ∀ p ∈ Finset.range (s + 1),
      ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) ≤
        (2 : ℝ) ^ s * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) * ((s.choose p : ℕ) : ℝ) := by
    intro p _
    have hch : s.choose p ≤ 2 ^ s := by
      calc
        s.choose p ≤ ∑ i ∈ Finset.range (s + 1), s.choose i :=
          if hp : p ∈ Finset.range (s + 1) then
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
          else by
            rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range, not_lt] at hp; omega)]
            exact Nat.zero_le _
        _ = 2 ^ s := Nat.sum_range_choose s
    have hchr : ((s.choose p : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hch
    have hnonneg : 0 ≤ ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) := by positivity
    calc
      ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p)
        = ((s.choose p : ℕ) : ℝ) * (((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p)) := by
          ring
      _ ≤ (2 : ℝ) ^ s * (((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p)) :=
          mul_le_mul_of_nonneg_right hchr hnonneg
      _ = (2 : ℝ) ^ s * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) * ((s.choose p : ℕ) : ℝ) := by ring
  calc
    ∑ p ∈ Finset.range (s + 1),
        ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p)
      ≤ ∑ p ∈ Finset.range (s + 1),
          (2 : ℝ) ^ s * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) * ((s.choose p : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ s *
          ∑ p ∈ Finset.range (s + 1), (D : ℝ) ^ p * (m : ℝ) ^ (s - p) * ((s.choose p : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ = (2 * ((D + m : ℕ) : ℝ)) ^ s := by
        rw [← add_pow (D : ℝ) (m : ℝ) s, Nat.cast_add, mul_pow]

/-! ### Bivariate Polynomial Evaluation & Truncated Congruence -/

private noncomputable def hpHomogEval (mEff nEff s : ℕ) (P : Polynomial (Polynomial ℂ)) : ℂ :=
  ∑ p ∈ Finset.range (s + 1),
    (P.coeff p).coeff (s - p) *
      if p ≤ mEff then
        (((nEff + (s - p)).factorial : ℕ) : ℂ) / (((mEff - p).factorial : ℕ) : ℂ)
      else 0

private lemma hpHomogEval_add (mEff nEff s : ℕ) (P₁ P₂ : Polynomial (Polynomial ℂ)) :
    hpHomogEval mEff nEff s (P₁ + P₂) =
      hpHomogEval mEff nEff s P₁ + hpHomogEval mEff nEff s P₂ := by
  simp only [hpHomogEval, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma hpHomogEval_zero (mEff nEff s : ℕ) : hpHomogEval mEff nEff s 0 = 0 := by
  simp [hpHomogEval]

private lemma hpHomogEval_sum {ι : Type*} (mEff nEff s : ℕ) (t : Finset ι)
    (f : ι → Polynomial (Polynomial ℂ)) :
    hpHomogEval mEff nEff s (∑ i ∈ t, f i) = ∑ i ∈ t, hpHomogEval mEff nEff s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hpHomogEval_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hpHomogEval_add, ih]

private lemma hpHomogEval_smul_C (mEff nEff s : ℕ) (c : ℂ) (P : Polynomial (Polynomial ℂ)) :
    hpHomogEval mEff nEff s (Polynomial.C (Polynomial.C c) * P) =
      c * hpHomogEval mEff nEff s P := by
  simp only [hpHomogEval, Polynomial.coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma hpHomogEval_congr_mod {mEff nEff s : ℕ} {P₁ P₂ : Polynomial (Polynomial ℂ)}
    (h : ∀ p ≤ mEff, P₁.coeff p = P₂.coeff p) :
    hpHomogEval mEff nEff s P₁ = hpHomogEval mEff nEff s P₂ := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpm : p ≤ mEff
  · rw [if_pos hpm, h p hpm]
  · simp [hpm]

private lemma hpHomogEval_monomial (mEff nEff s p q : ℕ) (c : ℂ) :
    hpHomogEval mEff nEff s (Polynomial.C (Polynomial.C c * Polynomial.X ^ q) * Polynomial.X ^ p) =
      if p + q = s then
        c * if p ≤ mEff then (((nEff + q).factorial : ℕ) : ℂ) /
          (((mEff - p).factorial : ℕ) : ℂ) else 0
      else 0 := by
  simp only [hpHomogEval, Polynomial.coeff_C_mul_X_pow]
  by_cases hpq : p + q = s
  · rw [if_pos hpq, Finset.sum_eq_single p]
    · rw [if_pos rfl, show s - p = q by omega, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_pos rfl, mul_one]
    · intro p' _ hpne
      rw [if_neg hpne, Polynomial.coeff_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hpq]
    refine Finset.sum_eq_zero fun p' hp' => ?_
    have hp's : p' ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp')
    by_cases heq : p' = p
    · subst heq
      rw [if_pos rfl, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega),
        mul_zero, zero_mul]
    · rw [if_neg heq, Polynomial.coeff_zero, zero_mul]

private lemma hpHomogEval_sub_pow_mul_pow (mEff nEff s a b : ℕ) (hmn : mEff ≤ nEff + s) :
    hpHomogEval mEff nEff s ((Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ b) =
      if a + b = s then
        (-1 : ℂ) ^ a * (((nEff + s - mEff).factorial : ℕ) : ℂ) *
          if a ≤ nEff + s - mEff then
            ((nEff.choose (nEff + s - mEff - a) : ℕ) : ℂ)
          else 0
      else 0 := by
  have hsub : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) ^ a *
      Polynomial.X ^ b =
      ∑ u ∈ Finset.range (a + 1),
        Polynomial.C (Polynomial.C ((-1 : ℂ) ^ (a - u) * (a.choose u : ℂ)) *
          Polynomial.X ^ (a - u)) * Polynomial.X ^ (u + b) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hpow : (-Polynomial.C (Polynomial.X : Polynomial ℂ)) ^ (a - u) =
        Polynomial.C (Polynomial.C ((-1 : ℂ) ^ (a - u)) * Polynomial.X ^ (a - u)) := by
      have hneg : -(Polynomial.C (Polynomial.X : Polynomial ℂ)) =
          Polynomial.C (-Polynomial.X : Polynomial ℂ) := by simp
      have hinner : (-Polynomial.X : Polynomial ℂ) ^ (a - u) =
          Polynomial.C ((-1 : ℂ) ^ (a - u)) * Polynomial.X ^ (a - u) := by
        rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X by simp,
          mul_pow, ← Polynomial.C_pow]
      rw [hneg, ← map_pow, hinner]
    rw [hpow]
    have hch : ((a.choose u : ℕ) : Polynomial (Polynomial ℂ)) =
        Polynomial.C (Polynomial.C (a.choose u : ℂ)) := by simp
    rw [hch]
    simp only [map_mul]
    rw [pow_add]
    ring
  rw [hsub, hpHomogEval_sum]
  by_cases hab : a + b = s
  · rw [if_pos hab]
    set d : ℕ := nEff + s - mEff
    have hterm : ∀ u ∈ Finset.range (a + 1),
        hpHomogEval mEff nEff s
          (Polynomial.C (Polynomial.C ((-1 : ℂ) ^ (a - u) * (a.choose u : ℂ)) *
            Polynomial.X ^ (a - u)) * Polynomial.X ^ (u + b)) =
          (-1 : ℂ) ^ a * (d.factorial : ℂ) *
            ((-1 : ℂ) ^ u * (a.choose u : ℂ) * (((nEff + (a - u)).choose d : ℕ) : ℂ)) := by
      intro u hu
      have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [hpHomogEval_monomial, if_pos (by omega)]
      by_cases hub : u + b ≤ mEff
      · rw [if_pos hub]
        have hdv : d + (mEff - (u + b)) = nEff + (a - u) := by omega
        have hdle : d ≤ nEff + (a - u) := by omega
        have hfac := Nat.choose_mul_factorial_mul_factorial hdle
        have hsubd : nEff + (a - u) - d = mEff - (u + b) := by omega
        rw [hsubd] at hfac
        have hfacC : (((nEff + (a - u)).choose d : ℕ) : ℂ) * (d.factorial : ℂ) *
            (((mEff - (u + b)).factorial : ℕ) : ℂ) = (((nEff + (a - u)).factorial : ℕ) : ℂ) := by
          exact_mod_cast hfac
        have hmf0 : (((mEff - (u + b)).factorial : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hdiv : (((nEff + (a - u)).factorial : ℕ) : ℂ) /
            (((mEff - (u + b)).factorial : ℕ) : ℂ) =
            (d.factorial : ℂ) * (((nEff + (a - u)).choose d : ℕ) : ℂ) := by
          rw [← hfacC]
          field_simp [hmf0]
        rw [hdiv]
        have hsign : (-1 : ℂ) ^ (a - u) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ u := by
          calc
            (-1 : ℂ) ^ (a - u) = (-1 : ℂ) ^ (a - u) * ((-1 : ℂ) ^ u * (-1 : ℂ) ^ u) := by
              rw [← mul_pow]; norm_num
            _ = ((-1 : ℂ) ^ (a - u) * (-1 : ℂ) ^ u) * (-1 : ℂ) ^ u := by ring
            _ = (-1 : ℂ) ^ a * (-1 : ℂ) ^ u := by rw [← pow_add, Nat.sub_add_cancel hua]
        rw [hsign]
        ring
      · rw [if_neg hub, mul_zero]
        have hlt : nEff + (a - u) < d := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrefl : ∑ i ∈ Finset.range (a + 1),
        (-1 : ℂ) ^ (a - (a + 1 - 1 - i)) * (a.choose (a + 1 - 1 - i) : ℂ) *
          (((nEff + (a + 1 - 1 - i)).choose d : ℕ) : ℂ) =
        ∑ u ∈ Finset.range (a + 1),
          (-1 : ℂ) ^ u * (a.choose u : ℂ) * (((nEff + (a - u)).choose d : ℕ) : ℂ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hidx : a + 1 - 1 - u = a - u := by omega
      rw [hidx, Nat.sub_sub_self hua, Nat.choose_symm hua]
    rw [← hrefl, Finset.sum_range_reflect
      (fun v => (-1 : ℂ) ^ (a - v) * (a.choose v : ℂ) * (((nEff + v).choose d : ℕ) : ℂ)) (a + 1)]
    rw [sum_neg_one_pow_mul_choose_mul_choose a nEff d]
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [hpHomogEval_monomial, if_neg (by omega)]

private noncomputable def substUT : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.X - Polynomial.C Polynomial.X)

private lemma substUT_C_C (c : ℂ) :
    substUT (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
  simp [substUT]

private lemma substUT_C_X :
    substUT (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [substUT]

private lemma substUT_X :
    substUT Polynomial.X = Polynomial.X - Polynomial.C Polynomial.X := by
  simp [substUT]

private lemma hpHomogEval_substUT {mEff nEff s : ℕ} (H : Polynomial (Polynomial ℂ))
    (hmn : mEff ≤ nEff + s) :
    hpHomogEval mEff nEff s (substUT H) =
      ∑ a ∈ Finset.range (s + 1),
        ((H.coeff a).coeff (s - a)) *
          ((-1 : ℂ) ^ a * (((nEff + s - mEff).factorial : ℕ) : ℂ) *
            if a ≤ nEff + s - mEff then
              ((nEff.choose (nEff + s - mEff - a) : ℕ) : ℂ)
            else 0) := by
  let B : ℕ := max (H.natDegree + 1) (s + 1)
  let Q : ℕ := (Finset.sup (Finset.range B) fun a => (H.coeff a).natDegree) + s + 1
  have hH_PQ : H = ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range Q,
      Polynomial.C (Polynomial.C ((H.coeff a).coeff b) * Polynomial.X ^ b) *
        Polynomial.X ^ a := by
    apply Polynomial.ext
    intro a
    rw [Polynomial.finsetSum_coeff]
    by_cases ha : a ∈ Finset.range B
    · rw [Finset.sum_eq_single a]
      · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        apply Polynomial.ext
        intro b
        rw [Polynomial.finsetSum_coeff]
        by_cases hb : b ∈ Finset.range Q
        · rw [Finset.sum_eq_single b]
          · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
          · intro y _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
          · intro hnot; exact absurd hb hnot
        · rw [Finset.sum_eq_zero]
          · dsimp only [Q] at hb
            rw [Finset.mem_range, not_lt] at hb
            have hdeg : (H.coeff a).natDegree ≤
                Finset.sup (Finset.range B) (fun i => (H.coeff i).natDegree) :=
              Finset.le_sup (f := fun i => (H.coeff i).natDegree) ha
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          · intro y hy; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; subst h; exact hb hy)]
      · intro x _ hne
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
        intro y _; rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
      · intro hnot; exact absurd ha hnot
    · rw [Finset.sum_eq_zero]
      · dsimp only [B] at ha
        rw [Finset.mem_range, not_lt] at ha
        have hdeg : H.natDegree + 1 ≤ B := le_max_left _ _
        dsimp only [B] at hdeg
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x hx
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
        intro y _; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; subst h; exact ha hx)]
  have hsH : substUT H = ∑ a ∈ Finset.range B, ∑ b ∈ Finset.range Q,
      Polynomial.C (Polynomial.C ((H.coeff a).coeff b)) *
        ((Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ b) := by
    conv_lhs => rw [hH_PQ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, map_pow, substUT_C_C, substUT_C_X, substUT_X]
    ring
  rw [hsH, hpHomogEval_sum]
  have houter : ∀ a ∈ Finset.range B,
      hpHomogEval mEff nEff s (∑ b ∈ Finset.range Q,
        Polynomial.C (Polynomial.C ((H.coeff a).coeff b)) *
          ((Polynomial.X - Polynomial.C Polynomial.X) ^ a * Polynomial.X ^ b)) =
      if a ≤ s then
        ((H.coeff a).coeff (s - a)) *
          ((-1 : ℂ) ^ a * (((nEff + s - mEff).factorial : ℕ) : ℂ) *
            if a ≤ nEff + s - mEff then
              ((nEff.choose (nEff + s - mEff - a) : ℕ) : ℂ)
            else 0)
      else 0 := by
    intro a _
    rw [hpHomogEval_sum]
    by_cases has : a ≤ s
    · rw [if_pos has, Finset.sum_eq_single (s - a)]
      · rw [hpHomogEval_smul_C, hpHomogEval_sub_pow_mul_pow mEff nEff s a (s - a) hmn,
          if_pos (by omega)]
      · intro b _ hne
        rw [hpHomogEval_smul_C, hpHomogEval_sub_pow_mul_pow mEff nEff s a b hmn,
          if_neg (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega : s - a < Q)) hnot
    · rw [if_neg has]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hpHomogEval_smul_C, hpHomogEval_sub_pow_mul_pow mEff nEff s a b hmn,
        if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl houter, ← Finset.sum_filter]
  have hfilt : (Finset.range B).filter (fun a => a ≤ s) = Finset.range (s + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

/-! ### Majorization & `hermiteM * mahlerN` Coefficient Bounds (`Lemma A.3`) -/

private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    ((n.choose r : ℕ) : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
  have hnat : n.choose r * r.factorial ≤ n ^ r := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial n r)]
    exact Nat.descFactorial_le_pow n r
  exact_mod_cast hnat

private def IsMajorized (A : Polynomial (Polynomial ℂ)) (M : Polynomial (Polynomial ℝ)) : Prop :=
  ∀ a b : ℕ, ‖(A.coeff a).coeff b‖ ≤ (M.coeff a).coeff b

private lemma isMajorized_one :
    IsMajorized (1 : Polynomial (Polynomial ℂ)) (1 : Polynomial (Polynomial ℝ)) := by
  intro a b
  rcases a with _ | a <;> rcases b with _ | b <;> simp [Polynomial.coeff_one]

private lemma isMajorized_mul {A₁ A₂ : Polynomial (Polynomial ℂ)}
    {M₁ M₂ : Polynomial (Polynomial ℝ)}
    (h1 : IsMajorized A₁ M₁) (h2 : IsMajorized A₂ M₂) :
    IsMajorized (A₁ * A₂) (M₁ * M₂) := by
  intro a b
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h1 ij.1 uv.1) (h2 ij.2 uv.2) (norm_nonneg _)
    (le_trans (norm_nonneg _) (h1 ij.1 uv.1))

private lemma isMajorized_pow {A : Polynomial (Polynomial ℂ)} {M : Polynomial (Polynomial ℝ)}
    (h : IsMajorized A M) (n : ℕ) : IsMajorized (A ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using isMajorized_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact isMajorized_mul ih h

private lemma isMajorized_prod {ι : Type*} (s : Finset ι)
    (A : ι → Polynomial (Polynomial ℂ)) (M : ι → Polynomial (Polynomial ℝ))
    (h : ∀ c ∈ s, IsMajorized (A c) (M c)) :
    IsMajorized (∏ c ∈ s, A c) (∏ c ∈ s, M c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMajorized_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isMajorized_mul (h a (Finset.mem_insert_self a s))
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

private noncomputable def geomPolyC (x : ℂ) (K : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range K, Polynomial.C ((-x) ^ r) * Polynomial.X ^ r

private lemma coeff_geomPolyC {x : ℂ} {K r : ℕ} :
    (geomPolyC x K).coeff r = if r < K then (-x) ^ r else 0 := by
  simp only [geomPolyC, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma one_add_mul_geomPolyC (x : ℂ) (K : ℕ) {r : ℕ} (hr : r < K) :
    ((1 + Polynomial.C x * Polynomial.X) * geomPolyC x K).coeff r =
      if r = 0 then 1 else 0 := by
  rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rcases r with _ | r
  · rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, coeff_geomPolyC, if_pos hr]
    simp
  · rw [Polynomial.coeff_X_mul, coeff_geomPolyC, if_pos hr,
      coeff_geomPolyC, if_pos (by omega : r < K), if_neg (Nat.succ_ne_zero r)]
    rw [pow_succ']
    ring

private noncomputable def factorUT (x : ℂ) (K : ℕ) : Polynomial (Polynomial ℂ) :=
  1 - Polynomial.C (Polynomial.C x * geomPolyC x K) * Polynomial.X

private lemma coeff_factorUT {x : ℂ} {K a : ℕ} :
    (factorUT x K).coeff a =
      if a = 0 then 1 else if a = 1 then -Polynomial.C x * geomPolyC x K else 0 := by
  rw [factorUT, Polynomial.coeff_sub, Polynomial.coeff_one]
  rcases a with _ | _ | a
  · simp
  · rw [← pow_one (Polynomial.X : Polynomial (Polynomial ℂ)), Polynomial.coeff_C_mul_X_pow]
    simp
  · rw [← pow_one (Polynomial.X : Polynomial (Polynomial ℂ)), Polynomial.coeff_C_mul_X_pow]
    simp

private lemma isMajorized_geomPolyC {x : ℂ} (hx : ‖x‖ ≤ 1) (K : ℕ) :
    IsMajorized (Polynomial.C (geomPolyC x K)) (Polynomial.C (geomPoly K)) := by
  intro a b
  rcases a with _ | a
  · simp only [Polynomial.coeff_C_zero, coeff_geomPolyC, coeff_geomPoly]
    split_ifs
    · rw [norm_pow, norm_neg]
      exact pow_le_one₀ (norm_nonneg x) hx
    · simp
  · simp [Polynomial.coeff_C_succ]

private lemma isMajorized_factorUT {x : ℂ} (hx : ‖x‖ ≤ 1) (K : ℕ) :
    IsMajorized (factorUT x K) (1 + Polynomial.C (geomPoly K) * Polynomial.X) := by
  intro a b
  rw [coeff_factorUT]
  have h1c : (1 + Polynomial.C (geomPoly K) * Polynomial.X).coeff a =
      if a = 0 then 1 else if a = 1 then geomPoly K else 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one,
      ← pow_one (Polynomial.X : Polynomial (Polynomial ℝ)), Polynomial.coeff_C_mul_X_pow]
    rcases a with _ | _ | a <;> simp
  rw [h1c]
  rcases a with _ | _ | a
  · rw [if_pos rfl, if_pos rfl]
    rcases b with _ | b <;> simp [Polynomial.coeff_one]
  · rw [if_neg (Nat.succ_ne_zero 0), if_pos rfl, if_neg (Nat.succ_ne_zero 0), if_pos rfl]
    rw [show -Polynomial.C x = Polynomial.C (-x) by simp, Polynomial.coeff_C_mul, norm_mul,
      norm_neg, coeff_geomPolyC, coeff_geomPoly]
    split_ifs
    · rw [norm_pow, norm_neg]
      exact mul_le_one₀ hx (pow_nonneg (norm_nonneg x) b) (pow_le_one₀ (norm_nonneg x) hx)
    · simp
  · simp

private lemma coeff_mul_eq_of_coeff_eq_ring {R : Type*} [CommSemiring R]
    {N : ℕ} {f₁ f₂ g : Polynomial R} (hf : ∀ r < N, f₁.coeff r = f₂.coeff r)
    {r : ℕ} (hr : r < N) : (f₁ * g).coeff r = (f₂ * g).coeff r := by
  simp only [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hij' : ij.1 + ij.2 = r := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega)]

private lemma coeff_mul_eq_of_coeff_eq_ring_right {R : Type*} [CommSemiring R]
    {N : ℕ} {f g₁ g₂ : Polynomial R} (hg : ∀ r < N, g₁.coeff r = g₂.coeff r)
    {r : ℕ} (hr : r < N) : (f * g₁).coeff r = (f * g₂).coeff r := by
  rw [mul_comm f g₁, mul_comm f g₂]
  exact coeff_mul_eq_of_coeff_eq_ring hg hr

private lemma coeff_pow_eq_of_coeff_eq_ring {R : Type*} [CommSemiring R]
    {N : ℕ} {f₁ f₂ : Polynomial R} (hf : ∀ r < N, f₁.coeff r = f₂.coeff r)
    (n : ℕ) {r : ℕ} (hr : r < N) : (f₁ ^ n).coeff r = (f₂ ^ n).coeff r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_mul_eq_of_coeff_eq_ring (fun s hs => ih hs) hr).trans
      (coeff_mul_eq_of_coeff_eq_ring_right hf hr)

private lemma coeff_prod_eq_of_coeff_eq_ring {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (N : ℕ) (f₁ f₂ : ι → Polynomial R)
    (hf : ∀ c ∈ s, ∀ r < N, (f₁ c).coeff r = (f₂ c).coeff r) :
    ∀ r < N, (∏ c ∈ s, f₁ c).coeff r = (∏ c ∈ s, f₂ c).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r _; simp
  | insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeff_mul_eq_of_coeff_eq_ring (hf a (Finset.mem_insert_self a s)) hr).trans
      (coeff_mul_eq_of_coeff_eq_ring_right
        (ih fun c hc => hf c (Finset.mem_insert_of_mem hc)) hr)

private lemma coeff_finset_prod_eq_one_ring {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (N : ℕ) (f g : ι → Polynomial R)
    (hfg : ∀ c ∈ s, ∀ r < N, (f c * g c).coeff r = if r = 0 then 1 else 0) :
    ∀ r < N, ((∏ c ∈ s, f c) * (∏ c ∈ s, g c)).coeff r = if r = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _
    rcases r with _ | r <;> simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' := hfg a (Finset.mem_insert_self a s)
    have hs' := ih (fun c hc => hfg c (Finset.mem_insert_of_mem hc))
    have hre : (f a * ∏ c ∈ s, f c) * (g a * ∏ c ∈ s, g c) =
        (f a * g a) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c) := by ring
    rw [hre]
    have h1 : ∀ t < N, ((f a * g a) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c)).coeff t =
        ((1 : Polynomial R) * ((∏ c ∈ s, f c) * ∏ c ∈ s, g c)).coeff t := by
      intro t ht
      refine coeff_mul_eq_of_coeff_eq_ring (fun u hu => ?_) ht
      rw [ha' u hu]
      rcases u with _ | u <;> simp [Polynomial.coeff_one]
    rw [h1 r hr, one_mul, hs' r hr]

private noncomputable def liftT : Polynomial ℂ →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.C : ℂ →+* Polynomial ℂ)

private lemma liftT_coeff (f : Polynomial ℂ) (r : ℕ) :
    (liftT f).coeff r = Polynomial.C (f.coeff r) := by
  simp [liftT]

private lemma liftT_one : liftT (1 : Polynomial ℂ) = 1 := map_one liftT

private lemma substUT_C_poly (f : Polynomial ℂ) :
    substUT (Polynomial.C f) = liftT f := by
  apply Polynomial.ext
  intro r
  simp [substUT, liftT, Polynomial.coeff_map]

private lemma hermiteM_mul_mahlerN_cong_substUT {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (a j b : Fin (d + 1)) :
    let n : Fin (d + 1) → ℕ := fun c => m c + if c = a then 1 else 0
    let e : Fin (d + 1) → ℕ := fun c => m c - if c = b then 1 else 0
    let K : ℕ := n j
    let x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
    let P_ST : Polynomial (Polynomial ℂ) :=
      (∏ c ∈ Finset.univ.erase j,
          Polynomial.C ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c)) *
        liftT (∏ c ∈ Finset.univ.erase j,
          Polynomial.C (((j : ℂ) - (c : ℂ)) ^ n c) *
            hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
    ∀ (opt : Polynomial ℂ),
      (∀ c ∈ Finset.univ.erase j, e c ≤ n c) →
      (∀ r < K, (opt * ∏ c ∈ Finset.univ.erase j,
          (1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c)).coeff r =
        if r = 0 then 1 else 0) →
      ∀ p < K,
        (substUT (Polynomial.C opt * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c)).coeff p =
          P_ST.coeff p := by
  intro n e K x P_ST opt hle hopt p hp
  let D_c : Fin (d + 1) → Polynomial (Polynomial ℂ) := fun c =>
    liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ n c)
  let G_c : Fin (d + 1) → Polynomial (Polynomial ℂ) := fun c =>
    liftT (Polynomial.C (((j : ℂ) - (c : ℂ)) ^ n c) *
      hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
  let D : Polynomial (Polynomial ℂ) := ∏ c ∈ Finset.univ.erase j, D_c c
  let G : Polynomial (Polynomial ℂ) := ∏ c ∈ Finset.univ.erase j, G_c c
  let S_1 : Fin (d + 1) → Polynomial (Polynomial ℂ) := fun c =>
    Polynomial.C (1 + Polynomial.C (x c) * Polynomial.X)
  let S_c : Fin (d + 1) → Polynomial (Polynomial ℂ) := fun c =>
    Polynomial.C ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c)
  let Q_ST : Polynomial (Polynomial ℂ) :=
    substUT (Polynomial.C opt * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c)
  have hDG_c : ∀ c ∈ Finset.univ.erase j, ∀ r < K,
      (G_c c * D_c c).coeff r = if r = 0 then 1 else 0 := by
    intro c hc r hr
    have hcb : c ≠ j := Finset.ne_of_mem_erase hc
    have hδ : (j : ℂ) - (c : ℂ) ≠ 0 := by
      intro heq; apply hcb; ext
      exact Nat.cast_injective (sub_eq_zero.mp heq).symm
    have hprod_eq : G_c c * D_c c =
        liftT (hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K *
          (Polynomial.C ((j : ℂ) - (c : ℂ)) + Polynomial.X) ^ n c) := by
      simp only [G_c, D_c, ← map_mul]
      congr 1
      have hlin : (Polynomial.C ((j : ℂ) - (c : ℂ))) *
          (1 + Polynomial.C (x c) * Polynomial.X) =
          Polynomial.C ((j : ℂ) - (c : ℂ)) + Polynomial.X := by
        dsimp only [x]
        rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ,
          Polynomial.C_1, one_mul]
      rw [← hlin, mul_pow, ← Polynomial.C_pow]
      ring
    rw [hprod_eq, liftT_coeff,
      coeff_hermiteInvSer_mul_pow hδ (by dsimp [n]; have := hm c; omega) hr]
    split_ifs <;> simp
  have hDG : ∀ r < K, (G * D).coeff r = if r = 0 then 1 else 0 :=
    fun r hr => coeff_finset_prod_eq_one_ring (Finset.univ.erase j) K G_c D_c hDG_c r hr
  have hfac_step : ∀ c : Fin (d + 1), ∀ r < K,
      (substUT (factorUT (x c) K) * liftT (1 + Polynomial.C (x c) * Polynomial.X)).coeff r =
        (S_1 c).coeff r := by
    intro c r hr
    have h1 : substUT (factorUT (x c) K) =
        1 - liftT (Polynomial.C (x c) * geomPolyC (x c) K) *
          (Polynomial.X - Polynomial.C Polynomial.X) := by
      simp only [factorUT, map_sub, map_one, map_mul, substUT_X, substUT_C_poly]
    have h2 : substUT (factorUT (x c) K) * liftT (1 + Polynomial.C (x c) * Polynomial.X) =
        liftT (1 + Polynomial.C (x c) * Polynomial.X) -
          (liftT (Polynomial.C (x c)) * (liftT (1 + Polynomial.C (x c) * Polynomial.X) *
            liftT (geomPolyC (x c) K))) * (Polynomial.X - Polynomial.C Polynomial.X) := by
      rw [h1, sub_mul, one_mul]
      simp only [map_mul]
      ring
    have hinv : ∀ t < K,
        (liftT (1 + Polynomial.C (x c) * Polynomial.X) * liftT (geomPolyC (x c) K)).coeff t =
          (1 : Polynomial (Polynomial ℂ)).coeff t := by
      intro t ht
      rw [← map_mul, liftT_coeff, one_add_mul_geomPolyC (x c) K ht]
      rcases t with _ | t <;> simp [Polynomial.coeff_one]
    have hcancel :
        ((liftT (Polynomial.C (x c)) * (liftT (1 + Polynomial.C (x c) * Polynomial.X) *
          liftT (geomPolyC (x c) K))) * (Polynomial.X - Polynomial.C Polynomial.X)).coeff r =
          (liftT (Polynomial.C (x c)) * (Polynomial.X - Polynomial.C Polynomial.X)).coeff r := by
      refine coeff_mul_eq_of_coeff_eq_ring (fun t ht => ?_) hr
      rw [coeff_mul_eq_of_coeff_eq_ring_right hinv ht, mul_one]
    rw [h2, Polynomial.coeff_sub, hcancel]
    have hdiff : liftT (1 + Polynomial.C (x c) * Polynomial.X) -
        liftT (Polynomial.C (x c)) * (Polynomial.X - Polynomial.C Polynomial.X) = S_1 c := by
      have hl : liftT (1 + Polynomial.C (x c) * Polynomial.X) =
          1 + Polynomial.C (Polynomial.C (x c)) * Polynomial.X := by
        simp [liftT]
      have hxc : liftT (Polynomial.C (x c)) = Polynomial.C (Polynomial.C (x c)) := by
        simp [liftT]
      have hs : S_1 c = 1 + Polynomial.C (Polynomial.C (x c)) * Polynomial.C Polynomial.X := by
        simp [S_1]
      rw [hl, hxc, hs]
      ring
    rw [← hdiff, Polynomial.coeff_sub]
  have hfac_pow : ∀ c ∈ Finset.univ.erase j, ∀ r < K,
      ((substUT (factorUT (x c) K)) ^ e c *
        liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c)).coeff r = (S_c c).coeff r := by
    intro c _ r hr
    have heq : (substUT (factorUT (x c) K)) ^ e c *
        liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c) =
        (substUT (factorUT (x c) K) * liftT (1 + Polynomial.C (x c) * Polynomial.X)) ^ e c := by
      rw [map_pow, mul_pow]
    rw [heq, coeff_pow_eq_of_coeff_eq_ring (hfac_step c) (e c) hr]
    simp [S_c, S_1, Polynomial.C_pow]
  have hQ_D : ∀ r < K, (Q_ST * D).coeff r = (∏ c ∈ Finset.univ.erase j, S_c c).coeff r := by
    intro r hr
    have hsplit : Q_ST * D =
        (liftT opt * ∏ c ∈ Finset.univ.erase j,
          liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c))) *
        ((∏ c ∈ Finset.univ.erase j, (substUT (factorUT (x c) K)) ^ e c) *
          (∏ c ∈ Finset.univ.erase j, liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c))) := by
      have hprod_D : D = (∏ c ∈ Finset.univ.erase j,
          liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c))) *
          (∏ c ∈ Finset.univ.erase j, liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun c hc => ?_
        dsimp only [D_c]
        rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hle c hc)]
      have hQeq : Q_ST = liftT opt *
          ∏ c ∈ Finset.univ.erase j, (substUT (factorUT (x c) K)) ^ e c := by
        dsimp only [Q_ST]
        rw [map_mul, substUT_C_poly, map_prod]
        refine congrArg (liftT opt * ·) (Finset.prod_congr rfl fun c _ => map_pow _ _ _)
      rw [hQeq, hprod_D]
      ring
    have hopt_T : ∀ t < K,
        (liftT opt * ∏ c ∈ Finset.univ.erase j,
          liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c))).coeff t =
          (1 : Polynomial (Polynomial ℂ)).coeff t := by
      intro t ht
      rw [← map_prod, ← map_mul, liftT_coeff, hopt t ht]
      rcases t with _ | t <;> simp [Polynomial.coeff_one]
    have hprod_S : ∀ t < K,
        ((∏ c ∈ Finset.univ.erase j, (substUT (factorUT (x c) K)) ^ e c) *
          (∏ c ∈ Finset.univ.erase j,
            liftT ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c))).coeff t =
          (∏ c ∈ Finset.univ.erase j, S_c c).coeff t := by
      intro t ht
      rw [← Finset.prod_mul_distrib]
      exact coeff_prod_eq_of_coeff_eq_ring (Finset.univ.erase j) K _ S_c hfac_pow t ht
    rw [hsplit, coeff_mul_eq_of_coeff_eq_ring hopt_T hr, one_mul, hprod_S r hr]
  have hP_D : ∀ r < K, (P_ST * D).coeff r = (∏ c ∈ Finset.univ.erase j, S_c c).coeff r := by
    intro r hr
    have hG_eq : liftT (∏ c ∈ Finset.univ.erase j,
        Polynomial.C (((j : ℂ) - (c : ℂ)) ^ n c) *
          hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K) = G := by
      simp [G, G_c, map_prod]
    have hP_eq : P_ST = (∏ c ∈ Finset.univ.erase j, S_c c) * G := by
      dsimp only [P_ST]; rw [hG_eq]
    rw [hP_eq, mul_assoc]
    have hGD : ∀ t < K, (G * D).coeff t = (1 : Polynomial (Polynomial ℂ)).coeff t := by
      intro t ht; rw [hDG t ht]; rcases t with _ | t <;> simp [Polynomial.coeff_one]
    rw [coeff_mul_eq_of_coeff_eq_ring_right hGD hr, mul_one]
  have hDG_one : ∀ t < K, (D * G).coeff t = (1 : Polynomial (Polynomial ℂ)).coeff t := by
    intro t ht; rw [mul_comm D G, hDG t ht]; rcases t with _ | t <;> simp [Polynomial.coeff_one]
  calc
    Q_ST.coeff p
      = (Q_ST * (D * G)).coeff p := by
        rw [coeff_mul_eq_of_coeff_eq_ring_right hDG_one hp, mul_one]
    _ = ((Q_ST * D) * G).coeff p := by rw [mul_assoc]
    _ = ((P_ST * D) * G).coeff p := by
        exact coeff_mul_eq_of_coeff_eq_ring (fun r hr => (hQ_D r hr).trans (hP_D r hr).symm) hp
    _ = (P_ST * (D * G)).coeff p := by rw [mul_assoc]
    _ = P_ST.coeff p := by
        rw [coeff_mul_eq_of_coeff_eq_ring_right hDG_one hp, mul_one]

private lemma norm_inv_sub_nat_le_one {d : ℕ} {j c : Fin (d + 1)} (hcj : c ≠ j) :
    ‖((j : ℂ) - (c : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have h1 : (1 : ℝ) ≤ ‖(j : ℂ) - (c : ℂ)‖ := by
    have hsub : ((j : ℂ) - (c : ℂ)) = (((j : ℤ) - (c : ℤ) : ℤ) : ℂ) := by simp
    rw [hsub, Complex.norm_intCast]
    have hne : (j : ℤ) - (c : ℤ) ≠ 0 := by
      intro h0
      apply hcj
      ext
      exact Int.ofNat.inj (sub_eq_zero.mp h0).symm
    have habs : (1 : ℤ) ≤ |(j : ℤ) - (c : ℤ)| := Int.one_le_abs hne
    exact_mod_cast habs
  exact inv_le_one_of_one_le₀ h1

private lemma natDegree_hermiteM_mul_mahlerN_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (a j b : Fin (d + 1)) :
    (hermiteM m a j * mahlerN m j b).natDegree ≤
      (∑ c, m c) - (if j = a then 0 else 1) - (if j = b then 0 else 1) := by
  have h1 := hermiteM_natDegree_le m hm a j
  have h2 := mahlerN_natDegree_le m hm j b
  have hmj := hm j
  have hle : m j ≤ ∑ c, m c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine Polynomial.natDegree_mul_le.trans ?_
  by_cases hja : j = a <;> by_cases hjb : j = b
  · rw [if_pos hja] at h1 ⊢; rw [if_pos hjb] at h2 ⊢; omega
  · rw [if_pos hja] at h1 ⊢; rw [if_neg hjb] at h2 ⊢
    have hjb' : b ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_univ b⟩
    have h2m : m j + m b ≤ ∑ c, m c := by
      have h1sum := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
      have h2sum := Finset.single_le_sum (fun c _ => Nat.zero_le (m c)) hjb'
      omega
    have hmb := hm b
    omega
  · rw [if_neg hja] at h1 ⊢; rw [if_pos hjb] at h2 ⊢; omega
  · rw [if_neg hja] at h1 ⊢; rw [if_neg hjb] at h2 ⊢
    have hjb' : b ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_univ b⟩
    have h2m : m j + m b ≤ ∑ c, m c := by
      have h1sum := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
      have h2sum := Finset.single_le_sum (fun c _ => Nat.zero_le (m c)) hjb'
      omega
    have hmb := hm b
    omega

private lemma hermiteM_mul_mahlerN_coeff_eq {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a j b : Fin (d + 1)) (s : ℕ) :
    let Mtot : ℕ := ∑ c, m c
    let n : Fin (d + 1) → ℕ := fun c => m c + if c = a then 1 else 0
    let e : Fin (d + 1) → ℕ := fun c => m c - if c = b then 1 else 0
    let mEff : ℕ := n j - 1
    let nEff : ℕ := e j
    let K : ℕ := n j
    let x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
    let C_prod : ℂ :=
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ n c) *
        (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ e c)
    let P_ST : Polynomial (Polynomial ℂ) :=
      (∏ c ∈ Finset.univ.erase j,
          Polynomial.C ((1 + Polynomial.C (x c) * Polynomial.X) ^ e c)) *
        liftT (∏ c ∈ Finset.univ.erase j,
          Polynomial.C (((j : ℂ) - (c : ℂ)) ^ n c) *
            hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
    s ≤ mEff + (Mtot - 1 - nEff) →
    (hermiteM m a j * mahlerN m j b).coeff (mEff + (Mtot - 1 - nEff) - s) =
      (m b : ℂ) * C_prod * hpHomogEval mEff nEff s P_ST := by
  intro Mtot n e mEff nEff K x C_prod P_ST hs
  set L : ℕ := Mtot - 1 - nEff
  have hMtot : 1 ≤ Mtot :=
    (hm b).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
  have hsum_e : ∑ c : Fin (d + 1), e c = Mtot - 1 := by
    have hb := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) e (Finset.mem_univ b)
    have hm_b := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ b)
    have heq : ∑ c ∈ Finset.univ.erase b, e c = ∑ c ∈ Finset.univ.erase b, m c := by
      refine Finset.sum_congr rfl fun c hc => ?_
      simp [e, Finset.ne_of_mem_erase hc]
    have hmb : 1 ≤ m b := hm b
    dsimp only [Mtot, e] at hb hm_b heq ⊢
    simp only [↓reduceIte] at hb
    omega
  have hsum_erase_e : ∑ c ∈ Finset.univ.erase j, e c = L := by
    have hj := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) e (Finset.mem_univ j)
    dsimp only [L, nEff]
    omega
  have hnEff_lt : nEff < Mtot := by
    have hj := Finset.single_le_sum (fun c _ => Nat.zero_le (e c)) (Finset.mem_univ j)
    dsimp only [nEff]
    omega
  have hK_eq : K = mEff + 1 := by
    have hnj : 1 ≤ n j := by dsimp [n]; have := hm j; omega
    dsimp only [K, mEff]; omega
  let Cn : ℂ := ∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ n c
  let G1 : Polynomial ℂ := ∏ c ∈ Finset.univ.erase j,
    Polynomial.C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K
  have hM_coeff : ∀ p ≤ mEff,
      (hermiteM m a j).coeff (mEff - p) =
        Cn * G1.coeff p / (((mEff - p).factorial : ℕ) : ℂ) := by
    intro p hp
    have hlt : mEff - p < n j := by omega
    rw [hermiteM, coeff_hermiteQ n j hlt]
    have hsub : n j - 1 - (mEff - p) = p := by omega
    rw [hsub]
    have hser : hermiteSeries n j = Polynomial.C Cn * G1 := by
      dsimp only [hermiteSeries, Cn, G1]
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c hc => ?_
      have hcb : c ≠ j := Finset.ne_of_mem_erase hc
      have hδ : (j : ℂ) - (c : ℂ) ≠ 0 := by
        intro heq; apply hcb; ext
        exact Nat.cast_injective (sub_eq_zero.mp heq).symm
      rw [← mul_assoc, ← Polynomial.C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero (n c) hδ),
        Polynomial.C_1, one_mul, show K = n j by rfl]
    rw [hser, Polynomial.coeff_C_mul]
  let Ce : ℂ := ∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ e c
  let F_S : Polynomial ℂ :=
    ∏ c ∈ Finset.univ.erase j, (1 + Polynomial.C (x c) * Polynomial.X) ^ e c
  have hF_deg : F_S.natDegree ≤ L := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [← hsum_erase_e]
    refine Finset.sum_le_sum fun c _ => ?_
    refine Polynomial.natDegree_pow_le.trans ?_
    have hlin : (1 + Polynomial.C (x c) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    nlinarith
  have hpi_eq : (piPoly m b).comp (Polynomial.X + Polynomial.C (j : ℂ)) =
      Polynomial.C Ce * Polynomial.X ^ nEff * F_S := by
    rw [piPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    have hprod_eq :
        ∏ c ∈ Finset.univ.erase j, (Polynomial.X + (Polynomial.C (j : ℂ) - Polynomial.C (c : ℂ))) ^
          (m c - if c = b then 1 else 0) = Polynomial.C Ce * F_S := by
      dsimp only [Ce, F_S]
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c hc => ?_
      have hcb : c ≠ j := Finset.ne_of_mem_erase hc
      have hδ : (j : ℂ) - (c : ℂ) ≠ 0 := by
        intro heq; apply hcb; ext
        exact Nat.cast_injective (sub_eq_zero.mp heq).symm
      change (Polynomial.X + (Polynomial.C (j : ℂ) - Polynomial.C (c : ℂ))) ^ e c =
        Polynomial.C (((j : ℂ) - (c : ℂ)) ^ e c) * (1 + Polynomial.C (x c) * Polynomial.X) ^ e c
      rw [map_pow (Polynomial.C : ℂ →+* Polynomial ℂ) ((j : ℂ) - (c : ℂ)) (e c), ← mul_pow]
      congr 1
      dsimp only [x]
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ,
        Polynomial.C_1, one_mul, map_sub]
      ring
    have hsub_add : ∀ c ∈ Finset.univ.erase j,
        (Polynomial.X + Polynomial.C (j : ℂ) - Polynomial.C (c : ℂ)) =
          Polynomial.X + (Polynomial.C (j : ℂ) - Polynomial.C (c : ℂ)) := fun c _ => by ring
    rw [Finset.prod_congr rfl fun c hc => by rw [hsub_add c hc]]
    rw [hprod_eq]
    dsimp only [nEff, e]
    ring
  have hN_coeff : ∀ q ≤ L,
      (mahlerN m j b).coeff (L - q) =
        (m b : ℂ) * Ce * (((nEff + q).factorial : ℕ) : ℂ) * F_S.coeff q := by
    intro q hq
    have hlt : L - q < Mtot := by omega
    rw [coeff_mahlerN m j b hlt]
    have hsub : Mtot - 1 - (L - q) = nEff + q := by omega
    rw [hsub, hpi_eq, mul_assoc (Polynomial.C Ce), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show nEff + q - nEff = q by omega]
    ring
  have hM_deg : (hermiteM m a j).natDegree ≤ mEff := by
    have h1 := hermiteM_natDegree_le m hm a j
    dsimp only [mEff, n]
    by_cases hja : j = a
    · rw [if_pos hja] at h1 ⊢; omega
    · rw [if_neg hja] at h1 ⊢; omega
  have hN_deg : (mahlerN m j b).natDegree ≤ L := by
    have h2 := mahlerN_natDegree_le m hm j b
    dsimp only [L, nEff, e, Mtot]
    have hmj := hm j
    have hle : m j ≤ ∑ c, m c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    by_cases hjb : j = b
    · rw [if_pos hjb] at h2 ⊢; omega
    · rw [if_neg hjb] at h2 ⊢; omega
  set r : ℕ := mEff + L - s
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => (hermiteM m a j).coeff u * (mahlerN m j b).coeff v)]
  have hsum_range :
      ∑ u ∈ Finset.range (r + 1), (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u) =
      ∑ u ∈ Finset.range (mEff + 1),
        if u ≤ r ∧ r - u ≤ L then
          (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
        else 0 := by
    have hext1 :
        ∑ u ∈ Finset.range (r + 1), (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u) =
        ∑ u ∈ Finset.range (max r mEff + 1),
          if u ≤ r ∧ r - u ≤ L then
            (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
          else 0 := by
      have hsub_rng : Finset.range (r + 1) ⊆ Finset.range (max r mEff + 1) :=
        Finset.range_mono (by omega)
      calc
        ∑ u ∈ Finset.range (r + 1), (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
          = ∑ u ∈ Finset.range (r + 1),
              if u ≤ r ∧ r - u ≤ L then
                (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
              else 0 := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
              by_cases hL : r - u ≤ L
              · rw [if_pos ⟨hur, hL⟩]
              · rw [if_neg (by omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hN_deg (by omega)),
                  mul_zero]
        _ = ∑ u ∈ Finset.range (max r mEff + 1),
              if u ≤ r ∧ r - u ≤ L then
                (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
              else 0 := by
              refine Finset.sum_subset hsub_rng fun u _ hnot => ?_
              rw [Finset.mem_range, not_lt] at hnot
              rw [if_neg (by omega)]
    have hext2 :
        (∑ u ∈ Finset.range (mEff + 1),
          if u ≤ r ∧ r - u ≤ L then
            (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
          else 0) =
        ∑ u ∈ Finset.range (max r mEff + 1),
          if u ≤ r ∧ r - u ≤ L then
            (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
          else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      have hm_lt : mEff < u := Nat.lt_of_succ_le hnot
      split_ifs
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hM_deg hm_lt), zero_mul]
      · rfl
    exact hext1.trans hext2.symm
  have hrefl :
      (∑ p ∈ Finset.range (mEff + 1),
        if mEff - (mEff + 1 - 1 - p) ≤ r ∧ r - (mEff - (mEff + 1 - 1 - p)) ≤ L then
          (hermiteM m a j).coeff (mEff - (mEff + 1 - 1 - p)) *
            (mahlerN m j b).coeff (r - (mEff - (mEff + 1 - 1 - p)))
        else 0) =
      ∑ u ∈ Finset.range (mEff + 1),
        if u ≤ r ∧ r - u ≤ L then
          (hermiteM m a j).coeff u * (mahlerN m j b).coeff (r - u)
        else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u ≤ mEff := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hidx : mEff - (mEff + 1 - 1 - u) = u := by omega
    rw [hidx]
  rw [hsum_range, ← hrefl, Finset.sum_range_reflect
    (fun p => if mEff - p ≤ r ∧ r - (mEff - p) ≤ L then
      (hermiteM m a j).coeff (mEff - p) * (mahlerN m j b).coeff (r - (mEff - p)) else 0)
    (mEff + 1)]
  have hP_coeff : ∀ p : ℕ, (P_ST.coeff p).coeff (s - p) = F_S.coeff (s - p) * G1.coeff p := by
    intro p
    have hP_eq : P_ST = Polynomial.C F_S * liftT G1 := by
      dsimp only [P_ST, F_S, G1]
      rw [← map_prod (Polynomial.C : Polynomial ℂ →+* Polynomial (Polynomial ℂ))]
    rw [hP_eq, Polynomial.coeff_C_mul, liftT_coeff, Polynomial.coeff_mul_C]
  rw [hpHomogEval, Finset.mul_sum]
  have hsplit_s : ∀ p ∈ Finset.range (mEff + 1),
      (if mEff - p ≤ r ∧ r - (mEff - p) ≤ L then
        (hermiteM m a j).coeff (mEff - p) * (mahlerN m j b).coeff (r - (mEff - p))
      else 0) =
      if p ≤ s then
        (m b : ℂ) * C_prod * ((P_ST.coeff p).coeff (s - p) *
          if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) /
            (((mEff - p).factorial : ℕ) : ℂ) else 0)
      else 0 := by
    intro p hp
    have hpm : p ≤ mEff := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hiff : (mEff - p ≤ r ∧ r - (mEff - p) ≤ L) ↔ (p ≤ s ∧ s - p ≤ L) := by
      dsimp only [r]; omega
    by_cases hps : p ≤ s
    · rw [if_pos hps]
      by_cases hspL : s - p ≤ L
      · have hc : mEff - p ≤ r ∧ r - (mEff - p) ≤ L := hiff.mpr ⟨hps, hspL⟩
        rw [if_pos hc, if_pos hpm]
        have hsub_r : r - (mEff - p) = L - (s - p) := by dsimp only [r]; omega
        rw [hsub_r, hM_coeff p hpm, hN_coeff (s - p) hspL, hP_coeff p]
        dsimp only [C_prod]
        ring
      · have hnc : ¬ (mEff - p ≤ r ∧ r - (mEff - p) ≤ L) := by rw [hiff]; tauto
        rw [if_neg hnc, if_pos hpm, hP_coeff p]
        have hLsp : F_S.natDegree < s - p := lt_of_le_of_lt hF_deg (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hLsp, zero_mul, zero_mul, mul_zero]
    · have hnc : ¬ (mEff - p ≤ r ∧ r - (mEff - p) ≤ L) := by rw [hiff]; tauto
      rw [if_neg hps, if_neg hnc]
  rw [Finset.sum_congr rfl hsplit_s]
  have h1 :
      (∑ p ∈ Finset.range (mEff + 1),
        if p ≤ s then
          (m b : ℂ) * C_prod * ((P_ST.coeff p).coeff (s - p) *
            if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) /
              (((mEff - p).factorial : ℕ) : ℂ) else 0)
        else 0) =
      ∑ p ∈ Finset.range (max mEff s + 1),
        if p ≤ s then
          (m b : ℂ) * C_prod * ((P_ST.coeff p).coeff (s - p) *
            if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) /
              (((mEff - p).factorial : ℕ) : ℂ) else 0)
        else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    split_ifs with hps hpm
    · omega
    · simp
    · rfl
  have h2 :
      (∑ p ∈ Finset.range (s + 1),
        (m b : ℂ) * C_prod * ((P_ST.coeff p).coeff (s - p) *
          if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) /
            (((mEff - p).factorial : ℕ) : ℂ) else 0)) =
      ∑ p ∈ Finset.range (max mEff s + 1),
        if p ≤ s then
          (m b : ℂ) * C_prod * ((P_ST.coeff p).coeff (s - p) *
            if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) /
              (((mEff - p).factorial : ℕ) : ℂ) else 0)
        else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (max mEff s + 1)).filter (fun p => p ≤ s) =
        Finset.range (s + 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [h1, ← h2]

private lemma coeff_one_add_mul_X_pow (g : Polynomial ℝ) (D a b : ℕ) :
    (((1 + Polynomial.C g * Polynomial.X) ^ D).coeff a).coeff b =
      (D.choose a : ℝ) * (g ^ a).coeff b := by
  have h1 : (1 + Polynomial.C g * Polynomial.X) ^ D =
      ∑ i ∈ Finset.range (D + 1), Polynomial.C ((D.choose i : Polynomial ℝ) * g ^ i) *
        Polynomial.X ^ i := by
    rw [add_comm (1 : Polynomial (Polynomial ℝ)), add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, mul_pow, ← map_pow]
    have hch : ((D.choose i : ℕ) : Polynomial (Polynomial ℝ)) =
        Polynomial.C (D.choose i : Polynomial ℝ) := by simp
    rw [hch, mul_right_comm (Polynomial.C (g ^ i)), ← Polynomial.C_mul, mul_comm (g ^ i)]
  rw [h1, Polynomial.finsetSum_coeff]
  by_cases ha : a ∈ Finset.range (D + 1)
  · rw [Finset.sum_eq_single a]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl,
        show (D.choose a : Polynomial ℝ) = Polynomial.C (D.choose a : ℝ) by simp,
        Polynomial.coeff_C_mul]
    · intro i _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro hnot; exact absurd ha hnot
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_range, not_lt] at ha
      rw [Polynomial.coeff_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · intro i hi; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by intro h; subst h; exact ha hi)]

private lemma majorant_prod_coeff_bound {d : ℕ} (j : Fin (d + 1)) (e : Fin (d + 1) → ℕ)
    (K a' b' : ℕ) :
    let D_e : ℕ := ∑ c ∈ Finset.univ.erase j, e c
    let x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
    let Q_UT : Polynomial (Polynomial ℂ) :=
      ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c
    ‖(Q_UT.coeff a').coeff b'‖ ≤
      if a' = 0 then (if b' = 0 then 1 else 0)
      else (D_e.choose a' : ℝ) * (((a' + b' - 1).choose b' : ℕ) : ℝ) := by
  intro D_e x Q_UT
  have hmaj : IsMajorized Q_UT
      (∏ c ∈ Finset.univ.erase j, (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ e c) := by
    refine isMajorized_prod _ _ _ fun c hc => isMajorized_pow ?_ _
    exact isMajorized_factorUT (norm_inv_sub_nat_le_one (Finset.ne_of_mem_erase hc)) K
  have hle := hmaj a' b'
  have hprod : ∏ c ∈ Finset.univ.erase j, (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ e c =
      (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ D_e :=
    Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod, coeff_one_add_mul_X_pow] at hle
  refine hle.trans ?_
  by_cases ha0 : a' = 0
  · subst ha0
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    rcases b' with _ | b' <;> simp [Polynomial.coeff_one]
  · rw [if_neg ha0]
    exact mul_le_mul_of_nonneg_left (coeff_geomPoly_pow_le (Nat.pos_of_ne_zero ha0))
      (Nat.cast_nonneg _)

private lemma majorant_prod_mul_geom_coeff_bound {d : ℕ} (j c0 : Fin (d + 1))
    (hc0 : c0 ≠ j) (e : Fin (d + 1) → ℕ) (K a' b' : ℕ) :
    let D_e : ℕ := ∑ c ∈ Finset.univ.erase j, e c
    let x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
    let Q_UT : Polynomial (Polynomial ℂ) :=
      Polynomial.C (geomPolyC (x c0) K) * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c
    ‖(Q_UT.coeff a').coeff b'‖ ≤ (D_e.choose a' : ℝ) * (((a' + b').choose b' : ℕ) : ℝ) := by
  intro D_e x Q_UT
  have hmaj : IsMajorized Q_UT
      (Polynomial.C (geomPoly K) *
        ∏ c ∈ Finset.univ.erase j, (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ e c) := by
    refine isMajorized_mul (isMajorized_geomPolyC (norm_inv_sub_nat_le_one hc0) K) ?_
    refine isMajorized_prod _ _ _ fun c hc => isMajorized_pow ?_ _
    exact isMajorized_factorUT (norm_inv_sub_nat_le_one (Finset.ne_of_mem_erase hc)) K
  have hle := hmaj a' b'
  have hprod : Polynomial.C (geomPoly K) *
      ∏ c ∈ Finset.univ.erase j, (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ e c =
      Polynomial.C (geomPoly K) * (1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ D_e := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hle
  have hpow : (geomPoly K *
        ((1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ D_e).coeff a').coeff b' =
      (D_e.choose a' : ℝ) * ((geomPoly K) ^ (a' + 1)).coeff b' := by
    have ha1 : (((1 + Polynomial.C (geomPoly K) * Polynomial.X) ^ D_e).coeff a') =
        Polynomial.C (D_e.choose a' : ℝ) * geomPoly K ^ a' := by
      apply Polynomial.ext; intro b
      rw [coeff_one_add_mul_X_pow, Polynomial.coeff_C_mul]
    rw [ha1]
    rw [show geomPoly K * (Polynomial.C (D_e.choose a' : ℝ) * geomPoly K ^ a') =
        Polynomial.C (D_e.choose a' : ℝ) * geomPoly K ^ (a' + 1) by rw [pow_succ]; ring]
    rw [Polynomial.coeff_C_mul]
  have hq_eq : (Q_UT.coeff a').coeff b' =
      (geomPolyC (x c0) K *
        (∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c).coeff a').coeff b' := by
    simp [Q_UT, Polynomial.coeff_C_mul]
  rw [← hq_eq] at hle
  refine hle.trans ?_
  rw [hpow]
  exact mul_le_mul_of_nonneg_left coeff_geomPoly_pow_succ_le (Nat.cast_nonneg _)

private lemma hermiteM_diag_mul_mahlerN_leading {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) :
    (hermiteM m j j * mahlerN m j j).coeff (∑ c, m c) = 1 := by
  set Mtot : ℕ := ∑ c, m c
  have hmj := hm j
  have hle : m j ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h1 : (hermiteM m j j).natDegree ≤ m j := by
    simpa using hermiteM_natDegree_le m hm j j
  have h2 : (mahlerN m j j).natDegree ≤ Mtot - m j := by
    simpa using mahlerN_natDegree_le m hm j j
  have hsum : m j + (Mtot - m j) = Mtot := Nat.add_sub_cancel' hle
  rw [← hsum, coeff_mul_top h1 h2, coeff_hermiteM_diag, coeff_mahlerN_diag m hm j]
  have hfac0 : (((m j).factorial : ℕ) : ℂ) *
      ∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ m c ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ ?_
    intro heq
    apply Finset.ne_of_mem_erase hc
    ext
    exact Nat.cast_injective (sub_eq_zero.mp heq).symm
  exact inv_mul_cancel₀ hfac0

private lemma hermiteM_diag_mul_mahlerN_sub_one {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) :
    (hermiteM m j j * mahlerN m j j).coeff ((∑ c, m c) - 1) = 0 := by
  set Mtot : ℕ := ∑ c, m c
  have hmj := hm j
  have hle : m j ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hMtot : 1 ≤ Mtot := hmj.trans hle
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm j j j 1 (by simp; omega)
  simp only [↓reduceIte, Nat.add_sub_cancel] at heq
  have hsub : m j + (Mtot - 1 - (m j - 1)) - 1 = Mtot - 1 := by omega
  rw [show ∑ c, m c = Mtot by rfl, hsub] at heq
  rw [heq]
  set x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
  set Q_UT : Polynomial (Polynomial ℂ) :=
    ∏ c ∈ Finset.univ.erase j, factorUT (x c) (m j + 1) ^ m c
  have hQ_eq : Polynomial.C (1 : Polynomial ℂ) *
      ∏ c ∈ Finset.univ.erase j,
        factorUT (x c) (m j + if j = j then 1 else 0) ^ (m c - if c = j then 1 else 0) =
      Q_UT := by
    rw [Polynomial.C_1, one_mul, if_pos rfl]
    refine Finset.prod_congr rfl fun c hc => ?_
    simp [Finset.ne_of_mem_erase hc]
  set P_ST : Polynomial (Polynomial ℂ) :=
    (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C ((1 + Polynomial.C (x x_1) * Polynomial.X) ^
          (m x_1 - if x_1 = j then 1 else 0))) *
      liftT (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C (((j : ℂ) - (x_1 : ℂ)) ^ (m x_1 + if x_1 = j then 1 else 0)) *
          hermiteInvSer ((j : ℂ) - (x_1 : ℂ)) (m x_1 + if x_1 = j then 1 else 0) (m j + 1))
  have hcong : ∀ p ≤ m j, (substUT Q_UT).coeff p = P_ST.coeff p := by
    intro p hp
    have h1 := hermiteM_mul_mahlerN_cong_substUT m hm j j j 1
      (fun c hc => by simp [Finset.ne_of_mem_erase hc])
      (fun r _ => by
        have hpr : ∏ c ∈ Finset.univ.erase j,
            (1 + Polynomial.C (x c) * Polynomial.X) ^
              ((m c + if c = j then 1 else 0) - (m c - if c = j then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun c hc => by simp [Finset.ne_of_mem_erase hc]
        rw [hpr, mul_one, Polynomial.coeff_one])
      p (by simp; omega)
    dsimp only at h1
    rw [hQ_eq] at h1
    simpa [P_ST] using h1
  have hhom_cong := hpHomogEval_congr_mod (mEff := m j) (nEff := m j - 1) (s := 1) hcong
  rw [← hhom_cong, hpHomogEval_substUT Q_UT (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ‖((Q_UT.coeff 0).coeff 1)‖ ≤ 0 := by
    have hb := majorant_prod_coeff_bound j m (m j + 1) 0 1
    simpa [Q_UT, x] using hb
  have h0_eq : (Q_UT.coeff 0).coeff 1 = 0 := norm_le_zero_iff.mp h0
  rw [show m j - 1 + 1 - m j = 0 by omega]
  simp [h0_eq]

private lemma hermiteM_diag_mul_mahlerN_coeff_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ ∑ c, m c) :
    ‖(hermiteM m j j * mahlerN m j j).coeff ((∑ c, m c) - k)‖ ≤
      (3 / 32 : ℝ) * (2 * ((∑ c, m c : ℕ) : ℝ)) ^ k := by
  set Mtot : ℕ := ∑ c, m c
  have hmj := hm j
  have hle : m j ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm j j j k (by simp; omega)
  simp only [↓reduceIte, Nat.add_sub_cancel] at heq
  have hsub : m j + (Mtot - 1 - (m j - 1)) - k = Mtot - k := by omega
  rw [show ∑ c, m c = Mtot by rfl, hsub] at heq
  rw [heq]
  set x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
  set Q_UT : Polynomial (Polynomial ℂ) :=
    ∏ c ∈ Finset.univ.erase j, factorUT (x c) (m j + 1) ^ m c
  have hQ_eq : Polynomial.C (1 : Polynomial ℂ) *
      ∏ c ∈ Finset.univ.erase j,
        factorUT (x c) (m j + if j = j then 1 else 0) ^ (m c - if c = j then 1 else 0) =
      Q_UT := by
    rw [Polynomial.C_1, one_mul, if_pos rfl]
    refine Finset.prod_congr rfl fun c hc => ?_
    simp [Finset.ne_of_mem_erase hc]
  set P_ST : Polynomial (Polynomial ℂ) :=
    (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C ((1 + Polynomial.C (x x_1) * Polynomial.X) ^
          (m x_1 - if x_1 = j then 1 else 0))) *
      liftT (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C (((j : ℂ) - (x_1 : ℂ)) ^ (m x_1 + if x_1 = j then 1 else 0)) *
          hermiteInvSer ((j : ℂ) - (x_1 : ℂ)) (m x_1 + if x_1 = j then 1 else 0) (m j + 1))
  have hcong : ∀ p ≤ m j, (substUT Q_UT).coeff p = P_ST.coeff p := by
    intro p hp
    have h1 := hermiteM_mul_mahlerN_cong_substUT m hm j j j 1
      (fun c hc => by simp [Finset.ne_of_mem_erase hc])
      (fun r _ => by
        have hpr : ∏ c ∈ Finset.univ.erase j,
            (1 + Polynomial.C (x c) * Polynomial.X) ^
              ((m c + if c = j then 1 else 0) - (m c - if c = j then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun c hc => by simp [Finset.ne_of_mem_erase hc]
        rw [hpr, mul_one, Polynomial.coeff_one])
      p (by simp; omega)
    dsimp only at h1
    rw [hQ_eq] at h1
    simpa [P_ST] using h1
  have hhom_cong := hpHomogEval_congr_mod (mEff := m j) (nEff := m j - 1) (s := k) hcong
  rw [← hhom_cong, hpHomogEval_substUT Q_UT (by omega)]
  have hC_prod :
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ (m c + if c = j then 1 else 0)) *
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ (m c - if c = j then 1 else 0)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun c hc => ?_
    have hcb : c ≠ j := Finset.ne_of_mem_erase hc
    have hδ : (j : ℂ) - (c : ℂ) ≠ 0 := by
      intro heq'; apply hcb; ext; exact Nat.cast_injective (sub_eq_zero.mp heq').symm
    simp only [if_neg hcb, add_zero, Nat.sub_zero, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hδ)]
  rw [hC_prod, mul_one, Finset.mul_sum]
  set D_j : ℕ := ∑ c ∈ Finset.univ.erase j, m c
  have hDM : D_j + m j = Mtot := by
    exact Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
  rw [Finset.sum_range_succ]
  have hlast :
      (m j : ℂ) * (((Q_UT.coeff k).coeff (k - k)) *
        ((-1 : ℂ) ^ k * (((m j - 1 + k - m j).factorial : ℕ) : ℂ) *
          if k ≤ m j - 1 + k - m j then
            (((m j - 1).choose (m j - 1 + k - m j - k) : ℕ) : ℂ)
          else 0)) = 0 := by
    have hlt : ¬ k ≤ m j - 1 + k - m j := by omega
    rw [if_neg hlt, mul_zero, mul_zero, mul_zero]
  rw [hlast, add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a' ∈ Finset.range k,
      ‖((m j : ℂ) * (((Q_UT.coeff a').coeff (k - a')) *
        ((-1 : ℂ) ^ a' * (((m j - 1 + k - m j).factorial : ℕ) : ℂ) *
          if a' ≤ m j - 1 + k - m j then
            (((m j - 1).choose (m j - 1 + k - m j - a') : ℕ) : ℂ)
          else 0)))‖ ≤
      if a' = 0 then (0 : ℝ)
      else ((k - 1).choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ) *
        (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - a') := by
    intro a' ha'
    have hak : a' < k := Finset.mem_range.mp ha'
    have hdk : m j - 1 + k - m j = k - 1 := by omega
    rw [hdk, if_pos (by omega)]
    by_cases ha0 : a' = 0
    · subst ha0
      rw [if_pos rfl]
      have hne : k ≠ 0 := by omega
      have hb : ‖(Q_UT.coeff 0).coeff k‖ ≤ 0 := by
        have hb0 := majorant_prod_coeff_bound j m (m j + 1) 0 k
        dsimp only at hb0
        simpa only [if_pos rfl, if_neg hne, ↓reduceIte] using hb0
      have h0_eq : (Q_UT.coeff 0).coeff k = 0 := norm_le_zero_iff.mp hb
      simp [h0_eq]
    · rw [if_neg ha0]
      have ha1 : 1 ≤ a' := Nat.pos_of_ne_zero ha0
      have hb_maj : ‖(Q_UT.coeff a').coeff (k - a')‖ ≤
          (D_j.choose a' : ℝ) * (((a' + (k - a') - 1).choose (k - a') : ℕ) : ℝ) := by
        have hb := majorant_prod_coeff_bound j m (m j + 1) a' (k - a')
        simpa [Q_UT, x, ha0] using hb
      have hab_eq : a' + (k - a') - 1 = k - 1 := by omega
      have hsym : (k - 1).choose (k - a') = (k - 1).choose (a' - 1) := by
        have hs := Nat.choose_symm (by omega : k - a' ≤ k - 1)
        rw [show k - 1 - (k - a') = a' - 1 by omega] at hs
        exact hs.symm
      rw [hab_eq, hsym] at hb_maj
      have hm_choose : m j * (m j - 1).choose (k - 1 - a') = (k - a') * (m j).choose (k - a') := by
        have hs := nat_mul_choose_succ (m j - 1) (k - 1 - a')
        rwa [show m j - 1 + 1 = m j by omega, show k - 1 - a' + 1 = k - a' by omega] at hs
      have hm_chooseR : (m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ) ≤
          (m j : ℝ) ^ (k - a') / (((k - a' - 1).factorial : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (((k - a' - 1).factorial : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hpos]
        have h1 : (m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ) *
            (((k - a' - 1).factorial : ℕ) : ℝ) =
            ((m j).choose (k - a') : ℝ) * (((k - a').factorial : ℕ) : ℝ) := by
          have hcast : (m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ) =
              (k - a' : ℕ) * (((m j).choose (k - a') : ℕ) : ℝ) := by exact_mod_cast hm_choose
          rw [hcast, mul_assoc]
          have hfac : ((k - a' : ℕ) : ℝ) * (((k - a' - 1).factorial : ℕ) : ℝ) =
              (((k - a').factorial : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_factorial_pred (by omega : k - a' ≠ 0)
          rw [← hfac]
          ring
        rw [h1]
        exact choose_mul_factorial_le_pow (m j) (k - a')
      have hD_choose : ((D_j.choose a' : ℕ) : ℝ) ≤
          (D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact choose_mul_factorial_le_pow D_j a'
      have hfac_eq : ((k - 1).factorial : ℝ) =
          (((k - 1).choose a' : ℕ) : ℝ) * ((a'.factorial : ℕ) : ℝ) *
            (((k - a' - 1).factorial : ℕ) : ℝ) := by
        have hs := Nat.choose_mul_factorial_mul_factorial (by omega : a' ≤ k - 1)
        rw [show k - 1 - a' = k - a' - 1 by omega] at hs
        exact_mod_cast hs.symm
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc
        (m j : ℝ) * (‖(Q_UT.coeff a').coeff (k - a')‖ *
            ((((k - 1).factorial : ℕ) : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ)))
          = ‖(Q_UT.coeff a').coeff (k - a')‖ * (((k - 1).factorial : ℕ) : ℝ) *
              ((m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ)) := by ring
        _ ≤ ((D_j.choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ)) *
              (((k - 1).factorial : ℕ) : ℝ) *
              ((m j : ℝ) ^ (k - a') / (((k - a' - 1).factorial : ℕ) : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hb_maj (by positivity)) hm_chooseR
              (by positivity) (by positivity)
        _ ≤ (((D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ)) * ((k - 1).choose (a' - 1) : ℝ)) *
              (((k - 1).factorial : ℕ) : ℝ) *
              ((m j : ℝ) ^ (k - a') / (((k - a' - 1).factorial : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hD_choose (by positivity)) (by positivity))
              (by positivity)
        _ = ((k - 1).choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ) *
              (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - a') := by
            rw [hfac_eq]
            have ha0' : ((a'.factorial : ℕ) : ℝ) ≠ 0 := by positivity
            have hk0' : (((k - a' - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [ha0', hk0']
  calc
    ∑ x_1 ∈ Finset.range k, _
      ≤ ∑ a' ∈ Finset.range k,
          if a' = 0 then (0 : ℝ)
          else ((k - 1).choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ) *
            (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - a') := Finset.sum_le_sum hterm
    _ ≤ (3 / 32 : ℝ) * (2 * ((D_j + m j : ℕ) : ℝ)) ^ k := diag_comb_sum_le hk2
    _ = (3 / 32 : ℝ) * (2 * (Mtot : ℝ)) ^ k := by rw [hDM]

private lemma hermiteM_offdiag_mul_mahlerN_coeff_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {j b : Fin (d + 1)} (hjb : j ≠ b) {k : ℕ} (hk1 : 1 ≤ k)
    (hkM : k ≤ ∑ c, m c) :
    ‖(hermiteM m j j * mahlerN m j b).coeff ((∑ c, m c) - k)‖ ≤
      (m b : ℝ) / |(j : ℝ) - (b : ℝ)| * (2 * ((∑ c, m c : ℕ) : ℝ)) ^ (k - 1) := by
  set Mtot : ℕ := ∑ c, m c
  have hmj := hm j
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm j j b (k - 1) (by
    simp only [↓reduceIte, if_neg hjb]
    have hle : m j + m b ≤ Mtot := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (fun c _ => Nat.zero_le (m c))
        (Finset.mem_erase.mpr ⟨hjb.symm, Finset.mem_univ b⟩)
      dsimp only [Mtot]; omega
    have hmb := hm b
    omega)
  simp only [↓reduceIte, if_neg hjb, Nat.sub_zero, Nat.add_sub_cancel] at heq
  have hsub : m j + (Mtot - 1 - m j) - (k - 1) = Mtot - k := by
    have hle : m j + m b ≤ Mtot := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (fun c _ => Nat.zero_le (m c))
        (Finset.mem_erase.mpr ⟨hjb.symm, Finset.mem_univ b⟩)
      dsimp only [Mtot]; omega
    have hmb := hm b
    omega
  rw [show ∑ c, m c = Mtot by rfl, hsub] at heq
  rw [heq]
  set x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
  set e : Fin (d + 1) → ℕ := fun c => m c - if c = b then 1 else 0
  set Q_UT : Polynomial (Polynomial ℂ) :=
    Polynomial.C (geomPolyC (x b) (m j + 1)) *
      ∏ c ∈ Finset.univ.erase j, factorUT (x c) (m j + 1) ^ e c
  have hle_ne : ∀ c ∈ Finset.univ.erase j, e c ≤ m c + if c = j then 1 else 0 := fun c hc => by
    dsimp [e]; omega
  have hopt : ∀ r < m j + 1,
      (geomPolyC (x b) (m j + 1) *
        ∏ c ∈ Finset.univ.erase j,
          (1 + Polynomial.C (x c) * Polynomial.X) ^
            ((m c + if c = j then 1 else 0) - e c)).coeff r =
        if r = 0 then 1 else 0 := by
    intro r hr
    have hmb := hm b
    have hprod1 : ∏ c ∈ Finset.univ.erase j,
        (1 + Polynomial.C (x c) * Polynomial.X) ^ ((m c + if c = j then 1 else 0) - e c) =
        1 + Polynomial.C (x b) * Polynomial.X := by
      rw [Finset.prod_eq_single b]
      · simp only [e, if_neg hjb.symm, add_zero, ↓reduceIte]
        rw [show m b - (m b - 1) = 1 by omega, pow_one]
      · intro c hc hcb
        simp [e, Finset.ne_of_mem_erase hc, hcb]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hjb.symm, Finset.mem_univ b⟩) hnot
    rw [hprod1, mul_comm]
    exact one_add_mul_geomPolyC (x b) (m j + 1) hr
  set P_ST : Polynomial (Polynomial ℂ) :=
    (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C ((1 + Polynomial.C (x x_1) * Polynomial.X) ^
          (m x_1 - if x_1 = b then 1 else 0))) *
      liftT (∏ x_1 ∈ Finset.univ.erase j,
        Polynomial.C (((j : ℂ) - (x_1 : ℂ)) ^ (m x_1 + if x_1 = j then 1 else 0)) *
          hermiteInvSer ((j : ℂ) - (x_1 : ℂ)) (m x_1 + if x_1 = j then 1 else 0) (m j + 1))
  have hcong : ∀ p ≤ m j, (substUT Q_UT).coeff p = P_ST.coeff p := by
    intro p hp
    have h1 := hermiteM_mul_mahlerN_cong_substUT m hm j j b (geomPolyC (x b) (m j + 1))
      hle_ne (fun r hr => hopt r (by simpa using hr)) p (by simp; omega)
    simpa [Q_UT, P_ST] using h1
  have hhom_cong := hpHomogEval_congr_mod (mEff := m j) (nEff := m j) (s := k - 1) hcong
  rw [← hhom_cong, hpHomogEval_substUT Q_UT (by omega)]
  have hC_prod :
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ (m c + if c = j then 1 else 0)) *
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ e c) = ((j : ℂ) - (b : ℂ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single b]
    · have hb_ne : b ≠ j := hjb.symm
      have hδ : (j : ℂ) - (b : ℂ) ≠ 0 := by
        intro heq'; apply hb_ne; ext; exact Nat.cast_injective (sub_eq_zero.mp heq').symm
      have hmb := hm b
      simp only [e, if_neg hb_ne, ↓reduceIte, add_zero]
      rw [inv_pow, show ((j : ℂ) - (b : ℂ)) ^ m b =
          ((j : ℂ) - (b : ℂ)) ^ (m b - 1) * ((j : ℂ) - (b : ℂ)) by
        rw [← pow_succ, show m b - 1 + 1 = m b by omega]]
      field_simp [pow_ne_zero (m b - 1) hδ, hδ]
    · intro c hc hcb
      have hcj := Finset.ne_of_mem_erase hc
      have hδ : (j : ℂ) - (c : ℂ) ≠ 0 := by
        intro heq'; apply hcj; ext; exact Nat.cast_injective (sub_eq_zero.mp heq').symm
      simp only [e, if_neg hcj, if_neg hcb, add_zero, Nat.sub_zero, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hδ)]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hjb.symm, Finset.mem_univ b⟩) hnot
  rw [hC_prod, norm_mul, norm_mul, Complex.norm_natCast, norm_inv]
  have hnorm_sub : ‖(j : ℂ) - (b : ℂ)‖ = |(j : ℝ) - (b : ℝ)| := by
    rw [show ((j : ℂ) - (b : ℂ)) = (((j : ℝ) - (b : ℝ) : ℝ) : ℂ) by simp, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm_sub, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set D_e : ℕ := ∑ c ∈ Finset.univ.erase j, e c
  set D_j : ℕ := ∑ c ∈ Finset.univ.erase j, m c
  have hDe_le : D_e ≤ D_j := Finset.sum_le_sum fun c _ => by dsimp [e]; omega
  have hDM : D_j + m j = Mtot :=
    Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ j)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a' ∈ Finset.range (k - 1 + 1),
      ‖((Q_UT.coeff a').coeff (k - 1 - a')) *
        ((-1 : ℂ) ^ a' * (((m j + (k - 1) - m j).factorial : ℕ) : ℂ) *
          if a' ≤ m j + (k - 1) - m j then
            ((m j).choose (m j + (k - 1) - m j - a') : ℂ)
          else 0)‖ ≤
      (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
        (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - 1 - a') := by
    intro a' ha'
    have hak : a' ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    rw [show m j + (k - 1) - m j = k - 1 by omega, if_pos hak]
    have hb_maj := majorant_prod_mul_geom_coeff_bound j b hjb.symm e (m j + 1) a' (k - 1 - a')
    have hb_maj' : ‖(Q_UT.coeff a').coeff (k - 1 - a')‖ ≤
        (D_j.choose a' : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) := by
      refine hb_maj.trans ?_
      have h1 : a' + (k - 1 - a') = k - 1 := by omega
      have hsym : (k - 1).choose (k - 1 - a') = (k - 1).choose a' := Nat.choose_symm hak
      rw [h1, hsym]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.choose_le_choose a' hDe_le)) (by positivity)
    have hD_choose : ((D_j.choose a' : ℕ) : ℝ) ≤ (D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact choose_mul_factorial_le_pow D_j a'
    have hm_choose : ((m j).choose (k - 1 - a') : ℝ) ≤
        (m j : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact choose_mul_factorial_le_pow (m j) (k - 1 - a')
    have hfac_eq : (((k - 1).factorial : ℕ) : ℝ) =
        (((k - 1).choose a' : ℕ) : ℝ) * ((a'.factorial : ℕ) : ℝ) *
          (((k - 1 - a').factorial : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hak).symm
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_natCast, ← mul_assoc]
    calc
      ‖(Q_UT.coeff a').coeff (k - 1 - a')‖ *
          (((k - 1).factorial : ℕ) : ℝ) * (((m j).choose (k - 1 - a') : ℕ) : ℝ)
        ≤ ((D_j.choose a' : ℝ) * (((k - 1).choose a' : ℕ) : ℝ)) *
            (((k - 1).factorial : ℕ) : ℝ) *
            ((m j : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hb_maj' (by positivity)) hm_choose
            (by positivity) (by positivity)
      _ ≤ (((D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ)) * (((k - 1).choose a' : ℕ) : ℝ)) *
            (((k - 1).factorial : ℕ) : ℝ) *
            ((m j : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hD_choose (by positivity)) (by positivity))
            (by positivity)
      _ = (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
            (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - 1 - a') := by
          rw [hfac_eq]
          have ha0' : ((a'.factorial : ℕ) : ℝ) ≠ 0 := by positivity
          have hk0' : (((k - 1 - a').factorial : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ha0', hk0']
  calc
    ∑ a' ∈ Finset.range (k - 1 + 1), _
      ≤ ∑ a' ∈ Finset.range (k - 1 + 1),
          (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
            (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - 1 - a') := Finset.sum_le_sum hterm
    _ ≤ (2 * ((D_j + m j : ℕ) : ℝ)) ^ (k - 1) := offdiag_comb_sum_le (k - 1) D_j (m j)
    _ = (2 * (Mtot : ℝ)) ^ (k - 1) := by rw [hDM]

private lemma hermiteM_ratio_mul_mahlerN_coeff_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {a l : Fin (d + 1)} (hal : a ≠ l) {k : ℕ} (hk1 : 1 ≤ k)
    (hkM : k ≤ ∑ c, m c) :
    ‖(hermiteM m a l * mahlerN m l l).coeff ((∑ c, m c) - k)‖ ≤
      (m l : ℝ) / |(l : ℝ) - (a : ℝ)| * (2 * ((∑ c, m c : ℕ) : ℝ)) ^ (k - 1) := by
  set Mtot : ℕ := ∑ c, m c
  have hml := hm l
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm a l l (k - 1) (by
    simp only [if_neg hal.symm, ↓reduceIte, add_zero]
    have hle : m l ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega)
  simp only [if_neg hal.symm, ↓reduceIte, add_zero] at heq
  have hsub : (m l - 1) + (Mtot - 1 - (m l - 1)) - (k - 1) = Mtot - k := by
    have hle : m l ≤ Mtot := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega
  rw [hsub] at heq
  rw [heq]
  set x : Fin (d + 1) → ℂ := fun c => ((l : ℂ) - (c : ℂ))⁻¹
  set n : Fin (d + 1) → ℕ := fun c => m c + if c = a then 1 else 0
  set e : Fin (d + 1) → ℕ := fun c => m c - if c = l then 1 else 0
  set Q_UT : Polynomial (Polynomial ℂ) :=
    Polynomial.C (geomPolyC (x a) (n l)) *
      ∏ c ∈ Finset.univ.erase l, factorUT (x c) (n l) ^ e c
  have hle_ne : ∀ c ∈ Finset.univ.erase l, e c ≤ n c := fun c hc => by
    have hcl := Finset.ne_of_mem_erase hc
    simp only [e, n, if_neg hcl, Nat.sub_zero]
    omega
  have hopt : ∀ r < n l,
      (geomPolyC (x a) (n l) *
        ∏ c ∈ Finset.univ.erase l, (1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c)).coeff r =
        if r = 0 then 1 else 0 := by
    intro r hr
    have hprod1 : ∏ c ∈ Finset.univ.erase l,
        (1 + Polynomial.C (x c) * Polynomial.X) ^ (n c - e c) =
        1 + Polynomial.C (x a) * Polynomial.X := by
      rw [Finset.prod_eq_single a]
      · simp [n, e, hal]
      · intro c hc hca
        simp [n, e, Finset.ne_of_mem_erase hc, hca]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hal, Finset.mem_univ a⟩) hnot
    rw [hprod1, mul_comm]
    exact one_add_mul_geomPolyC (x a) (n l) hr
  have hnl : n l = m l := by simp [n, hal.symm]
  set P_ST : Polynomial (Polynomial ℂ) :=
    (∏ x_1 ∈ Finset.univ.erase l,
        Polynomial.C ((1 + Polynomial.C (x x_1) * Polynomial.X) ^
          (m x_1 - if x_1 = l then 1 else 0))) *
      liftT (∏ x_1 ∈ Finset.univ.erase l,
        Polynomial.C (((l : ℂ) - (x_1 : ℂ)) ^ (m x_1 + if x_1 = a then 1 else 0)) *
          hermiteInvSer ((l : ℂ) - (x_1 : ℂ)) (m x_1 + if x_1 = a then 1 else 0) (m l))
  have hcong : ∀ p ≤ m l - 1, (substUT Q_UT).coeff p = P_ST.coeff p := by
    intro p hp
    have h1 := hermiteM_mul_mahlerN_cong_substUT m hm a l l (geomPolyC (x a) (n l))
      hle_ne hopt p (by dsimp [n]; rw [if_neg hal.symm, add_zero]; omega)
    simpa [Q_UT, P_ST, hnl, hal.symm, x] using h1
  have hhom_cong := hpHomogEval_congr_mod (mEff := m l - 1) (nEff := m l - 1) (s := k - 1) hcong
  rw [← hhom_cong, hpHomogEval_substUT Q_UT (by omega)]
  have hC_prod : (∏ c ∈ Finset.univ.erase l, ((l : ℂ) - (c : ℂ))⁻¹ ^ n c) *
      (∏ c ∈ Finset.univ.erase l, ((l : ℂ) - (c : ℂ)) ^ e c) = ((l : ℂ) - (a : ℂ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a]
    · have hδ : (l : ℂ) - (a : ℂ) ≠ 0 := by
        intro heq'; apply hal; ext; exact Nat.cast_injective (sub_eq_zero.mp heq').symm
      simp only [n, e, if_neg hal, ↓reduceIte, Nat.sub_zero, inv_pow, pow_add, pow_one]
      field_simp [pow_ne_zero (m a) hδ, hδ]
    · intro c hc hca
      have hcl := Finset.ne_of_mem_erase hc
      have hδ : (l : ℂ) - (c : ℂ) ≠ 0 := by
        intro heq'; apply hcl; ext; exact Nat.cast_injective (sub_eq_zero.mp heq').symm
      simp only [n, e, if_neg hcl, if_neg hca, add_zero, Nat.sub_zero, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hδ)]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hal, Finset.mem_univ a⟩) hnot
  rw [hC_prod, norm_mul, norm_mul, Complex.norm_natCast, norm_inv]
  have hnorm_sub : ‖(l : ℂ) - (a : ℂ)‖ = |(l : ℝ) - (a : ℝ)| := by
    rw [show ((l : ℂ) - (a : ℂ)) = (((l : ℝ) - (a : ℝ) : ℝ) : ℂ) by simp, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm_sub, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set D_e : ℕ := ∑ c ∈ Finset.univ.erase l, e c
  set D_l : ℕ := ∑ c ∈ Finset.univ.erase l, m c
  have hDe_eq : D_e = D_l := Finset.sum_congr rfl fun c hc => by
    simp [e, Finset.ne_of_mem_erase hc]
  have hDM : D_l + m l = Mtot :=
    Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ l)
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a' ∈ Finset.range (k - 1 + 1),
      ‖((Q_UT.coeff a').coeff (k - 1 - a')) *
        ((-1 : ℂ) ^ a' * (((m l - 1 + (k - 1) - (m l - 1)).factorial : ℕ) : ℂ) *
          if a' ≤ m l - 1 + (k - 1) - (m l - 1) then
            ((m l - 1).choose (m l - 1 + (k - 1) - (m l - 1) - a') : ℂ)
          else 0)‖ ≤
      (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
        (D_l : ℝ) ^ a' * (m l : ℝ) ^ (k - 1 - a') := by
    intro a' ha'
    have hak : a' ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    rw [show m l - 1 + (k - 1) - (m l - 1) = k - 1 by omega, if_pos hak]
    have hb_maj := majorant_prod_mul_geom_coeff_bound l a hal e (n l) a' (k - 1 - a')
    have hb_maj' : ‖(Q_UT.coeff a').coeff (k - 1 - a')‖ ≤
        (D_l.choose a' : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) := by
      have h1 : a' + (k - 1 - a') = k - 1 := by omega
      have hsym : (k - 1).choose (k - 1 - a') = (k - 1).choose a' := Nat.choose_symm hak
      dsimp only [D_e] at hDe_eq
      dsimp only at hb_maj
      rw [hDe_eq, h1, hsym] at hb_maj
      exact hb_maj
    have hD_choose : ((D_l.choose a' : ℕ) : ℝ) ≤ (D_l : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact choose_mul_factorial_le_pow D_l a'
    have hm_choose : ((m l - 1).choose (k - 1 - a') : ℝ) ≤
        (m l : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ) := by
      have hle_ml : (m l - 1).choose (k - 1 - a') ≤ (m l).choose (k - 1 - a') :=
        Nat.choose_le_choose _ (by omega)
      refine le_trans (Nat.cast_le.mpr hle_ml) ?_
      rw [le_div_iff₀ (by positivity)]
      exact choose_mul_factorial_le_pow (m l) (k - 1 - a')
    have hfac_eq : (((k - 1).factorial : ℕ) : ℝ) =
        (((k - 1).choose a' : ℕ) : ℝ) * ((a'.factorial : ℕ) : ℝ) *
          (((k - 1 - a').factorial : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hak).symm
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_natCast, ← mul_assoc]
    calc
      ‖(Q_UT.coeff a').coeff (k - 1 - a')‖ *
          (((k - 1).factorial : ℕ) : ℝ) * (((m l - 1).choose (k - 1 - a') : ℕ) : ℝ)
        ≤ ((D_l.choose a' : ℝ) * (((k - 1).choose a' : ℕ) : ℝ)) *
            (((k - 1).factorial : ℕ) : ℝ) *
            ((m l : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hb_maj' (by positivity)) hm_choose
            (by positivity) (by positivity)
      _ ≤ (((D_l : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ)) * (((k - 1).choose a' : ℕ) : ℝ)) *
            (((k - 1).factorial : ℕ) : ℝ) *
            ((m l : ℝ) ^ (k - 1 - a') / (((k - 1 - a').factorial : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hD_choose (by positivity)) (by positivity))
            (by positivity)
      _ = (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
            (D_l : ℝ) ^ a' * (m l : ℝ) ^ (k - 1 - a') := by
          rw [hfac_eq]
          have ha0' : ((a'.factorial : ℕ) : ℝ) ≠ 0 := by positivity
          have hk0' : (((k - 1 - a').factorial : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [ha0', hk0']
  calc
    ∑ a' ∈ Finset.range (k - 1 + 1), _
      ≤ ∑ a' ∈ Finset.range (k - 1 + 1),
          (((k - 1).choose a' : ℕ) : ℝ) * (((k - 1).choose a' : ℕ) : ℝ) *
            (D_l : ℝ) ^ a' * (m l : ℝ) ^ (k - 1 - a') := Finset.sum_le_sum hterm
    _ ≤ (2 * ((D_l + m l : ℕ) : ℝ)) ^ (k - 1) := offdiag_comb_sum_le (k - 1) D_l (m l)
    _ = (2 * (Mtot : ℝ)) ^ (k - 1) := by rw [hDM]

/-! ## Section 5: Zero-Free Exterior and Circle Product/Ratio Bounds (`Corollary A.4`) -/

private lemma real_geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ q / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hid : (1 - q) * ∑ k ∈ Finset.range n, q ^ (k + 1) = q * (1 - q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [le_div_iff₀' h1q, hid]
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  nlinarith

private lemma real_geom_sum_range_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + 2) ≤ q ^ 2 / (1 - q) := by
  have hmul : ∑ k ∈ Finset.range n, q ^ (k + 2) = q * ∑ k ∈ Finset.range n, q ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmul]
  calc
    q * ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ q * (q / (1 - q)) :=
      mul_le_mul_of_nonneg_left (real_geom_sum_range_le hq0 hq1 n) hq0
    _ = q ^ 2 / (1 - q) := by ring

private lemma eval_div_pow_eq_sum_sub {P : Polynomial ℂ} {M : ℕ} (hdeg : P.natDegree ≤ M)
    {z : ℂ} (hz : z ≠ 0) :
    P.eval z / z ^ M = ∑ k ∈ Finset.range (M + 1), P.coeff (M - k) / z ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k => P.coeff k * z ^ k / z ^ M) (M + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel]
  have hpow : z ^ M = z ^ (M - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkM]
  rw [hpow]
  have hzpow : z ^ k ≠ 0 := pow_ne_zero k hz
  have hzpow2 : z ^ (M - k) ≠ 0 := pow_ne_zero (M - k) hz
  field_simp [hzpow, hzpow2]

private lemma poly_div_pow_norm_le_of_coeff_bound {P : Polynomial ℂ} {M : ℕ} (hM : 1 ≤ M)
    (hdeg : P.natDegree ≤ M - 1) {C r : ℝ} (hC : 0 ≤ C) (hr : 2 < r)
    (hcoeff : ∀ k, 1 ≤ k → k ≤ M → ‖P.coeff (M - k)‖ ≤ C * (2 * (M : ℝ)) ^ (k - 1))
    {z : ℂ} (hz : r * (M : ℝ) ≤ ‖z‖) :
    ‖P.eval z / z ^ M‖ ≤ (1 / (r - 2) : ℝ) * (C / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrM : 0 < r * (M : ℝ) := by positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hrM.trans_le hz)
  rw [eval_div_pow_eq_sum_sub (hdeg.trans (Nat.sub_le M 1)) hz0, Finset.sum_range_succ']
  rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < M),
    zero_div, add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range M,
      ‖P.coeff (M - (k + 1)) / z ^ (k + 1)‖ ≤
        (C / (2 * (M : ℝ))) * (2 / r) ^ (k + 1) := by
    intro k hk
    have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
    rw [norm_div, norm_pow]
    have hc := hcoeff (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkM
    rw [Nat.add_sub_cancel] at hc
    have hpow_le : (r * (M : ℝ)) ^ (k + 1) ≤ ‖z‖ ^ (k + 1) :=
      pow_le_pow_left₀ hrM.le hz (k + 1)
    calc
      ‖P.coeff (M - (k + 1))‖ / ‖z‖ ^ (k + 1)
        ≤ (C * (2 * (M : ℝ)) ^ k) / (r * (M : ℝ)) ^ (k + 1) :=
          div_le_div₀ (by positivity) hc (by positivity) hpow_le
      _ = (C / (2 * (M : ℝ))) * (2 / r) ^ (k + 1) := by
          have hr0 : r ≠ 0 := by linarith
          have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
          rw [div_pow, mul_pow, mul_pow, pow_succ (2 : ℝ) k, pow_succ (r : ℝ) k, pow_succ (M : ℝ) k]
          field_simp [hr0, hM0]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hq0 : (0 : ℝ) ≤ 2 / r := by positivity
  have hq1 : (2 / r : ℝ) < 1 := (div_lt_one (by linarith)).mpr hr
  refine (mul_le_mul_of_nonneg_left (real_geom_sum_range_le hq0 hq1 M) (by positivity)).trans ?_
  have hr2 : r - 2 ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hr0 : r ≠ 0 := by linarith
  have hM0 : (M : ℝ) ≠ 0 := hMpos.ne'
  rw [show (1 - 2 / r : ℝ) = (r - 2) / r by field_simp [hr0]]
  rw [show (2 / r) / ((r - 2) / r) = 2 / (r - 2) by field_simp [hr0, hr2]]
  rw [show (C / (2 * (M : ℝ))) * (2 / (r - 2)) = (1 / (r - 2)) * (C / (M : ℝ)) by
    field_simp [hM0, hr2]]

private lemma hermiteM_diag_mul_mahlerN_div_sub_one_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r : ℝ} (hr : 2 < r)
    {z : ℂ} (hz : r * ((∑ c, m c : ℕ) : ℝ) ≤ ‖z‖) :
    ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c) - 1‖ ≤
      (3 / 8 : ℝ) / (r * (r - 2)) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hMpos : (0 : ℝ) < (Mtot : ℝ) := Nat.cast_pos.mpr hMtot
  have hrM : 0 < r * (Mtot : ℝ) := by positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hrM.trans_le hz)
  set P : Polynomial ℂ := hermiteM m j j * mahlerN m j j
  have hdeg : P.natDegree ≤ Mtot := by
    simpa [P, Mtot] using natDegree_hermiteM_mul_mahlerN_le m hm j j j
  rw [← Polynomial.eval_mul, eval_div_pow_eq_sum_sub hdeg hz0]
  rw [Finset.sum_range_succ']
  have hlead : P.coeff (Mtot - 0) / z ^ 0 = 1 := by
    rw [Nat.sub_zero, pow_zero, div_one]
    exact hermiteM_diag_mul_mahlerN_leading m hm j
  rw [hlead, add_sub_cancel_right]
  have hcoeff1 : P.coeff (Mtot - 1) = 0 := hermiteM_diag_mul_mahlerN_sub_one m hm j
  rcases Nat.eq_or_lt_of_le hMtot with hM1 | hM2
  · rw [← hM1, Finset.sum_range_one, Nat.zero_add, show 1 - 1 = Mtot - 1 by omega, hcoeff1,
      zero_div, norm_zero]
    exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (sub_nonneg.mpr hr.le))
  · rw [show Mtot = (Mtot - 1) + 1 by omega, Finset.sum_range_succ']
    rw [Nat.zero_add, show Mtot - 1 + 1 - 1 = Mtot - 1 by omega, hcoeff1, zero_div, add_zero]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (Mtot - 1),
        ‖P.coeff (Mtot - 1 + 1 - (k + 1 + 1)) / z ^ (k + 1 + 1)‖ ≤
          (3 / 32 : ℝ) * (2 / r) ^ (k + 2) := by
      intro k hk
      have hkM : k + 2 ≤ Mtot := by
        have := Finset.mem_range.mp hk
        omega
      rw [show Mtot - 1 + 1 - (k + 1 + 1) = Mtot - (k + 2) by omega,
        show k + 1 + 1 = k + 2 by omega, norm_div, norm_pow]
      have hc := hermiteM_diag_mul_mahlerN_coeff_norm_le m hm j
        (by omega : 2 ≤ k + 2) hkM
      have hpow_le : (r * (Mtot : ℝ)) ^ (k + 2) ≤ ‖z‖ ^ (k + 2) :=
        pow_le_pow_left₀ hrM.le hz (k + 2)
      calc
        ‖P.coeff (Mtot - (k + 2))‖ / ‖z‖ ^ (k + 2)
          ≤ ((3 / 32 : ℝ) * (2 * (Mtot : ℝ)) ^ (k + 2)) / (r * (Mtot : ℝ)) ^ (k + 2) :=
            div_le_div₀ (by positivity) hc (by positivity) hpow_le
        _ = (3 / 32 : ℝ) * (2 / r) ^ (k + 2) := by
            have hr0 : r ≠ 0 := by linarith
            have hM0 : (Mtot : ℝ) ≠ 0 := hMpos.ne'
            rw [div_pow, mul_pow, mul_pow]
            field_simp [hr0, hM0]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hq0 : (0 : ℝ) ≤ 2 / r := by positivity
    have hq1 : (2 / r : ℝ) < 1 := (div_lt_one (by linarith)).mpr hr
    refine (mul_le_mul_of_nonneg_left (real_geom_sum_range_sq_le hq0 hq1 (Mtot - 1))
      (by norm_num)).trans ?_
    have hr0 : r ≠ 0 := by linarith
    have hr2 : r - 2 ≠ 0 := sub_ne_zero.mpr hr.ne'
    rw [show (1 - 2 / r : ℝ) = (r - 2) / r by field_simp [hr0]]
    rw [show (2 / r) ^ 2 / ((r - 2) / r) = 4 / (r * (r - 2)) by field_simp [hr0, hr2]; ring]
    rw [show (3 / 32 : ℝ) * (4 / (r * (r - 2))) = (3 / 8 : ℝ) / (r * (r - 2)) by ring]

private lemma hermiteM_diag_mul_mahlerN_exterior_lower {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {w : ℂ}
    (hw : (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (373 / 448 : ℝ) * ‖w‖ ^ (∑ c, m c) ≤ ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j
    (by norm_num : (2 : ℝ) < 14 / 5) hw
  have hnum : (3 / 8 : ℝ) / ((14 / 5 : ℝ) * ((14 / 5 : ℝ) - 2)) = 75 / 448 := by norm_num
  rw [hnum] at hb
  have h1 : (373 / 448 : ℝ) ≤
      ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c)‖ := by
    have htri : (1 : ℝ) ≤ ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c)‖ +
        ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c) - 1‖ := by
      have hsub := norm_sub_le
        ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c))
        ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c) - 1)
      simpa using hsub
    linarith
  rw [norm_div, norm_pow] at h1
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hpow_pos : 0 < ‖w‖ ^ (∑ c, m c) := pow_pos hw_pos _
  exact (le_div_iff₀ hpow_pos).mp h1

private lemma hermiteM_diag_ne_zero_exterior {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {w : ℂ}
    (hw : (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (hermiteM m j j).eval w ≠ 0 := by
  have hlow := hermiteM_diag_mul_mahlerN_exterior_lower m hm j hw
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hpos : (0 : ℝ) < ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ :=
    lt_of_lt_of_le (by positivity) hlow
  exact (mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).1

private lemma mahlerN_diag_ne_zero_exterior {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {w : ℂ}
    (hw : (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (mahlerN m j j).eval w ≠ 0 := by
  have hlow := hermiteM_diag_mul_mahlerN_exterior_lower m hm j hw
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hpos : (0 : ℝ) < ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ :=
    lt_of_lt_of_le (by positivity) hlow
  exact (mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).2

private lemma hermiteM_diag_mul_mahlerN_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {z : ℂ}
    (hz : ‖z‖ = (9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)‖ ≤ (31 / 30 : ℝ) := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j
    (by norm_num : (2 : ℝ) < 9 / 2) hz.ge
  have hnum : (3 / 8 : ℝ) / ((9 / 2 : ℝ) * ((9 / 2 : ℝ) - 2)) = 1 / 30 := by norm_num
  rw [hnum] at hb
  have htri : ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)‖ ≤
      ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c) - 1‖ + ‖(1 : ℂ)‖ :=
    norm_le_norm_sub_add _ _
  rw [norm_one] at htri
  linarith

private lemma hermiteM_offdiag_mul_mahlerN_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {j a : Fin (d + 1)} (hja : j ≠ a) {z : ℂ}
    (hz : ‖z‖ = (9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ (∑ c, m c)‖ ≤
      (2 / 5 : ℝ) * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hdeg : (hermiteM m j j * mahlerN m j a).natDegree ≤ Mtot - 1 := by
    have hd := natDegree_hermiteM_mul_mahlerN_le m hm j j a
    simpa [Mtot, if_neg hja] using hd
  have hC : 0 ≤ (m a : ℝ) / |(j : ℝ) - (a : ℝ)| := by positivity
  have hb := poly_div_pow_norm_le_of_coeff_bound hMtot hdeg hC (by norm_num : (2 : ℝ) < 9 / 2)
    (fun k hk1 hkM => hermiteM_offdiag_mul_mahlerN_coeff_norm_le m hm hja hk1 hkM) hz.ge
  rw [Polynomial.eval_mul] at hb
  refine hb.trans_eq ?_
  rw [show (1 / ((9 / 2 : ℝ) - 2) : ℝ) = 2 / 5 by norm_num, div_div]

private lemma hermiteM_ratio_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {a l : Fin (d + 1)} (hal : a ≠ l) {w : ℂ}
    (hw : ‖w‖ = (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m a l).eval w / (hermiteM m l l).eval w‖ ≤
      (560 / 373 : ℝ) * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hdeg : (hermiteM m a l * mahlerN m l l).natDegree ≤ Mtot - 1 := by
    have hd := natDegree_hermiteM_mul_mahlerN_le m hm a l l
    simpa [Mtot, if_neg hal.symm] using hd
  have hC : 0 ≤ (m l : ℝ) / |(l : ℝ) - (a : ℝ)| := by positivity
  have hnum := poly_div_pow_norm_le_of_coeff_bound hMtot hdeg hC (by norm_num : (2 : ℝ) < 14 / 5)
    (fun k hk1 hkM => hermiteM_ratio_mul_mahlerN_coeff_norm_le m hm hal hk1 hkM) hw.ge
  rw [Polynomial.eval_mul] at hnum
  have hN0 : (mahlerN m l l).eval w ≠ 0 := mahlerN_diag_ne_zero_exterior m hm l hw.ge
  have hQ0 : (hermiteM m l l).eval w ≠ 0 := hermiteM_diag_ne_zero_exterior m hm l hw.ge
  have hw0 : w ≠ 0 := by
    have hpos : (0 : ℝ) < (14 / 5 : ℝ) * (Mtot : ℝ) := by positivity
    exact norm_pos_iff.mp (hw ▸ hpos)
  have heq : (hermiteM m a l).eval w / (hermiteM m l l).eval w =
      ((hermiteM m a l).eval w * (mahlerN m l l).eval w / w ^ Mtot) /
        ((hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot) := by
    field_simp [hQ0, hN0, pow_ne_zero Mtot hw0]
  rw [heq, norm_div]
  have hden_low : (373 / 448 : ℝ) ≤
      ‖(hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖ := by
    have hlow := hermiteM_diag_mul_mahlerN_exterior_lower m hm l hw.ge
    have hpow_pos : 0 < ‖w‖ ^ Mtot := by
      have : (0 : ℝ) < (14 / 5 : ℝ) * (Mtot : ℝ) := by positivity
      exact pow_pos (hw ▸ this) Mtot
    rw [norm_div, norm_pow]
    exact (le_div_iff₀ hpow_pos).mpr hlow
  calc
    ‖(hermiteM m a l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖ /
        ‖(hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖
      ≤ ((1 / ((14 / 5 : ℝ) - 2)) * ((m l : ℝ) / |(l : ℝ) - (a : ℝ)| / (Mtot : ℝ))) /
          (373 / 448 : ℝ) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden_low
    _ = (560 / 373 : ℝ) * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * (Mtot : ℝ))) := by
        rw [div_div]
        ring

/-! ## Section 6: Exterior MMP, Eigenvalue Bound, and Wronskian Stability (`Theorem A.5`) -/

private lemma poly_nonzero_on_sphere_exists {P : Polynomial ℂ} (hP : P ≠ 0) {R : ℝ}
    (hR : 0 < R) : ∃ w ∈ sphere (0 : ℂ) R, P.eval w ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hball : ∀ w ∈ ball (0 : ℂ) R, P.eval w = 0 := by
    intro w hw
    have hnorm : ‖P.eval w‖ ≤ 0 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        P.differentiable.diffContOnCl (fun z hz => ?_) (subset_closure hw)
      rw [frontier_ball 0 hR.ne'] at hz
      simp [hnone z hz]
    exact norm_le_zero_iff.mp hnorm
  let zR : ℕ → ℝ := fun n => (R / 2 : ℝ) / ((n + 1 : ℕ) : ℝ)
  let z : ℕ → ℂ := fun n => (zR n : ℂ)
  have hz_inj : Function.Injective z := by
    intro a b hab
    have hre := congrArg Complex.re hab
    change zR a = zR b at hre
    dsimp only [zR] at hre
    have heq : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
      have hdiv : ((a + 1 : ℕ) : ℝ)⁻¹ = ((b + 1 : ℕ) : ℝ)⁻¹ :=
        mul_left_cancel₀ (half_pos hR).ne' (by simpa [div_eq_mul_inv] using hre)
      exact inv_injective hdiv
    exact Nat.succ.inj (Nat.cast_injective heq)
  have hz_mem : ∀ n : ℕ, z n ∈ P.roots.toFinset := by
    intro n
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    apply hball
    rw [mem_ball_zero_iff]
    have hpos : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hnonneg : 0 ≤ zR n := div_nonneg (half_pos hR).le (by positivity)
    calc
      ‖z n‖ = zR n := Complex.norm_of_nonneg hnonneg
      _ ≤ R / 2 := div_le_self (half_pos hR).le hpos
      _ < R := half_lt_self hR
  have hsub : (Finset.range (P.natDegree + 1)).image z ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact hz_mem n
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range] at hcard
  have hle : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le P.roots).trans P.card_roots'
  omega

private lemma poly_exists_isMaxOn_sphere_ratio {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (l : Fin (d + 1)) (A : Polynomial ℂ) :
    ∃ w0 ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
      (∀ w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
        ‖A.eval w / (hermiteM m l l).eval w‖ ≤ ‖A.eval w0 / (hermiteM m l l).eval w0‖) ∧
      (A ≠ 0 → 0 < ‖A.eval w0 / (hermiteM m l l).eval w0‖) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set ρ1 : ℝ := (14 / 5 : ℝ) * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  have hcomp : IsCompact (sphere (0 : ℂ) ρ1) := isCompact_sphere 0 ρ1
  have hne : (sphere (0 : ℂ) ρ1).Nonempty := NormedSpace.sphere_nonempty.mpr hρ1.le
  have hcont : ContinuousOn (fun w : ℂ => ‖A.eval w / (hermiteM m l l).eval w‖)
      (sphere (0 : ℂ) ρ1) := by
    refine ContinuousOn.norm ?_
    refine A.continuous.continuousOn.div (hermiteM m l l).continuous.continuousOn ?_
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact hermiteM_diag_ne_zero_exterior m hm l hw.ge
  obtain ⟨w0, hw0, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨w0, hw0, fun w hw => hmax hw, ?_⟩
  intro hA0
  obtain ⟨w1, hw1, hAw1⟩ := poly_nonzero_on_sphere_exists hA0 hρ1
  have hQ0 : (hermiteM m l l).eval w1 ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hw1
    exact hermiteM_diag_ne_zero_exterior m hm l hw1.ge
  exact lt_of_lt_of_le (norm_pos_iff.mpr (div_ne_zero hAw1 hQ0)) (hmax hw1)

private lemma exterior_mmp_ratio_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (l : Fin (d + 1)) (A : Polynomial ℂ) (hA : A.natDegree < m l)
    {M : ℝ} (hM : ∀ w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
      ‖A.eval w / (hermiteM m l l).eval w‖ ≤ M)
    {z : ℂ} (hz : (14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) < ‖z‖) :
    ‖A.eval z / (hermiteM m l l).eval z‖ ≤
      ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ) / ‖z‖) * M := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set ρ1 : ℝ := (14 / 5 : ℝ) * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  set Q : Polynomial ℂ := hermiteM m l l
  have hml : 1 ≤ m l := hm l
  have hA_deg : A.natDegree ≤ m l - 1 := by omega
  have hQ_deg : Q.natDegree ≤ m l := by simpa [Q] using hermiteM_natDegree_le m hm l l
  set P1 : Polynomial ℂ := Polynomial.reflect (m l - 1) A
  set Q1 : Polynomial ℂ := Polynomial.reflect (m l) Q
  let R : ℂ → ℂ := fun u => P1.eval u / Q1.eval u
  have hQ1_ne : ∀ u ∈ closedBall (0 : ℂ) ρ1⁻¹, Q1.eval u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q1, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le (m l)), tsub_zero]
      rw [show Q = hermiteM m l l by rfl, coeff_hermiteM_diag]
      apply inv_ne_zero
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
      refine Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ ?_
      intro heq
      apply Finset.ne_of_mem_erase hc
      ext
      exact Nat.cast_injective (sub_eq_zero.mp heq).symm
    · have hu_le : ‖u‖ ≤ ρ1⁻¹ := mem_closedBall_zero_iff.mp hu
      have hw_ge : ρ1 ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ (norm_pos_iff.mpr hu0) hρ1).mp hu_le
      let _inst : Invertible (u⁻¹ : ℂ) := invertibleOfNonzero (inv_ne_zero hu0)
      have href := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ (m l) Q hQ_deg
      change Q1.eval (⅟(u⁻¹)) * (u⁻¹) ^ (m l) = Q.eval u⁻¹ at href
      rw [invOf_eq_inv, inv_inv] at href
      have hQw : Q.eval u⁻¹ ≠ 0 := hermiteM_diag_ne_zero_exterior m hm l hw_ge
      intro hQ1_0
      rw [hQ1_0, zero_mul] at href
      exact hQw href.symm
  have hR_dc : DiffContOnCl ℂ R (ball 0 ρ1⁻¹) := by
    refine ⟨fun u hu => ?_, ?_⟩
    · refine DifferentiableAt.differentiableWithinAt ?_
      exact P1.differentiableAt.div Q1.differentiableAt (hQ1_ne u (ball_subset_closedBall hu))
    · rw [closure_ball 0 (inv_pos.mpr hρ1).ne']
      exact P1.continuous.continuousOn.div Q1.continuous.continuousOn hQ1_ne
  have hR_rel : ∀ z0 : ℂ, z0 ≠ 0 →
      R z0⁻¹ = z0 * (A.eval z0 / Q.eval z0) := by
    intro z0 hz0
    let _inst : Invertible z0 := invertibleOfNonzero hz0
    have hrefA := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z0 (m l - 1) A hA_deg
    have hrefQ := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z0 (m l) Q hQ_deg
    change P1.eval (⅟z0) * z0 ^ (m l - 1) = A.eval z0 at hrefA
    change Q1.eval (⅟z0) * z0 ^ (m l) = Q.eval z0 at hrefQ
    rw [invOf_eq_inv] at hrefA hrefQ
    by_cases hQz : Q.eval z0 = 0
    · have hQ1z : Q1.eval z0⁻¹ = 0 := by
        rw [hQz] at hrefQ
        exact (mul_eq_zero.mp hrefQ).resolve_right (pow_ne_zero _ hz0)
      simp [R, hQz, hQ1z]
    · have hQ1z : Q1.eval z0⁻¹ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrefQ
        exact hQz hrefQ.symm
      rw [← hrefA, ← hrefQ]
      have hpow : z0 ^ (m l) = z0 ^ (m l - 1) * z0 := by
        rw [← pow_succ, show m l - 1 + 1 = m l by omega]
      rw [hpow]
      have hzpow : z0 ^ (m l - 1) ≠ 0 := pow_ne_zero _ hz0
      dsimp only [R]
      field_simp [hQ1z, hzpow, hz0]
  have hfrontier : ∀ u ∈ frontier (ball (0 : ℂ) ρ1⁻¹), ‖R u‖ ≤ ρ1 * M := by
    intro u hu
    rw [frontier_ball 0 (inv_pos.mpr hρ1).ne', mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (hu ▸ inv_pos.mpr hρ1)
    have hwnorm : ‖u⁻¹‖ = ρ1 := by rw [norm_inv, hu, inv_inv]
    have hw_sph : u⁻¹ ∈ sphere (0 : ℂ) ρ1 := mem_sphere_zero_iff_norm.mpr hwnorm
    have heq := hR_rel u⁻¹ (inv_ne_zero hu0)
    rw [inv_inv] at heq
    rw [heq, norm_mul, hwnorm]
    exact mul_le_mul_of_nonneg_left (hM u⁻¹ hw_sph) hρ1.le
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ1.trans hz)
  have hzu_mem : z⁻¹ ∈ closure (ball (0 : ℂ) ρ1⁻¹) := by
    rw [closure_ball 0 (inv_pos.mpr hρ1).ne', mem_closedBall_zero_iff, norm_inv]
    exact (inv_lt_inv₀ (hρ1.trans hz) hρ1).mpr hz |>.le
  have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hR_dc
    hfrontier hzu_mem
  rw [hR_rel z hz0, norm_mul] at hmmp
  have hzpos : 0 < ‖z‖ := hρ1.trans hz
  calc
    ‖A.eval z / Q.eval z‖ = (‖z‖ * ‖A.eval z / Q.eval z‖) / ‖z‖ := by
        field_simp [hzpos.ne']
    _ ≤ (ρ1 * M) / ‖z‖ := div_le_div_of_nonneg_right hmmp hzpos.le
    _ = (ρ1 / ‖z‖) * M := by ring

private lemma multiset_prod_sub_one_norm_le (s : Multiset ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hs : ∀ ν ∈ s, ‖ν - 1‖ ≤ η) :
    ‖s.prod - 1‖ ≤ (1 + η) ^ s.card - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons ν t ih =>
    have hν : ‖ν - 1‖ ≤ η := hs ν (Multiset.mem_cons_self ν t)
    have ht : ‖t.prod - 1‖ ≤ (1 + η) ^ t.card - 1 :=
      ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have hid : ν * t.prod - 1 = (ν - 1) * (t.prod - 1) + (ν - 1) + (t.prod - 1) := by ring
    rw [hid]
    have htri : ‖(ν - 1) * (t.prod - 1) + (ν - 1) + (t.prod - 1)‖ ≤
        ‖ν - 1‖ * ‖t.prod - 1‖ + ‖ν - 1‖ + ‖t.prod - 1‖ := by
      calc
        ‖(ν - 1) * (t.prod - 1) + (ν - 1) + (t.prod - 1)‖
          ≤ ‖(ν - 1) * (t.prod - 1) + (ν - 1)‖ + ‖t.prod - 1‖ := norm_add_le _ _
        _ ≤ ‖(ν - 1) * (t.prod - 1)‖ + ‖ν - 1‖ + ‖t.prod - 1‖ := by
            linarith [norm_add_le ((ν - 1) * (t.prod - 1)) (ν - 1)]
        _ = ‖ν - 1‖ * ‖t.prod - 1‖ + ‖ν - 1‖ + ‖t.prod - 1‖ := by rw [norm_mul]
    have hprod1 : 0 ≤ ‖t.prod - 1‖ := norm_nonneg _
    nlinarith

private lemma norm_det_one_add_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) {η : ℝ} (hη : 0 ≤ η)
    (heig : ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → P *ᵥ v = μ • v → ‖μ‖ ≤ η) :
    ‖(1 + P).det - 1‖ ≤ (1 + η) ^ Fintype.card ι - 1 := by
  rw [Matrix.det_eq_prod_roots_charpoly (1 + P)]
  have hcard : (Matrix.charpoly (1 + P)).roots.card = Fintype.card ι := by
    rw [← (IsAlgClosed.splits (1 + P).charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  rw [← hcard]
  refine multiset_prod_sub_one_norm_le _ hη fun ν hν => ?_
  have hroot : (1 + P).charpoly.IsRoot ν := (Polynomial.mem_roots
    (Matrix.charpoly_monic (1 + P)).ne_zero).mp hν
  have hdet0 : (Matrix.scalar ι (ν - 1) - P).det = 0 := by
    have hev := Matrix.eval_charpoly (1 + P) ν
    rw [hroot.eq_zero] at hev
    have hmat : Matrix.scalar ι ν - (1 + P) = Matrix.scalar ι (ν - 1) - P := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      ring
    rw [← hmat]
    exact hev.symm
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hPm : P *ᵥ v = (ν - 1) • v := by
    have hsub : (Matrix.scalar ι (ν - 1) *ᵥ v) - (P *ᵥ v) = 0 := by
      simpa [Matrix.sub_mulVec] using hmul
    have hs : Matrix.scalar ι (ν - 1) *ᵥ v = (ν - 1) • v := by
      ext i
      simp [Matrix.mulVec, Matrix.scalar_apply]
    rw [hs] at hsub
    exact (sub_eq_zero.mp hsub).symm
  exact heig (ν - 1) v hv0 hPm

private noncomputable def hpF1Bound {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) : ℝ :=
  if j = a then (31 / 30 : ℝ)
  else (2 / 5 : ℝ) * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private noncomputable def hpF2Bound {d : ℕ} (m : Fin (d + 1) → ℕ) (l a : Fin (d + 1)) : ℝ :=
  if a = l then (1 : ℝ)
  else (560 / 373 : ℝ) * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private lemma hpF1Bound_nonneg {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) :
    0 ≤ hpF1Bound m j a := by
  dsimp only [hpF1Bound]
  split_ifs <;> positivity

private lemma hpF2Bound_nonneg {d : ℕ} (m : Fin (d + 1) → ℕ) (l a : Fin (d + 1)) :
    0 ≤ hpF2Bound m l a := by
  dsimp only [hpF2Bound]
  split_ifs <;> positivity

private lemma master_contour_weighted_bound {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (A B : Fin (d + 1) → Polynomial ℂ) (hA : ∀ j, (A j).natDegree < m j)
    (hB : ∀ j, (B j).natDegree < m j) (hA0 : A 0 = 0)
    (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ))))
    (hΦ_bd : ∀ j, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ)
    (hcong : ∀ k < ∑ c, m c,
      iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0)
    (M : Fin (d + 1) → ℝ) (hM0 : ∀ j, j ≠ 0 → 0 ≤ M j)
    (hM_bd : ∀ j, j ≠ 0 →
      ∀ w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
        ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j)
    {l : Fin (d + 1)} (hl : l ≠ 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ))) :
    ‖(B l).eval w / (hermiteM m l l).eval w‖ ≤
      δ * (M l + (28 / 17 : ℝ) * ∑ j ∈ Finset.univ.erase 0, M j *
        ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set ρ1 : ℝ := (14 / 5 : ℝ) * (Mtot : ℝ)
  set ρ0 : ℝ := (9 / 2 : ℝ) * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  have hρ0 : 0 < ρ0 := by positivity
  have hρ10 : ρ1 < ρ0 := by
    dsimp only [ρ1, ρ0]
    have hMp : (0 : ℝ) < (Mtot : ℝ) := by positivity
    linarith
  have hw_norm : ‖w‖ = ρ1 := mem_sphere_zero_iff_norm.mp hw
  have hw_ball : w ∈ ball (0 : ℂ) ρ0 := mem_ball_zero_iff.mpr (hw_norm ▸ hρ10)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hρ1)
  have hQl0 : (hermiteM m l l).eval w ≠ 0 := hermiteM_diag_ne_zero_exterior m hm l hw_norm.ge
  have hΦ_cl : ∀ j : Fin (d + 1), ∀ z ∈ closedBall (0 : ℂ) ρ0, ‖Φ j z‖ ≤ δ := by
    intro j z hz
    by_cases hj0 : j = 0
    · subst hj0; simpa [hΦ0] using hδ
    · rw [← closure_ball 0 hρ0.ne'] at hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hΦ_dc j hj0) ?_ hz
      intro z' hz'
      rw [frontier_ball 0 hρ0.ne'] at hz'
      exact hΦ_bd j hj0 z' hz'
  let F : Fin (d + 1) → ℂ → ℂ := fun j z => (A j).eval z * Φ j z
  have hF_dc : ∀ j, DiffContOnCl ℂ (F j) (ball 0 ρ0) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simpa [F, hA0] using diffContOnCl_const (c := (0 : ℂ)) (s := ball (0 : ℂ) ρ0)
    · refine ⟨(A j).differentiable.differentiableOn.mul (hΦ_dc j hj0).differentiableOn, ?_⟩
      exact (A j).continuous.continuousOn.mul (hΦ_dc j hj0).continuousOn
  have hid := master_contour_identity m hm hρ0 B hB F hF_dc hcong l hw_ball hw0
  let g : ℂ → ℂ := fun z =>
    (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
      F j z * (mahlerN m j a).eval z * ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) /
      (z ^ Mtot * (z - w))
  have hdiv_id : (B l).eval w / (hermiteM m l l).eval w =
      F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z := by
    have hconst : (∮ z in C(0, ρ0),
        (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
          F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
          (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w =
        ∮ z in C(0, ρ0), g z := by
      rw [div_eq_mul_inv, mul_comm _ ((hermiteM m l l).eval w)⁻¹,
        ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
      dsimp only [g]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm ((hermiteM m l l).eval w)⁻¹]
      ring
    calc
      (B l).eval w / (hermiteM m l l).eval w
        = (F l w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
            (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
              F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
              (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w := by rw [hid]
      _ = F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ((∮ z in C(0, ρ0),
            (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
              F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
              (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w) := by ring
      _ = F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z := by
          rw [hconst]
  have hg_bd : ∀ z ∈ sphere (0 : ℂ) ρ0,
      ‖g z‖ ≤ (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by
    intro z hz
    have hz_norm : ‖z‖ = ρ0 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hρ0)
    have hzw_norm : ρ0 - ρ1 ≤ ‖z - w‖ := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
      linarith
    have hzw_pos : 0 < ρ0 - ρ1 := sub_pos.mpr hρ10
    have hzw0 : z - w ≠ 0 := norm_pos_iff.mp (hzw_pos.trans_le hzw_norm)
    have hg_rew : g z =
        (∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) / (z - w) := by
      have hsum_j : ∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
          F j z * (mahlerN m j a).eval z * ((hermiteM m a l).eval w / (hermiteM m l l).eval w) =
          ∑ j ∈ Finset.univ.erase 0, ∑ a : Fin (d + 1),
            F j z * (mahlerN m j a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) := by
        rw [Finset.sum_comm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
        have hzero0 : ∑ a : Fin (d + 1),
            F 0 z * (mahlerN m 0 a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [F, hA0]
        rw [hzero0, zero_add]
      have hdiv_z :
          (∑ j ∈ Finset.univ.erase 0, ∑ a : Fin (d + 1),
            F j z * (mahlerN m j a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) / z ^ Mtot =
          ∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
            ∑ a : Fin (d + 1),
              ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hQj0 : (hermiteM m j j).eval z ≠ 0 :=
          hermiteM_diag_ne_zero_exterior m hm j (hρ10.le.trans hz_norm.ge)
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [F]
        field_simp [hQj0, pow_ne_zero Mtot hz0]
      dsimp only [g]
      rw [hsum_j, div_mul_eq_div_div, hdiv_z]
    rw [hg_rew, norm_div]
    have hnum_bd :
        ‖∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
        δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hΦj : ‖Φ j z‖ ≤ δ := hΦ_cl j z (mem_closedBall_zero_iff.mpr hz_norm.le)
      have hAj : ‖(A j).eval z / (hermiteM m j j).eval z‖ ≤ (ρ1 / ρ0) * M j := by
        have hmmp := exterior_mmp_ratio_le m hm j (A j) (hA j) (hM_bd j hj0)
          (hz_norm ▸ hρ10)
        simpa [Mtot, ρ1, hz_norm] using hmmp
      have hF12 :
          ‖∑ a : Fin (d + 1),
              ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
          ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
        have hf1 : ‖(hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot‖ ≤
            hpF1Bound m j a := by
          dsimp only [hpF1Bound]
          by_cases hja : j = a
          · subst hja
            rw [if_pos rfl]
            exact hermiteM_diag_mul_mahlerN_circle_upper m hm j hz_norm
          · rw [if_neg hja]
            exact hermiteM_offdiag_mul_mahlerN_circle_upper m hm hja hz_norm
        have hf2 : ‖(hermiteM m a l).eval w / (hermiteM m l l).eval w‖ ≤ hpF2Bound m l a := by
          dsimp only [hpF2Bound]
          by_cases hal : a = l
          · subst hal
            rw [if_pos rfl, div_self hQl0, norm_one]
          · rw [if_neg hal]
            exact hermiteM_ratio_circle_upper m hm hal hw_norm
        exact mul_le_mul hf1 hf2 (norm_nonneg _) (hpF1Bound_nonneg m j a)
      rw [norm_mul, norm_mul]
      calc
        ‖Φ j z‖ * ‖(A j).eval z / (hermiteM m j j).eval z‖ * ‖∑ a : Fin (d + 1), _‖
          ≤ (δ * ((ρ1 / ρ0) * M j)) * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by
            refine mul_le_mul (mul_le_mul hΦj hAj (norm_nonneg _) hδ) hF12 (norm_nonneg _) ?_
            exact mul_nonneg hδ (mul_nonneg (by positivity) (hM0 j hj0))
        _ = δ * (ρ1 / ρ0) * (M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) := by
            ring
    have hsum_nonneg : 0 ≤ δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by
      refine mul_nonneg (mul_nonneg hδ (by positivity)) (Finset.sum_nonneg fun j hj => ?_)
      exact mul_nonneg (hM0 j (Finset.ne_of_mem_erase hj))
        (Finset.sum_nonneg fun a _ => mul_nonneg (hpF1Bound_nonneg _ _ _) (hpF2Bound_nonneg _ _ _))
    calc
      ‖∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ / ‖z - w‖
        ≤ (δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
            M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) / (ρ0 - ρ1) :=
          div_le_div₀ hsum_nonneg hnum_bd hzw_pos hzw_norm
      _ = (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) * ∑ j ∈ Finset.univ.erase 0,
            M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a := by ring
  have hint_bd :
      ‖(2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖ ≤
        δ * ((28 / 17 : ℝ) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) := by
    have hsm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ0.le hg_bd
    rw [smul_eq_mul] at hsm
    refine hsm.trans_eq ?_
    have hM0_ne : (Mtot : ℝ) ≠ 0 := by positivity
    have hpref : ρ0 * (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) = δ * (28 / 17 : ℝ) := by
      dsimp only [ρ1, ρ0]
      field_simp [hM0_ne]
      ring
    rw [← mul_assoc, hpref, mul_assoc]
  have hfirst_bd : ‖F l w / (hermiteM m l l).eval w‖ ≤ δ * M l := by
    have heq : F l w / (hermiteM m l l).eval w =
        Φ l w * ((A l).eval w / (hermiteM m l l).eval w) := by
      dsimp only [F]
      ring
    rw [heq, norm_mul]
    have hΦl : ‖Φ l w‖ ≤ δ :=
      hΦ_cl l w (mem_closedBall_zero_iff.mpr (hw_norm ▸ hρ10.le))
    exact mul_le_mul hΦl (hM_bd l hl w hw) (norm_nonneg _) hδ
  rw [hdiv_id]
  calc
    ‖F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖
      ≤ ‖F l w / (hermiteM m l l).eval w‖ + ‖(2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖ :=
        norm_sub_le _ _
    _ ≤ δ * M l + δ * ((28 / 17 : ℝ) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) :=
        add_le_add hfirst_bd hint_bd
    _ = δ * (M l + (28 / 17 : ℝ) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1Bound m j a * hpF2Bound m l a) := by ring

private noncomputable def wronskianMat (n : ℕ) (f : Fin n → ℂ → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun r s => iteratedDeriv (r : ℕ) (f s) 0

private noncomputable def polysOfVec {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) : Polynomial ℂ :=
  ∑ i : Fin (m j), Polynomial.C (v (e ⟨j, i⟩)) * Polynomial.X ^ (i : ℕ)

private lemma polysOfVec_natDegree_lt {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) :
    (polysOfVec m e v j).natDegree < m j := by
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨hm j, fun i _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt

private lemma polysOfVec_coeff {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) (i : Fin (m j)) :
    (polysOfVec m e v j).coeff (i : ℕ) = v (e ⟨j, i⟩) := by
  dsimp only [polysOfVec]
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i' _ hi'
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hi' (Fin.ext h.symm))]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

private lemma polysOfVec_eq_zero_iff {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) :
    (∀ j, polysOfVec m e v j = 0) ↔ v = 0 := by
  constructor
  · intro h
    ext s
    have hcoeff := congrArg (fun p => Polynomial.coeff p (e.symm s).2) (h (e.symm s).1)
    rw [polysOfVec_coeff] at hcoeff
    simpa [Sigma.eta] using hcoeff
  · intro hv j
    subst hv
    simp [polysOfVec]

private lemma wronskianMat_mulVec_eq_iteratedDeriv {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (f : Fin (∑ c, m c) → ℂ → ℂ) (G : Fin (d + 1) → ℂ → ℂ)
    (hG_cd : ∀ j, ContDiffAt ℂ (∑ c, m c) (G j) 0)
    (hf : ∀ j i w, f (e ⟨j, i⟩) w = w ^ (i : ℕ) * G j w)
    (v : Fin (∑ c, m c) → ℂ) (r : Fin (∑ c, m c)) :
    (wronskianMat (∑ c, m c) f *ᵥ v) r =
      iteratedDeriv (r : ℕ)
        (fun z : ℂ => ∑ j : Fin (d + 1), (polysOfVec m e v j).eval z * G j z) 0 := by
  have hterm_cd : ∀ j (i : Fin (m j)),
      ContDiffAt ℂ (r : ℕ) (fun z : ℂ => (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z) 0 := by
    intro j i
    exact (contDiffAt_const.mul (contDiffAt_id.pow _)).mul
      ((hG_cd j).of_le (by exact_mod_cast r.isLt.le))
  have hsum_j : ∀ j : Fin (d + 1),
      (fun z : ℂ => (polysOfVec m e v j).eval z * G j z) =
        fun z : ℂ => ∑ i : Fin (m j), (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z := by
    intro j
    ext z
    simp [polysOfVec, Polynomial.eval_finsetSum, Finset.sum_mul]
  have hsum_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (r : ℕ) (fun z : ℂ => (polysOfVec m e v j).eval z * G j z) 0 := by
    intro j
    rw [hsum_j j]
    exact ContDiffAt.sum fun i _ => hterm_cd j i
  calc
    (wronskianMat (∑ c, m c) f *ᵥ v) r
      = ∑ s : Fin (∑ c, m c), iteratedDeriv (r : ℕ) (f s) 0 * v s := by
          simp [wronskianMat, Matrix.mulVec, dotProduct]
    _ = ∑ x : (Σ j : Fin (d + 1), Fin (m j)),
          iteratedDeriv (r : ℕ) (f (e x)) 0 * v (e x) :=
          (Equiv.sum_comp e (fun s => iteratedDeriv (r : ℕ) (f s) 0 * v s)).symm
    _ = ∑ j : Fin (d + 1), ∑ i : Fin (m j),
          iteratedDeriv (r : ℕ) (f (e ⟨j, i⟩)) 0 * v (e ⟨j, i⟩) := Fintype.sum_sigma _
    _ = ∑ j : Fin (d + 1), ∑ i : Fin (m j),
          iteratedDeriv (r : ℕ) (fun z : ℂ => (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z) 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hfn : f (e ⟨j, i⟩) = fun z : ℂ => z ^ (i : ℕ) * G j z := funext (hf j i)
          rw [hfn, mul_comm _ (v (e ⟨j, i⟩)), ← iteratedDeriv_const_mul_field]
          congr 1
          ext z
          ring
    _ = ∑ j : Fin (d + 1),
          iteratedDeriv (r : ℕ) (fun z : ℂ => (polysOfVec m e v j).eval z * G j z) 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsum_j j, ← iteratedDeriv_fun_sum (fun i _ => hterm_cd j i)]
    _ = iteratedDeriv (r : ℕ)
          (fun z : ℂ => ∑ j : Fin (d + 1), (polysOfVec m e v j).eval z * G j z) 0 :=
          (iteratedDeriv_fun_sum (fun j _ => hsum_cd j)).symm

private lemma general_wronskian_stability {d Mtot : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (hM : Mtot = ∑ c, m c)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin Mtot)
    (f_pert f_exp : Fin Mtot → ℂ → ℂ)
    (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (K_op : ℝ) (hK : 0 ≤ K_op)
    (hf_exp : ∀ j i w, f_exp (e ⟨j, i⟩) w = w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w))
    (hf_pert : ∀ j i w,
      f_pert (e ⟨j, i⟩) w = w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)))
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * (Mtot : ℝ))))
    (hKop : ∀ (μ : ℂ) (A B : Fin (d + 1) → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < Mtot, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ K_op * δ) :
    complexWronskian Mtot f_exp 0 ≠ 0 ∧
      ‖complexWronskian Mtot f_pert 0 / complexWronskian Mtot f_exp 0 - 1‖ ≤
        (1 + K_op * δ) ^ (∑ j ∈ Finset.univ.erase 0, m j) - 1 := by
  subst hM
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm 0).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  set ρ0 : ℝ := (9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)
  have hρ0 : 0 < ρ0 := by positivity
  have hΦ_cd : ∀ j : Fin (d + 1), ContDiffAt ℂ (∑ c, m c) (Φ j) 0 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [hΦ0]; exact contDiffAt_const
    · have h0nhds : ball (0 : ℂ) ρ0 ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hρ0)
      exact (((hΦ_dc j hj0).differentiableOn.contDiffOn isOpen_ball).contDiffAt h0nhds).of_le
        le_top
  have hG_exp_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w)) 0 :=
    fun j => contDiffAt_cexp_const_mul (j : ℂ) (∑ c, m c) 0
  have hG_pert_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) 0 :=
    fun j => (hG_exp_cd j).mul (contDiffAt_const.add (hΦ_cd j))
  let Te := wronskianMat (∑ c, m c) f_exp
  let TG := wronskianMat (∑ c, m c) f_pert
  have hTe_inj : ∀ v : Fin (∑ c, m c) → ℂ, Te *ᵥ v = 0 → v = 0 := by
    intro v hv
    let B := polysOfVec m e v
    have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), (0 : ℂ) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      intro k hk
      have hrw := congrFun hv ⟨k, hk⟩
      rw [Pi.zero_apply, wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd
        hf_exp v ⟨k, hk⟩] at hrw
      simpa using hrw
    have hB0 : ∀ l : Fin (d + 1), B l = 0 := by
      intro l
      have hid := fun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) =>
        master_contour_identity m hm one_pos B (polysOfVec_natDegree_lt m hm e v)
          (fun _ _ => 0) (fun _ => diffContOnCl_const) hcong l hw hw0
      by_contra hl0
      have hsph_none : ∀ w ∈ sphere (0 : ℂ) (1 / 2 : ℝ), (B l).eval w = 0 := by
        intro w hw
        have hw_norm : ‖w‖ = (1 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
        have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
        have heq := hid hw_ball hw0
        have hint0 : (∮ z in C(0, (1 : ℝ)), (0 : ℂ)) = 0 := by
          simpa using circleIntegral.integral_const_mul (0 : ℂ) (fun _ => (1 : ℂ)) 0 1
        simp only [zero_mul, Finset.sum_const_zero, zero_div] at heq
        rw [hint0, mul_zero, sub_self] at heq
        exact heq
      obtain ⟨w, hw, hne⟩ := poly_nonzero_on_sphere_exists hl0 (by norm_num : (0 : ℝ) < 1 / 2)
      exact hne (hsph_none w hw)
    exact (polysOfVec_eq_zero_iff m e v).mp hB0
  have hTe_det : Te.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hTe_inj v hmul)
  refine ⟨hTe_det, ?_⟩
  change ‖TG.det / Te.det - 1‖ ≤ _
  have hTe_unit : IsUnit Te.det := isUnit_iff_ne_zero.mpr hTe_det
  have hdiv_det : TG.det / Te.det = (Te⁻¹ * TG).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp [hTe_det]
  let P : Matrix (Fin (∑ c, m c)) (Fin (∑ c, m c)) ℂ := Te⁻¹ * (TG - Te)
  have h1P : Te⁻¹ * TG = 1 + P := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hTe_unit]
    abel
  rw [hdiv_det, h1P]
  let p : Fin (∑ c, m c) → Prop := fun s => (e.symm s).1 = 0
  have hP_col0 : ∀ r s : Fin (∑ c, m c), p s → P r s = 0 := by
    intro r s hs
    have hTG_col0 : ∀ k : Fin (∑ c, m c), (TG - Te) k s = 0 := by
      intro k
      have h0 : f_pert s = f_exp s := by
        ext w
        rcases hxy : e.symm s with ⟨j0, i0⟩
        have hj0 : j0 = 0 := by simpa [p, hxy] using hs
        subst hj0
        have hs_eq : s = e ⟨0, i0⟩ := by
          rw [← hxy]
          exact (Equiv.apply_symm_apply e s).symm
        rw [hs_eq, hf_pert, hf_exp]
        simp [hΦ0]
      simp [TG, Te, wronskianMat, h0]
    dsimp only [P]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hTG_col0 k, mul_zero]
  have htwo : (1 + P).det =
      (Matrix.toSquareBlockProp (1 + P) p).det *
        (Matrix.toSquareBlockProp (1 + P) fun i => ¬ p i).det := by
    refine Matrix.twoBlockTriangular_det (1 + P) p fun i hi j hj => ?_
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [Matrix.add_apply, Matrix.one_apply_ne hij, hP_col0 i j hj]
  have hblock1 : Matrix.toSquareBlockProp (1 + P) p = 1 := by
    ext i j
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.add_apply,
      hP_col0 i.1 j.1 j.2, add_zero, Matrix.one_apply, Subtype.ext_iff]
  let P_sub : Matrix {s : Fin (∑ c, m c) // ¬ p s} {s : Fin (∑ c, m c) // ¬ p s} ℂ :=
    Matrix.toSquareBlockProp P (fun i => ¬ p i)
  have hblock2 : Matrix.toSquareBlockProp (1 + P) (fun i => ¬ p i) = 1 + P_sub := by
    ext i j
    simp [P_sub, Matrix.toSquareBlockProp_def, Matrix.one_apply, Subtype.coe_inj]
  rw [htwo, hblock1, Matrix.det_one, one_mul, hblock2]
  have hcard_eq : Fintype.card {s : Fin (∑ c, m c) // ¬ p s} = ∑ j ∈ Finset.univ.erase 0, m j := by
    let e_sub : (Σ j : {j : Fin (d + 1) // j ≠ 0}, Fin (m j.1)) ≃
        {s : Fin (∑ c, m c) // ¬ p s} :=
      { toFun := fun ⟨j, i⟩ => ⟨e ⟨j.1, i⟩, by simp [p, j.2]⟩
        invFun := fun s => ⟨⟨(e.symm s.1).1, s.2⟩, (e.symm s.1).2⟩
        left_inv := fun ⟨⟨j, hj⟩, i⟩ => by
          have hmk : ∀ (x : Σ a : Fin (d + 1), Fin (m a)) (hx : x = ⟨j, i⟩) (hx1 : x.1 ≠ 0),
              (⟨⟨x.1, hx1⟩, x.2⟩ : Σ a : {a : Fin (d + 1) // a ≠ 0}, Fin (m a)) =
                ⟨⟨j, hj⟩, i⟩ := fun _ hx _ => by cases hx; rfl
          exact hmk _ (e.symm_apply_apply ⟨j, i⟩) _
        right_inv := fun s => by
          ext
          simp }
    rw [← Fintype.card_congr e_sub, Fintype.card_sigma]
    have hfilt : ∑ j : {j : Fin (d + 1) // j ≠ 0}, Fintype.card (Fin (m j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j ≠ 0), m j := by
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter (fun j : Fin (d + 1) => j ≠ 0))
        (by simp) m).symm
    rw [hfilt]
    congr 1
    ext j
    simp
  rw [← hcard_eq]
  refine norm_det_one_add_sub_one_le P_sub (mul_nonneg hK hδ) fun μ v_sub hv0 hmul => ?_
  let v : Fin (∑ c, m c) → ℂ := fun s => if h : ¬ p s then v_sub ⟨s, h⟩ else 0
  let w : Fin (∑ c, m c) → ℂ := P *ᵥ v
  let A : Fin (d + 1) → Polynomial ℂ := polysOfVec m e v
  let B : Fin (d + 1) → Polynomial ℂ := polysOfVec m e w
  have hA0 : A 0 = 0 := by
    dsimp only [A, polysOfVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp_e : p (e ⟨0, i⟩) := by simp [p]
    have hv_zero : v (e ⟨0, i⟩) = 0 := dif_neg (not_not.mpr hp_e)
    simp [hv_zero]
  have hA_ne : ∃ l, l ≠ 0 ∧ A l ≠ 0 := by
    have hv_ex : ∃ s : {s : Fin (∑ c, m c) // ¬ p s}, v_sub s ≠ 0 :=
      Function.ne_iff.mp hv0
    rcases hv_ex with ⟨⟨s, hs⟩, hsv⟩
    refine ⟨(e.symm s).1, hs, ?_⟩
    intro h0
    have hc := congrArg (fun q => Polynomial.coeff q (e.symm s).2) h0
    rw [Polynomial.coeff_zero, polysOfVec_coeff] at hc
    have hes : e ⟨(e.symm s).1, (e.symm s).2⟩ = s := e.apply_symm_apply s
    have hvs : v s = v_sub ⟨s, hs⟩ := dif_pos hs
    rw [hes, hvs] at hc
    exact hsv hc
  have hBw_eq : ∀ l, l ≠ 0 → B l = μ • A l := by
    intro l hl
    dsimp only [B, A, polysOfVec]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp_e : ¬ p (e ⟨l, i⟩) := by simp [p, hl]
    have hw_sub : w (e ⟨l, i⟩) = (P_sub *ᵥ v_sub) ⟨e ⟨l, i⟩, hp_e⟩ := by
      dsimp only [w, P_sub, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => ¬ p s)]
      have hzero_part : ∑ x ∈ Finset.univ.filter (fun s => ¬ ¬ p s),
          P (e ⟨l, i⟩) x * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hpx : p x := by simpa using (Finset.mem_filter.mp hx).2
        simp [v, hpx]
      rw [hzero_part, add_zero]
      have h_sub_sum : ∑ x : {s : Fin (∑ c, m c) // ¬ p s},
          P.toSquareBlockProp (fun i => ¬ p i) ⟨e ⟨l, i⟩, hp_e⟩ x * v_sub x =
          ∑ x : {s : Fin (∑ c, m c) // ¬ p s}, P (e ⟨l, i⟩) x.1 * v x.1 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Matrix.toSquareBlockProp_def, v, s.2]
      rw [h_sub_sum]
      exact Finset.sum_subtype (p := fun s => ¬ p s)
        (Finset.univ.filter (fun s => ¬ p s)) (by simp) (fun x => P (e ⟨l, i⟩) x * v x)
    have hmu := congrFun hmul ⟨e ⟨l, i⟩, hp_e⟩
    rw [← hw_sub, Pi.smul_apply, smul_eq_mul] at hmu
    have hve : v (e ⟨l, i⟩) = v_sub ⟨e ⟨l, i⟩, hp_e⟩ := dif_pos hp_e
    rw [hmu, ← hve, ← smul_eq_mul μ, ← Polynomial.smul_C, smul_mul_assoc]
  have hTe_w : Te *ᵥ w = (TG - Te) *ᵥ v := by
    dsimp only [w, P]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTe_unit,
      Matrix.one_mul]
  have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
      ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
        ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
    intro k hk
    have hr := congrFun hTe_w ⟨k, hk⟩
    rw [Matrix.sub_mulVec, Pi.sub_apply] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp w ⟨k, hk⟩] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_pert _ hG_pert_cd hf_pert v ⟨k, hk⟩] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp v ⟨k, hk⟩] at hr
    have hs1 : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z)) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_exp_cd j).of_le (by exact_mod_cast hk.le))
    have hs_pert : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
          (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_pert_cd j).of_le (by exact_mod_cast hk.le))
    have hs_exp : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z)) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_exp_cd j).of_le (by exact_mod_cast hk.le))
    have hfun_eq :
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
            (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) -
          (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z)) =
          fun z : ℂ => ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z) := by
      ext z
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs2 : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 := by
      rw [← hfun_eq]
      exact hs_pert.sub hs_exp
    rw [iteratedDeriv_fun_sub hs1 hs2]
    rw [← iteratedDeriv_fun_sub hs_pert hs_exp] at hr
    have hr' : iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z)) 0 =
        iteratedDeriv k ((fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
            (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) -
          (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z))) 0 := hr
    rw [hfun_eq] at hr'
    exact sub_eq_zero.mpr hr'
  exact hKop μ A B (polysOfVec_natDegree_lt m hm e v) (polysOfVec_natDegree_lt m hm e w)
    hA0 hA_ne hBw_eq hcong

private def hpToFun1 (m0 m1 : ℕ) : (Σ j : Fin 2, Fin (![m0, m1] j)) → Fin (m0 + m1)
  | ⟨⟨0, _⟩, i⟩ => Fin.castAdd m1 i
  | ⟨⟨1, _⟩, i⟩ => Fin.natAdd m0 i
  | ⟨⟨_ + 2, hj⟩, _⟩ => absurd hj (by omega)

private lemma hpToFun1_zero {m0 m1 : ℕ} (hj : 0 < 2) (i : Fin (![m0, m1] ⟨0, hj⟩)) :
    hpToFun1 m0 m1 ⟨⟨0, hj⟩, i⟩ = Fin.castAdd m1 i := rfl

private lemma hpToFun1_one {m0 m1 : ℕ} (hj : 1 < 2) (i : Fin (![m0, m1] ⟨1, hj⟩)) :
    hpToFun1 m0 m1 ⟨⟨1, hj⟩, i⟩ = Fin.natAdd m0 i := rfl

private def hpIndexEquiv1 (m0 m1 : ℕ) :
    (Σ j : Fin 2, Fin (![m0, m1] j)) ≃ Fin (m0 + m1) where
  toFun := hpToFun1 m0 m1
  invFun s :=
    if h : (s : ℕ) < m0 then ⟨0, ⟨s.1, h⟩⟩
    else ⟨1, ⟨s.1 - m0, by dsimp; have := s.isLt; omega⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    rcases j with _ | _ | j
    · rw [hpToFun1_zero hj i]
      dsimp only
      split_ifs with h
      · rfl
      · exfalso; rw [Fin.val_castAdd] at h; exact h i.isLt
    · rw [show hpToFun1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd m0 i from rfl]
      dsimp only
      split_ifs with h
      · exfalso; rw [Fin.val_natAdd] at h; omega
      · exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by
          change m0 + (i : ℕ) - m0 = (i : ℕ); omega))
    · omega
  right_inv := by
    intro s
    dsimp only
    split_ifs with h
    · ext; rfl
    · ext; change m0 + ((s : ℕ) - m0) = (s : ℕ); omega

private def hpToFun2 (m0 m1 m2 : ℕ) :
    (Σ j : Fin 3, Fin (![m0, m1, m2] j)) → Fin (m0 + m1 + m2)
  | ⟨⟨0, _⟩, i⟩ => Fin.castAdd m2 (Fin.castAdd m1 i)
  | ⟨⟨1, _⟩, i⟩ => Fin.castAdd m2 (Fin.natAdd m0 i)
  | ⟨⟨2, _⟩, i⟩ => Fin.natAdd (m0 + m1) i
  | ⟨⟨_ + 3, hj⟩, _⟩ => absurd hj (by omega)

private lemma hpToFun2_zero {m0 m1 m2 : ℕ} (hj : 0 < 3)
    (i : Fin (![m0, m1, m2] ⟨0, hj⟩)) :
    hpToFun2 m0 m1 m2 ⟨⟨0, hj⟩, i⟩ = Fin.castAdd m2 (Fin.castAdd m1 i) := rfl

private lemma hpToFun2_one {m0 m1 m2 : ℕ} (hj : 1 < 3)
    (i : Fin (![m0, m1, m2] ⟨1, hj⟩)) :
    hpToFun2 m0 m1 m2 ⟨⟨1, hj⟩, i⟩ = Fin.castAdd m2 (Fin.natAdd m0 i) := rfl

private lemma hpToFun2_two {m0 m1 m2 : ℕ} (hj : 2 < 3)
    (i : Fin (![m0, m1, m2] ⟨2, hj⟩)) :
    hpToFun2 m0 m1 m2 ⟨⟨2, hj⟩, i⟩ = Fin.natAdd (m0 + m1) i := rfl

private def hpIndexEquiv2 (m0 m1 m2 : ℕ) :
    (Σ j : Fin 3, Fin (![m0, m1, m2] j)) ≃ Fin (m0 + m1 + m2) where
  toFun := hpToFun2 m0 m1 m2
  invFun s :=
    if h0 : (s : ℕ) < m0 then ⟨0, ⟨s.1, h0⟩⟩
    else if h1 : (s : ℕ) < m0 + m1 then ⟨1, ⟨s.1 - m0, by dsimp; omega⟩⟩
    else ⟨2, ⟨s.1 - (m0 + m1), by dsimp; have := s.isLt; omega⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    rcases j with _ | _ | _ | j
    · rw [hpToFun2_zero hj i]
      dsimp only
      split_ifs with h0
      · rfl
      all_goals (exfalso; rw [Fin.val_castAdd, Fin.val_castAdd] at h0; exact h0 i.isLt)
    · rw [show hpToFun2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ = Fin.castAdd m2 (Fin.natAdd m0 i) from rfl]
      dsimp only
      split_ifs with h0 h1
      · exfalso; rw [Fin.val_castAdd, Fin.val_natAdd] at h0; omega
      · exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by
          change m0 + (i : ℕ) - m0 = (i : ℕ); omega))
      · exfalso
        rw [Fin.val_castAdd, Fin.val_natAdd] at h1
        have hi : (i : ℕ) < m1 := i.isLt
        omega
    · rw [show hpToFun2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd (m0 + m1) i from rfl]
      dsimp only
      split_ifs with h0 h1
      · exfalso; rw [Fin.val_natAdd] at h0; omega
      · exfalso; rw [Fin.val_natAdd] at h1; omega
      · exact Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by
          change m0 + m1 + (i : ℕ) - (m0 + m1) = (i : ℕ); omega))
    · omega
  right_inv := by
    intro s
    dsimp only
    split_ifs with h0 h1
    · ext; rfl
    · ext; change m0 + ((s : ℕ) - m0) = (s : ℕ); omega
    · ext; change m0 + m1 + ((s : ℕ) - (m0 + m1)) = (s : ℕ); omega

private lemma hp_stability_core_dn1 {m0 m1 : ℕ} (hm0 : 1 ≤ m0) (hm1 : 1 ≤ m1)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 ≠ 0 ∧
      ‖complexWronskian (m0 + m1)
          (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
        complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
        (1 + (7 / 2 : ℝ) * δ) ^ m1 - 1 := by
  let m : Fin 2 → ℕ := ![m0, m1]
  have hm : ∀ c : Fin 2, 1 ≤ m c := fun c => by fin_cases c <;> simp [m, hm0, hm1]
  have hM : m0 + m1 = ∑ c : Fin 2, m c := by simp [m, Fin.sum_univ_two]
  have herase : ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, m j = m1 := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 2)) m (Finset.mem_univ 0)
    rw [Fin.sum_univ_two] at hs
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs ⊢
    omega
  let Φ : Fin 2 → ℂ → ℂ := fun j => if j = 0 then 0 else Φ1
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hf_exp : ∀ (j : Fin 2) (i : Fin (m j)) (w : ℂ),
      hpSystem1 m0 m1 Complex.exp (hpIndexEquiv1 m0 m1 ⟨j, i⟩) w =
        w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w) := by
    intro j i w
    rcases j with ⟨_ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.castAdd m1 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_left]
      simp
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd m0 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_right]
      simp
    · omega
  have hf_pert : ∀ (j : Fin 2) (i : Fin (m j)) (w : ℂ),
      hpSystem1 m0 m1 (fun z => Complex.exp z * (1 + Φ1 z)) (hpIndexEquiv1 m0 m1 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) := by
    intro j i w
    rcases j with ⟨_ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.castAdd m1 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_left]
      conv_lhs => change w ^ (i : ℕ); rw [← mul_one (w ^ (i : ℕ))]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 2) = 0 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd m0 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_right]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 2) = 1 from Fin.ext rfl]
      simp [Φ]
    · omega
  have hΦ_dc' : ∀ j : Fin 2, j ≠ 0 →
      DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ))) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simpa [Φ] using hΦ1_dc
  have hΦ_bd' : ∀ j : Fin 2, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ := by
    intro j hj z hz
    fin_cases j
    · exact absurd rfl hj
    · rw [← hM] at hz
      simpa [Φ] using hΦ1_bd z hz
  have hKop : ∀ (μ : ℂ) (A B : Fin 2 → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < m0 + m1, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 2, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 2, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ (7 / 2 : ℝ) * δ := by
    intro μ A B hA hB hA0 ⟨l, hl0, hAl⟩ hBw hcong
    have hl1 : l = 1 := by fin_cases l <;> simp_all
    subst hl1
    obtain ⟨w1, hw1_sph, hM1_bd, hM1_pos⟩ := poly_exists_isMaxOn_sphere_ratio m hm 1 (A 1)
    set M1 : ℝ := ‖(A 1).eval w1 / (hermiteM m 1 1).eval w1‖
    have hM1p : 0 < M1 := hM1_pos hAl
    let M : Fin 2 → ℝ := fun j => if j = 1 then M1 else 0
    have hM0 : ∀ j : Fin 2, j ≠ 0 → 0 ≤ M j := by
      intro j _
      dsimp only [M]
      split_ifs <;> linarith
    have hM_bd : ∀ j : Fin 2, j ≠ 0 →
        ∀ w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
          ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j := by
      intro j hj w hw
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simpa [M] using hM1_bd w hw
    have hΦ_dc_sum : ∀ j : Fin 2, j ≠ 0 →
        DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ))) := by
      simpa only [← hM] using hΦ_dc'
    have hcong_sum : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 2, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 2, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      simpa only [← hM] using hcong
    have hmcb := master_contour_weighted_bound m hm A B hA hB hA0 Φ hΦ0 hδ hΦ_dc_sum hΦ_bd'
      hcong_sum M hM0 hM_bd (by decide : (1 : Fin 2) ≠ 0) hw1_sph
    have hLHS : ‖(B 1).eval w1 / (hermiteM m 1 1).eval w1‖ = ‖μ‖ * M1 := by
      rw [hBw 1 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    set Mtot : ℕ := ∑ c, m c
    have hMpos : (0 : ℝ) < (Mtot : ℝ) := by
      have : 1 ≤ Mtot := by rw [← hM]; omega
      positivity
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ)
    set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    have hx_sum : x0 + x1 = 1 := by
      dsimp only [x0, x1]
      rw [← add_div, ← Nat.cast_add, show m 0 + m 1 = Mtot by simp [Mtot, Fin.sum_univ_two]]
      exact div_self hMpos.ne'
    have hx01 : x0 * x1 ≤ 1 / 4 := by nlinarith [sq_nonneg (x0 - x1)]
    have hFsum : ∑ a : Fin 2, hpF1Bound m 1 a * hpF2Bound m 1 a =
        (224 / 373 : ℝ) * (x0 * x1) + 31 / 30 := by
      rw [Fin.sum_univ_two]
      simp only [hpF1Bound, hpF2Bound, ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0),
        if_neg (by decide : (0 : Fin 2) ≠ 1)]
      have h01 : |((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ)| = 1 := by norm_num
      rw [h01, one_mul]
      dsimp only [x0, x1]
      ring
    rw [herase1, Finset.sum_singleton, hFsum] at hmcb
    have hM_val : M 1 = M1 := by simp [M]
    rw [hLHS, hM_val] at hmcb
    have hrow : 1 + (28 / 17 : ℝ) * ((224 / 373 : ℝ) * (x0 * x1) + 31 / 30) ≤ 7 / 2 := by
      linarith only [hx01]
    have hle_mul : ‖μ‖ * M1 ≤ ((7 / 2 : ℝ) * δ) * M1 := by
      calc
        ‖μ‖ * M1 ≤ δ * (M1 + (28 / 17 : ℝ) * (M1 * ((224 / 373 : ℝ) * (x0 * x1) + 31 / 30))) :=
            hmcb
        _ = (δ * (1 + (28 / 17 : ℝ) * ((224 / 373 : ℝ) * (x0 * x1) + 31 / 30))) * M1 := by ring
        _ ≤ ((7 / 2 : ℝ) * δ) * M1 := by
            refine mul_le_mul_of_nonneg_right ?_ hM1p.le
            rw [mul_comm (7 / 2 : ℝ) δ]
            exact mul_le_mul_of_nonneg_left hrow hδ
    exact le_of_mul_le_mul_right hle_mul hM1p
  have hgen := general_wronskian_stability m hm hM (hpIndexEquiv1 m0 m1)
    (hpSystem1 m0 m1 (fun z => Complex.exp z * (1 + Φ1 z)))
    (hpSystem1 m0 m1 Complex.exp) Φ hΦ0 δ hδ (7 / 2 : ℝ) (by norm_num)
    hf_exp hf_pert hΦ_dc' hKop
  simpa only [herase] using hgen

private lemma hp_stability_core_dn2 {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0) (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2_dc : DiffContOnCl ℂ Φ2 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 ≠ 0 ∧
      ‖complexWronskian (m0 + m1 + m2)
          (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
            (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
        complexWronskian (m0 + m1 + m2)
          (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
        (1 + (9 / 2 : ℝ) * δ) ^ (m1 + m2) - 1 := by
  have hm1 : 1 ≤ m1 := hm2.trans hm21
  have hm0 : 1 ≤ m0 := hm1.trans hm10
  let m : Fin 3 → ℕ := ![m0, m1, m2]
  have hm : ∀ c : Fin 3, 1 ≤ m c := fun c => by fin_cases c <;> simp [m, hm0, hm1, hm2]
  have hM : m0 + m1 + m2 = ∑ c : Fin 3, m c := by simp [m, Fin.sum_univ_three, add_assoc]
  have herase : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, m j = m1 + m2 := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) m (Finset.mem_univ 0)
    rw [Fin.sum_univ_three] at hs
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs ⊢
    omega
  let Φ : Fin 3 → ℂ → ℂ := ![0, Φ1, Φ2]
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hf_exp : ∀ (j : Fin 3) (i : Fin (m j)) (w : ℂ),
      hpSystem2 m0 m1 m2 Complex.exp (fun z => Complex.exp (2 * z))
          (hpIndexEquiv2 m0 m1 m2 ⟨j, i⟩) w =
        w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w) := by
    intro j i w
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.castAdd m1 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_left]
      simp
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.natAdd m0 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_right]
      simp
    · have hi : (i : ℕ) < m2 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.natAdd (m0 + m1) ⟨i.1, hi⟩ from rfl]
      rw [hpSystem2, Fin.addCases_right]
      simp
    · omega
  have hf_pert : ∀ (j : Fin 3) (i : Fin (m j)) (w : ℂ),
      hpSystem2 m0 m1 m2 (fun z => Complex.exp z * (1 + Φ1 z))
          (fun z => Complex.exp (2 * z) * (1 + Φ2 z))
          (hpIndexEquiv2 m0 m1 m2 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) := by
    intro j i w
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.castAdd m1 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_left]
      conv_lhs => change w ^ (i : ℕ); rw [← mul_one (w ^ (i : ℕ))]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 3) = 0 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.natAdd m0 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_right]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 3) = 1 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m2 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.natAdd (m0 + m1) ⟨i.1, hi⟩ from rfl]
      rw [hpSystem2, Fin.addCases_right]
      congr 1
    · omega
  have hΦ_dc' : ∀ j : Fin 3, j ≠ 0 →
      DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simpa [Φ] using hΦ1_dc
    · simpa [Φ] using hΦ2_dc
  have hΦ_bd' : ∀ j : Fin 3, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ := by
    intro j hj z hz
    fin_cases j
    · exact absurd rfl hj
    · rw [← hM] at hz; simpa [Φ] using hΦ1_bd z hz
    · rw [← hM] at hz; simpa [Φ] using hΦ2_bd z hz
  have hKop : ∀ (μ : ℂ) (A B : Fin 3 → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < m0 + m1 + m2, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 3, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 3, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ (9 / 2 : ℝ) * δ := by
    intro μ A B hA hB hA0 ⟨l, hl0, hAl⟩ hBw hcong
    obtain ⟨w1, hw1_sph, hM1_bd, hM1_pos⟩ := poly_exists_isMaxOn_sphere_ratio m hm 1 (A 1)
    obtain ⟨w2, hw2_sph, hM2_bd, hM2_pos⟩ := poly_exists_isMaxOn_sphere_ratio m hm 2 (A 2)
    set M1 : ℝ := ‖(A 1).eval w1 / (hermiteM m 1 1).eval w1‖
    set M2 : ℝ := ‖(A 2).eval w2 / (hermiteM m 2 2).eval w2‖
    set S : ℝ := max M1 ((5 / 4 : ℝ) * M2)
    have hM1_le_S : M1 ≤ S := le_max_left _ _
    have hM2_le_S : M2 ≤ (4 / 5 : ℝ) * S := by linarith [le_max_right M1 ((5 / 4 : ℝ) * M2)]
    have hSp : 0 < S := by
      fin_cases l
      · exact absurd rfl hl0
      · exact lt_of_lt_of_le (hM1_pos hAl) hM1_le_S
      · have h2 : 0 < (5 / 4 : ℝ) * M2 := mul_pos (by norm_num) (hM2_pos hAl)
        exact lt_of_lt_of_le h2 (le_max_right _ _)
    let M : Fin 3 → ℝ := ![0, M1, M2]
    have hM0 : ∀ j : Fin 3, j ≠ 0 → 0 ≤ M j := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact norm_nonneg _
      · exact norm_nonneg _
    have hM_bd : ∀ j : Fin 3, j ≠ 0 →
        ∀ w ∈ sphere (0 : ℂ) ((14 / 5 : ℝ) * ((∑ c, m c : ℕ) : ℝ)),
          ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j := by
      intro j hj w hw
      fin_cases j
      · exact absurd rfl hj
      · simpa [M] using hM1_bd w hw
      · simpa [M] using hM2_bd w hw
    have hΦ_dc_sum : ∀ j : Fin 3, j ≠ 0 →
        DiffContOnCl ℂ (Φ j) (ball 0 ((9 / 2 : ℝ) * ((∑ c, m c : ℕ) : ℝ))) := by
      simpa only [← hM] using hΦ_dc'
    have hcong_sum : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 3, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 3, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      simpa only [← hM] using hcong
    have herase2 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    set Mtot : ℕ := ∑ c, m c
    have hMpos : (0 : ℝ) < (Mtot : ℝ) := by
      have : 1 ≤ Mtot := by rw [← hM]; omega
      positivity
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ)
    set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    set x2 : ℝ := (m 2 : ℝ) / (Mtot : ℝ)
    have hx0 : 0 ≤ x0 := by positivity
    have hx1 : 0 ≤ x1 := by positivity
    have hx2 : 0 ≤ x2 := by positivity
    have hx21 : x2 ≤ x1 := div_le_div_of_nonneg_right (by exact_mod_cast hm21) hMpos.le
    have hx10 : x1 ≤ x0 := div_le_div_of_nonneg_right (by exact_mod_cast hm10) hMpos.le
    have hx_sum : x0 + x1 + x2 = 1 := by
      dsimp only [x0, x1, x2]
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
        show m 0 + m 1 + m 2 = Mtot by simp [Mtot, Fin.sum_univ_three, add_assoc]]
      exact div_self hMpos.ne'
    have hx1_le : x1 ≤ 1 / 2 := by linarith
    have hx2_le : x2 ≤ 1 / 3 := by linarith
    have hx1_02 : x1 * (x0 + x2) ≤ 1 / 4 := by nlinarith [sq_nonneg (x1 - (x0 + x2))]
    have hx10_prod : x1 * x0 ≤ 1 / 4 := by nlinarith [sq_nonneg (x1 - x0)]
    have hx20_prod : x2 * x0 ≤ 1 / 4 := by nlinarith [sq_nonneg (x2 - x0)]
    have hx2_01 : x2 * (x0 / 4 + x1) ≤ 1 / 4 := by
      have h1 : x2 * (x0 + x1) ≤ 1 / 4 := by nlinarith [sq_nonneg (x2 - (x0 + x1))]
      nlinarith
    have h10 : |((1 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 1 := by norm_num
    have h12 : |((1 : Fin 3) : ℝ) - ((2 : Fin 3) : ℝ)| = 1 := by norm_num
    have h20 : |((2 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 2 := by norm_num
    have h21 : |((2 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ)| = 1 := by norm_num
    rcases le_total ((5 / 4 : ℝ) * M2) M1 with hS1 | hS2
    · have hSM1 : S = M1 := max_eq_left hS1
      have hmcb := master_contour_weighted_bound m hm A B hA hB hA0 Φ hΦ0 hδ hΦ_dc_sum
        hΦ_bd' hcong_sum M hM0 hM_bd (by decide : (1 : Fin 3) ≠ 0) hw1_sph
      have hLHS : ‖(B 1).eval w1 / (hermiteM m 1 1).eval w1‖ = ‖μ‖ * S := by
        rw [hSM1, hBw 1 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
      rw [herase2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hmcb
      have hF11 : ∑ a : Fin 3, hpF1Bound m 1 a * hpF2Bound m 1 a =
          (31 / 30 : ℝ) + (224 / 373 : ℝ) * (x1 * (x0 + x2)) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1Bound, hpF2Bound, ↓reduceIte, if_neg (by decide : (1 : Fin 3) ≠ 0),
          if_neg (by decide : (1 : Fin 3) ≠ 2), if_neg (by decide : (0 : Fin 3) ≠ 1),
          if_neg (by decide : (2 : Fin 3) ≠ 1)]
        rw [h10, h12]
        dsimp only [x0, x1, x2]
        ring
      have hF21 : ∑ a : Fin 3, hpF1Bound m 2 a * hpF2Bound m 1 a =
          ((2 / 5 : ℝ) + (31 / 30 : ℝ) * (560 / 373 : ℝ)) * x1 +
            (112 / 373 : ℝ) * (x1 * x0) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1Bound, hpF2Bound, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 1)]
        rw [h20, h21, h10, h12]
        dsimp only [x0, x1]
        ring
      have hF11_le : ∑ a : Fin 3, hpF1Bound m 1 a * hpF2Bound m 1 a ≤
          (31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ) := by
        rw [hF11]; linarith only [hx1_02]
      have hF21_le : ∑ a : Fin 3, hpF1Bound m 2 a * hpF2Bound m 1 a ≤
          ((2 / 5 : ℝ) + (31 / 30 : ℝ) * (560 / 373 : ℝ)) * (1 / 2 : ℝ) +
            (112 / 373 : ℝ) * (1 / 4 : ℝ) := by
        rw [hF21]; linarith only [hx1_le, hx10_prod]
      have hF21_0 : 0 ≤ ∑ a : Fin 3, hpF1Bound m 2 a * hpF2Bound m 1 a :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hpF1Bound_nonneg _ _ _) (hpF2Bound_nonneg _ _ _)
      have hM_val1 : M 1 = S := by simp [M, hSM1]
      have hM_val2 : M 2 = M2 := by simp [M]
      rw [hLHS, hM_val1, hM_val2] at hmcb
      have hnum1 : (1 : ℝ) + (28 / 17 : ℝ) *
          (((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ)) +
            (4 / 5 : ℝ) * (((2 / 5 : ℝ) + (31 / 30 : ℝ) * (560 / 373 : ℝ)) * (1 / 2 : ℝ) +
              (112 / 373 : ℝ) * (1 / 4 : ℝ))) ≤ 9 / 2 := by norm_num
      have hbr : S + (28 / 17 : ℝ) *
          (S * ∑ a, hpF1Bound m 1 a * hpF2Bound m 1 a +
            M2 * ∑ a, hpF1Bound m 2 a * hpF2Bound m 1 a) ≤ (9 / 2 : ℝ) * S := by
        calc
          S + (28 / 17 : ℝ) *
              (S * ∑ a, hpF1Bound m 1 a * hpF2Bound m 1 a +
                M2 * ∑ a, hpF1Bound m 2 a * hpF2Bound m 1 a)
            ≤ S + (28 / 17 : ℝ) *
                (S * ((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ)) +
                  ((4 / 5 : ℝ) * S) *
                    (((2 / 5 : ℝ) + (31 / 30 : ℝ) * (560 / 373 : ℝ)) * (1 / 2 : ℝ) +
                      (112 / 373 : ℝ) * (1 / 4 : ℝ))) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hF11_le hSp.le)
                (mul_le_mul hM2_le_S hF21_le hF21_0 (by positivity))) (by norm_num))
          _ = ((1 : ℝ) + (28 / 17 : ℝ) *
              (((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ)) +
                (4 / 5 : ℝ) * (((2 / 5 : ℝ) + (31 / 30 : ℝ) * (560 / 373 : ℝ)) * (1 / 2 : ℝ) +
                  (112 / 373 : ℝ) * (1 / 4 : ℝ)))) * S := by ring
          _ ≤ (9 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right hnum1 hSp.le
      have hle_mul : ‖μ‖ * S ≤ ((9 / 2 : ℝ) * δ) * S := by
        calc
          ‖μ‖ * S ≤ δ * (S + (28 / 17 : ℝ) * _) := hmcb
          _ ≤ δ * ((9 / 2 : ℝ) * S) := mul_le_mul_of_nonneg_left hbr hδ
          _ = ((9 / 2 : ℝ) * δ) * S := by ring
      exact le_of_mul_le_mul_right hle_mul hSp
    · have hSM2 : S = (5 / 4 : ℝ) * M2 := max_eq_right hS2
      have hM2_eq : M2 = (4 / 5 : ℝ) * S := by linarith only [hSM2]
      have hmcb := master_contour_weighted_bound m hm A B hA hB hA0 Φ hΦ0 hδ hΦ_dc_sum
        hΦ_bd' hcong_sum M hM0 hM_bd (by decide : (2 : Fin 3) ≠ 0) hw2_sph
      have hLHS : ‖(B 2).eval w2 / (hermiteM m 2 2).eval w2‖ = (4 / 5 : ℝ) * (‖μ‖ * S) := by
        rw [hBw 2 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
        change ‖μ‖ * M2 = (4 / 5 : ℝ) * (‖μ‖ * S)
        rw [hM2_eq]; ring
      rw [herase2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hmcb
      have hF12 : ∑ a : Fin 3, hpF1Bound m 1 a * hpF2Bound m 2 a =
          ((31 / 30 : ℝ) * (560 / 373 : ℝ) + (2 / 5 : ℝ)) * x2 +
            (112 / 373 : ℝ) * (x2 * x0) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1Bound, hpF2Bound, ↓reduceIte,
          if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_neg (by decide : (0 : Fin 3) ≠ 2)]
        rw [h10, h12, h20, h21]
        dsimp only [x0, x2]
        ring
      have hF22 : ∑ a : Fin 3, hpF1Bound m 2 a * hpF2Bound m 2 a =
          (31 / 30 : ℝ) + (224 / 373 : ℝ) * (x2 * (x0 / 4 + x1)) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1Bound, hpF2Bound, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 2)]
        rw [h20, h21]
        dsimp only [x0, x1, x2]
        ring
      have hF12_le : ∑ a : Fin 3, hpF1Bound m 1 a * hpF2Bound m 2 a ≤
          ((31 / 30 : ℝ) * (560 / 373 : ℝ) + (2 / 5 : ℝ)) * (1 / 3 : ℝ) +
            (112 / 373 : ℝ) * (1 / 4 : ℝ) := by
        rw [hF12]; linarith only [hx2_le, hx20_prod]
      have hF22_le : ∑ a : Fin 3, hpF1Bound m 2 a * hpF2Bound m 2 a ≤
          (31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ) := by
        rw [hF22]; linarith only [hx2_01]
      have hF12_0 : 0 ≤ ∑ a : Fin 3, hpF1Bound m 1 a * hpF2Bound m 2 a :=
        Finset.sum_nonneg fun a _ => mul_nonneg (hpF1Bound_nonneg _ _ _) (hpF2Bound_nonneg _ _ _)
      have hM_val1 : M 1 = M1 := by simp [M]
      have hM_val2 : M 2 = (4 / 5 : ℝ) * S := by simp [M, hM2_eq]
      rw [hLHS, hM_val1, hM_val2] at hmcb
      have hnum2 : (4 / 5 : ℝ) + (28 / 17 : ℝ) *
          ((((31 / 30 : ℝ) * (560 / 373 : ℝ) + (2 / 5 : ℝ)) * (1 / 3 : ℝ) +
              (112 / 373 : ℝ) * (1 / 4 : ℝ)) +
            (4 / 5 : ℝ) * ((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ))) ≤
          (4 / 5 : ℝ) * (9 / 2 : ℝ) := by norm_num
      have hbr : (4 / 5 : ℝ) * S + (28 / 17 : ℝ) *
          (M1 * ∑ a, hpF1Bound m 1 a * hpF2Bound m 2 a +
            ((4 / 5 : ℝ) * S) * ∑ a, hpF1Bound m 2 a * hpF2Bound m 2 a) ≤
          (4 / 5 : ℝ) * ((9 / 2 : ℝ) * S) := by
        calc
          (4 / 5 : ℝ) * S + (28 / 17 : ℝ) *
              (M1 * ∑ a, hpF1Bound m 1 a * hpF2Bound m 2 a +
                ((4 / 5 : ℝ) * S) * ∑ a, hpF1Bound m 2 a * hpF2Bound m 2 a)
            ≤ (4 / 5 : ℝ) * S + (28 / 17 : ℝ) *
                (S * (((31 / 30 : ℝ) * (560 / 373 : ℝ) + (2 / 5 : ℝ)) * (1 / 3 : ℝ) +
                    (112 / 373 : ℝ) * (1 / 4 : ℝ)) +
                  ((4 / 5 : ℝ) * S) * ((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ))) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul hM1_le_S hF12_le hF12_0 hSp.le)
                (mul_le_mul_of_nonneg_left hF22_le (by positivity))) (by norm_num))
          _ = ((4 / 5 : ℝ) + (28 / 17 : ℝ) *
              ((((31 / 30 : ℝ) * (560 / 373 : ℝ) + (2 / 5 : ℝ)) * (1 / 3 : ℝ) +
                  (112 / 373 : ℝ) * (1 / 4 : ℝ)) +
                (4 / 5 : ℝ) * ((31 / 30 : ℝ) + (224 / 373 : ℝ) * (1 / 4 : ℝ)))) * S := by ring
          _ ≤ (4 / 5 : ℝ) * ((9 / 2 : ℝ) * S) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hnum2 hSp.le
      have hle_mul : (4 / 5 : ℝ) * (‖μ‖ * S) ≤ (4 / 5 : ℝ) * (((9 / 2 : ℝ) * δ) * S) := by
        calc
          (4 / 5 : ℝ) * (‖μ‖ * S) ≤ δ * ((4 / 5 : ℝ) * S + (28 / 17 : ℝ) * _) := hmcb
          _ ≤ δ * ((4 / 5 : ℝ) * ((9 / 2 : ℝ) * S)) := mul_le_mul_of_nonneg_left hbr hδ
          _ = (4 / 5 : ℝ) * (((9 / 2 : ℝ) * δ) * S) := by ring
      have hle_S : ‖μ‖ * S ≤ ((9 / 2 : ℝ) * δ) * S := by linarith only [hle_mul]
      exact le_of_mul_le_mul_right hle_S hSp
  have hgen := general_wronskian_stability m hm hM (hpIndexEquiv2 m0 m1 m2)
    (hpSystem2 m0 m1 m2 (fun z => Complex.exp z * (1 + Φ1 z))
      (fun z => Complex.exp (2 * z) * (1 + Φ2 z)))
    (hpSystem2 m0 m1 m2 Complex.exp (fun z => Complex.exp (2 * z)))
    Φ hΦ0 δ hδ (9 / 2 : ℝ) (by norm_num) hf_exp hf_pert hΦ_dc' hKop
  simpa only [herase] using hgen

/-- Nonvanishing of the unperturbed `d_n = 1` confluent Hermite–Padé exponential Wronskian
at `0`. -/
theorem complexWronskian_hpSystem1_exp_ne_zero {m0 m1 : ℕ} (hm0 : 1 ≤ m0) (hm1 : 1 ≤ m1) :
    complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 ≠ 0 := by
  have h := hp_stability_core_dn1 hm0 hm1 (0 : ℂ → ℂ) (le_refl 0) diffContOnCl_const
    (fun z _ => by simp)
  exact h.1

/-- Nonvanishing of the unperturbed `d_n = 2` confluent Hermite–Padé exponential Wronskian
at `0`. -/
theorem complexWronskian_hpSystem2_exp_ne_zero {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0) :
    complexWronskian (m0 + m1 + m2)
      (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 ≠ 0 := by
  have h := hp_stability_core_dn2 hm2 hm21 hm10 (0 : ℂ → ℂ) (0 : ℂ → ℂ) (le_refl 0)
    diffContOnCl_const diffContOnCl_const (fun _ _ => by simp) (fun _ _ => by simp)
  exact h.1

/-- All-order Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 1` (`DiffContOnCl`
version on the disk `ball 0 ((9 / 2) * (m0 + m1))`). -/
theorem wronskian_stability_dn1_diffContOnCl {m0 m1 : ℕ} (hm1 : 1 ≤ m1) (hm10 : m1 ≤ m0)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1)
        (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
      complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
      (1 + (7 / 2 : ℝ) * δ) ^ m1 - 1 :=
  (hp_stability_core_dn1 (hm1.trans hm10) hm1 Φ1 hδ hΦ1_dc hΦ1_bd).2

/-- All-order Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 1` (`DifferentiableOn`
version on `closedBall 0 ((9 / 2) * (m0 + m1))`). -/
theorem wronskian_stability_dn1 {m0 m1 : ℕ} (hm1 : 1 ≤ m1) (hm10 : m1 ≤ m0)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1 : DifferentiableOn ℂ Φ1 (closedBall 0 ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ closedBall (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1)
        (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
      complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
      (1 + (7 / 2 : ℝ) * δ) ^ m1 - 1 := by
  have hρ0 : (9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine wronskian_stability_dn1_diffContOnCl hm1 hm10 Φ1 hδ
    ⟨hΦ1.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ1.continuousOn⟩ ?_
  exact fun z hz => hΦ1_bd z (sphere_subset_closedBall hz)

/-- All-order Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 2` (`DiffContOnCl`
version on the disk `ball 0 ((9 / 2) * (m0 + m1 + m2))`). -/
theorem wronskian_stability_dn2_diffContOnCl {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0) (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2_dc : DiffContOnCl ℂ Φ2 (ball 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ sphere (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
          (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
      complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
      (1 + (9 / 2 : ℝ) * δ) ^ (m1 + m2) - 1 :=
  (hp_stability_core_dn2 hm2 hm21 hm10 Φ1 Φ2 hδ hΦ1_dc hΦ2_dc hΦ1_bd hΦ2_bd).2

/-- All-order Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 2` (`DifferentiableOn`
version on `closedBall 0 ((9 / 2) * (m0 + m1 + m2))`). -/
theorem wronskian_stability_dn2 {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0) (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1 : DifferentiableOn ℂ Φ1 (closedBall 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2 : DifferentiableOn ℂ Φ2 (closedBall 0 ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ closedBall (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ closedBall (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
          (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
      complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
      (1 + (9 / 2 : ℝ) * δ) ^ (m1 + m2) - 1 := by
  have hρ0 : (9 / 2 : ℝ) * ((m0 + m1 + m2 : ℕ) : ℝ) ≠ 0 := by positivity
  refine wronskian_stability_dn2_diffContOnCl hm2 hm21 hm10 Φ1 Φ2 hδ
    ⟨hΦ1.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ1.continuousOn⟩
    ⟨hΦ2.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ2.continuousOn⟩
    (fun z hz => hΦ1_bd z (sphere_subset_closedBall hz))
    (fun z hz => hΦ2_bd z (sphere_subset_closedBall hz))

/-! ## Section 7: Parameterized General-Radius Wronskian Stability -/

private lemma hermiteM_diag_mul_mahlerN_exterior_lower_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r1 : ℝ} (hr1 : 2 < r1) {w : ℂ}
    (hw : r1 * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2))) * ‖w‖ ^ (∑ c, m c) ≤
      ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j hr1 hw
  have h1 : 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) ≤
      ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c)‖ := by
    have htri : (1 : ℝ) ≤ ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c)‖ +
        ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c) - 1‖ := by
      have hsub := norm_sub_le
        ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c))
        ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c) - 1)
      simpa using hsub
    linarith
  rw [norm_div, norm_pow] at h1
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hr1p : 0 < r1 := by linarith
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < r1 * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hpow_pos : 0 < ‖w‖ ^ (∑ c, m c) := pow_pos hw_pos _
  exact (le_div_iff₀ hpow_pos).mp h1

private lemma hermiteM_diag_ne_zero_exterior_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r1 : ℝ} (hr1 : 2 < r1)
    (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) {w : ℂ}
    (hw : r1 * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (hermiteM m j j).eval w ≠ 0 := by
  have hlow := hermiteM_diag_mul_mahlerN_exterior_lower_gen m hm j hr1 hw
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hr1p : 0 < r1 := by linarith
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < r1 * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hnum_pos : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    have hprod_pos : 0 < r1 * (r1 - 2) := by nlinarith
    rw [sub_pos, div_lt_one hprod_pos]
    exact hr1_lb
  have hpos : (0 : ℝ) < ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ :=
    lt_of_lt_of_le (by positivity) hlow
  exact (mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).1

private lemma mahlerN_diag_ne_zero_exterior_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r1 : ℝ} (hr1 : 2 < r1)
    (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) {w : ℂ}
    (hw : r1 * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (mahlerN m j j).eval w ≠ 0 := by
  have hlow := hermiteM_diag_mul_mahlerN_exterior_lower_gen m hm j hr1 hw
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hr1p : 0 < r1 := by linarith
  have hw_pos : 0 < ‖w‖ := by
    have : (0 : ℝ) < r1 * ((∑ c, m c : ℕ) : ℝ) := by positivity
    exact this.trans_le hw
  have hnum_pos : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    have hprod_pos : 0 < r1 * (r1 - 2) := by nlinarith
    rw [sub_pos, div_lt_one hprod_pos]
    exact hr1_lb
  have hpos : (0 : ℝ) < ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ :=
    lt_of_lt_of_le (by positivity) hlow
  exact (mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).2

private lemma hermiteM_diag_mul_mahlerN_circle_upper_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r0 : ℝ} (hr0 : 2 < r0) {z : ℂ}
    (hz : ‖z‖ = r0 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)‖ ≤
      1 + (3 / 8 : ℝ) / (r0 * (r0 - 2)) := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j hr0 hz.ge
  have htri : ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)‖ ≤
      ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c) - 1‖ +
        ‖(1 : ℂ)‖ :=
    norm_le_norm_sub_add _ _
  rw [norm_one] at htri
  linarith

private lemma hermiteM_offdiag_mul_mahlerN_circle_upper_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {j a : Fin (d + 1)} (hja : j ≠ a) {r0 : ℝ} (hr0 : 2 < r0) {z : ℂ}
    (hz : ‖z‖ = r0 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ (∑ c, m c)‖ ≤
      (1 / (r0 - 2)) * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm j).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hdeg : (hermiteM m j j * mahlerN m j a).natDegree ≤ Mtot - 1 := by
    have hd := natDegree_hermiteM_mul_mahlerN_le m hm j j a
    simpa [Mtot, if_neg hja] using hd
  have hC : 0 ≤ (m a : ℝ) / |(j : ℝ) - (a : ℝ)| := by positivity
  have hb := poly_div_pow_norm_le_of_coeff_bound hMtot hdeg hC hr0
    (fun k hk1 hkM => hermiteM_offdiag_mul_mahlerN_coeff_norm_le m hm hja hk1 hkM) hz.ge
  rw [Polynomial.eval_mul] at hb
  refine hb.trans_eq ?_
  rw [div_div]

private lemma hermiteM_ratio_circle_upper_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {a l : Fin (d + 1)} (hal : a ≠ l)
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) {w : ℂ}
    (hw : ‖w‖ = r1 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m a l).eval w / (hermiteM m l l).eval w‖ ≤
      ((1 / (r1 - 2)) / (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)))) *
        ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hdeg : (hermiteM m a l * mahlerN m l l).natDegree ≤ Mtot - 1 := by
    have hd := natDegree_hermiteM_mul_mahlerN_le m hm a l l
    simpa [Mtot, if_neg hal.symm] using hd
  have hC : 0 ≤ (m l : ℝ) / |(l : ℝ) - (a : ℝ)| := by positivity
  have hnum := poly_div_pow_norm_le_of_coeff_bound hMtot hdeg hC hr1
    (fun k hk1 hkM => hermiteM_ratio_mul_mahlerN_coeff_norm_le m hm hal hk1 hkM) hw.ge
  rw [Polynomial.eval_mul] at hnum
  have hN0 : (mahlerN m l l).eval w ≠ 0 :=
    mahlerN_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw.ge
  have hQ0 : (hermiteM m l l).eval w ≠ 0 :=
    hermiteM_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw.ge
  have hr1p : 0 < r1 := by linarith
  have hw0 : w ≠ 0 := by
    have hpos : (0 : ℝ) < r1 * (Mtot : ℝ) := by positivity
    exact norm_pos_iff.mp (hw ▸ hpos)
  have heq : (hermiteM m a l).eval w / (hermiteM m l l).eval w =
      ((hermiteM m a l).eval w * (mahlerN m l l).eval w / w ^ Mtot) /
        ((hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot) := by
    field_simp [hQ0, hN0, pow_ne_zero Mtot hw0]
  rw [heq, norm_div]
  have hden_pos : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    have hprod_pos : 0 < r1 * (r1 - 2) := by nlinarith
    rw [sub_pos, div_lt_one hprod_pos]
    exact hr1_lb
  have hden_low : 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) ≤
      ‖(hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖ := by
    have hlow := hermiteM_diag_mul_mahlerN_exterior_lower_gen m hm l hr1 hw.ge
    have hpow_pos : 0 < ‖w‖ ^ Mtot := by
      have : (0 : ℝ) < r1 * (Mtot : ℝ) := by positivity
      exact pow_pos (hw ▸ this) Mtot
    rw [norm_div, norm_pow]
    exact (le_div_iff₀ hpow_pos).mpr hlow
  calc
    ‖(hermiteM m a l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖ /
        ‖(hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖
      ≤ ((1 / (r1 - 2)) * ((m l : ℝ) / |(l : ℝ) - (a : ℝ)| / (Mtot : ℝ))) /
          (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2))) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_low
    _ = ((1 / (r1 - 2)) / (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)))) *
          ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * (Mtot : ℝ))) := by
        rw [div_div]
        ring

private lemma poly_exists_isMaxOn_sphere_ratio_gen {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (l : Fin (d + 1)) (A : Polynomial ℂ)
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) :
    ∃ w0 ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
      (∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
        ‖A.eval w / (hermiteM m l l).eval w‖ ≤ ‖A.eval w0 / (hermiteM m l l).eval w0‖) ∧
      (A ≠ 0 → 0 < ‖A.eval w0 / (hermiteM m l l).eval w0‖) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hr1p : 0 < r1 := by linarith
  set ρ1 : ℝ := r1 * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  have hcomp : IsCompact (sphere (0 : ℂ) ρ1) := isCompact_sphere 0 ρ1
  have hne : (sphere (0 : ℂ) ρ1).Nonempty := NormedSpace.sphere_nonempty.mpr hρ1.le
  have hcont : ContinuousOn (fun w : ℂ => ‖A.eval w / (hermiteM m l l).eval w‖)
      (sphere (0 : ℂ) ρ1) := by
    refine ContinuousOn.norm ?_
    refine A.continuous.continuousOn.div (hermiteM m l l).continuous.continuousOn ?_
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact hermiteM_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw.ge
  obtain ⟨w0, hw0, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨w0, hw0, fun w hw => hmax hw, ?_⟩
  intro hA0
  obtain ⟨w1, hw1, hAw1⟩ := poly_nonzero_on_sphere_exists hA0 hρ1
  have hQ0 : (hermiteM m l l).eval w1 ≠ 0 := by
    rw [mem_sphere_zero_iff_norm] at hw1
    exact hermiteM_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw1.ge
  exact lt_of_lt_of_le (norm_pos_iff.mpr (div_ne_zero hAw1 hQ0)) (hmax hw1)

private lemma exterior_mmp_ratio_le_gen {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (l : Fin (d + 1)) (A : Polynomial ℂ) (hA : A.natDegree < m l)
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    {M : ℝ} (hM : ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
      ‖A.eval w / (hermiteM m l l).eval w‖ ≤ M)
    {z : ℂ} (hz : r1 * ((∑ c, m c : ℕ) : ℝ) < ‖z‖) :
    ‖A.eval z / (hermiteM m l l).eval z‖ ≤
      (r1 * ((∑ c, m c : ℕ) : ℝ) / ‖z‖) * M := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hr1p : 0 < r1 := by linarith
  set ρ1 : ℝ := r1 * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  set Q : Polynomial ℂ := hermiteM m l l
  have hml : 1 ≤ m l := hm l
  have hA_deg : A.natDegree ≤ m l - 1 := by omega
  have hQ_deg : Q.natDegree ≤ m l := by simpa [Q] using hermiteM_natDegree_le m hm l l
  set P1 : Polynomial ℂ := Polynomial.reflect (m l - 1) A
  set Q1 : Polynomial ℂ := Polynomial.reflect (m l) Q
  let R : ℂ → ℂ := fun u => P1.eval u / Q1.eval u
  have hQ1_ne : ∀ u ∈ closedBall (0 : ℂ) ρ1⁻¹, Q1.eval u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q1, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le (m l)), tsub_zero]
      rw [show Q = hermiteM m l l by rfl, coeff_hermiteM_diag]
      apply inv_ne_zero
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
      refine Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _ ?_
      intro heq
      apply Finset.ne_of_mem_erase hc
      ext
      exact Nat.cast_injective (sub_eq_zero.mp heq).symm
    · have hu_le : ‖u‖ ≤ ρ1⁻¹ := mem_closedBall_zero_iff.mp hu
      have hw_ge : ρ1 ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ (norm_pos_iff.mpr hu0) hρ1).mp hu_le
      let _inst : Invertible (u⁻¹ : ℂ) := invertibleOfNonzero (inv_ne_zero hu0)
      have href := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ (m l) Q hQ_deg
      change Q1.eval (⅟(u⁻¹)) * (u⁻¹) ^ (m l) = Q.eval u⁻¹ at href
      rw [invOf_eq_inv, inv_inv] at href
      have hQw : Q.eval u⁻¹ ≠ 0 := hermiteM_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw_ge
      intro hQ1_0
      rw [hQ1_0, zero_mul] at href
      exact hQw href.symm
  have hR_dc : DiffContOnCl ℂ R (ball 0 ρ1⁻¹) := by
    refine ⟨fun u hu => ?_, ?_⟩
    · refine DifferentiableAt.differentiableWithinAt ?_
      exact P1.differentiableAt.div Q1.differentiableAt (hQ1_ne u (ball_subset_closedBall hu))
    · rw [closure_ball 0 (inv_pos.mpr hρ1).ne']
      exact P1.continuous.continuousOn.div Q1.continuous.continuousOn hQ1_ne
  have hR_rel : ∀ z0 : ℂ, z0 ≠ 0 →
      R z0⁻¹ = z0 * (A.eval z0 / Q.eval z0) := by
    intro z0 hz0
    let _inst : Invertible z0 := invertibleOfNonzero hz0
    have hrefA := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z0 (m l - 1) A hA_deg
    have hrefQ := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z0 (m l) Q hQ_deg
    change P1.eval (⅟z0) * z0 ^ (m l - 1) = A.eval z0 at hrefA
    change Q1.eval (⅟z0) * z0 ^ (m l) = Q.eval z0 at hrefQ
    rw [invOf_eq_inv] at hrefA hrefQ
    by_cases hQz : Q.eval z0 = 0
    · have hQ1z : Q1.eval z0⁻¹ = 0 := by
        rw [hQz] at hrefQ
        exact (mul_eq_zero.mp hrefQ).resolve_right (pow_ne_zero _ hz0)
      simp [R, hQz, hQ1z]
    · have hQ1z : Q1.eval z0⁻¹ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrefQ
        exact hQz hrefQ.symm
      rw [← hrefA, ← hrefQ]
      have hpow : z0 ^ (m l) = z0 ^ (m l - 1) * z0 := by
        rw [← pow_succ, show m l - 1 + 1 = m l by omega]
      rw [hpow]
      have hzpow : z0 ^ (m l - 1) ≠ 0 := pow_ne_zero _ hz0
      dsimp only [R]
      field_simp [hQ1z, hzpow, hz0]
  have hfrontier : ∀ u ∈ frontier (ball (0 : ℂ) ρ1⁻¹), ‖R u‖ ≤ ρ1 * M := by
    intro u hu
    rw [frontier_ball 0 (inv_pos.mpr hρ1).ne', mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (hu ▸ inv_pos.mpr hρ1)
    have hwnorm : ‖u⁻¹‖ = ρ1 := by rw [norm_inv, hu, inv_inv]
    have hw_sph : u⁻¹ ∈ sphere (0 : ℂ) ρ1 := mem_sphere_zero_iff_norm.mpr hwnorm
    have heq := hR_rel u⁻¹ (inv_ne_zero hu0)
    rw [inv_inv] at heq
    rw [heq, norm_mul, hwnorm]
    exact mul_le_mul_of_nonneg_left (hM u⁻¹ hw_sph) hρ1.le
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ1.trans hz)
  have hzu_mem : z⁻¹ ∈ closure (ball (0 : ℂ) ρ1⁻¹) := by
    rw [closure_ball 0 (inv_pos.mpr hρ1).ne', mem_closedBall_zero_iff, norm_inv]
    exact (inv_lt_inv₀ (hρ1.trans hz) hρ1).mpr hz |>.le
  have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hR_dc
    hfrontier hzu_mem
  rw [hR_rel z hz0, norm_mul] at hmmp
  have hzpos : 0 < ‖z‖ := hρ1.trans hz
  calc
    ‖A.eval z / Q.eval z‖ = (‖z‖ * ‖A.eval z / Q.eval z‖) / ‖z‖ := by
        field_simp [hzpos.ne']
    _ ≤ (ρ1 * M) / ‖z‖ := div_le_div_of_nonneg_right hmmp hzpos.le
    _ = (ρ1 / ‖z‖) * M := by ring

/-- Outer-contour diagonal upper bound `1 + (3 / 8) / (r0 * (r0 - 2))` for `r0 > 2`. -/
noncomputable def hpDiagUb (r0 : ℝ) : ℝ := 1 + (3 / 8 : ℝ) / (r0 * (r0 - 2))

/-- Outer-contour off-diagonal decay factor `1 / (r0 - 2)` for `r0 > 2`. -/
noncomputable def hpOffdiagC (r0 : ℝ) : ℝ := 1 / (r0 - 2)

/-- Inner-contour Hermite ratio constant `(1 / (r1 - 2)) / (1 - (3 / 8) / (r1 * (r1 - 2)))`. -/
noncomputable def hpRatioC (r1 : ℝ) : ℝ :=
  (1 / (r1 - 2)) / (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)))

private noncomputable def hpF1BoundGen (r0 : ℝ) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (j a : Fin (d + 1)) : ℝ :=
  if j = a then hpDiagUb r0
  else hpOffdiagC r0 * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private noncomputable def hpF2BoundGen (r1 : ℝ) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (l a : Fin (d + 1)) : ℝ :=
  if a = l then (1 : ℝ)
  else hpRatioC r1 * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private lemma hpF1BoundGen_nonneg {r0 : ℝ} (hr0 : 2 < r0) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (j a : Fin (d + 1)) : 0 ≤ hpF1BoundGen r0 m j a := by
  dsimp only [hpF1BoundGen, hpDiagUb, hpOffdiagC]
  have hr02 : 0 < r0 - 2 := sub_pos.mpr hr0
  have hr0p : 0 < r0 := by linarith
  split_ifs <;> positivity

private lemma hpF2BoundGen_nonneg {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    {d : ℕ} (m : Fin (d + 1) → ℕ) (l a : Fin (d + 1)) : 0 ≤ hpF2BoundGen r1 m l a := by
  dsimp only [hpF2BoundGen, hpRatioC]
  have hr12 : 0 < r1 - 2 := sub_pos.mpr hr1
  have hr1p : 0 < r1 := by linarith
  have hden : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hr1_lb
  split_ifs <;> positivity

private lemma master_contour_weighted_bound_gen {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    {r1 r0 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (A B : Fin (d + 1) → Polynomial ℂ) (hA : ∀ j, (A j).natDegree < m j)
    (hB : ∀ j, (B j).natDegree < m j) (hA0 : A 0 = 0)
    (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((∑ c, m c : ℕ) : ℝ))))
    (hΦ_bd : ∀ j, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) (r0 * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ)
    (hcong : ∀ k < ∑ c, m c,
      iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0)
    (M : Fin (d + 1) → ℝ) (hM0 : ∀ j, j ≠ 0 → 0 ≤ M j)
    (hM_bd : ∀ j, j ≠ 0 →
      ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
        ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j)
    {l : Fin (d + 1)} (hl : l ≠ 0)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ))) :
    ‖(B l).eval w / (hermiteM m l l).eval w‖ ≤
      δ * (M l + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, M j *
        ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot :=
    (hm l).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  have hr1p : 0 < r1 := by linarith
  have hr0p : 0 < r0 := by linarith
  have hr0 : 2 < r0 := hr1.trans hr10
  set ρ1 : ℝ := r1 * (Mtot : ℝ)
  set ρ0 : ℝ := r0 * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  have hρ0 : 0 < ρ0 := by positivity
  have hρ10 : ρ1 < ρ0 := mul_lt_mul_of_pos_right hr10 (by positivity)
  have hw_norm : ‖w‖ = ρ1 := mem_sphere_zero_iff_norm.mp hw
  have hw_ball : w ∈ ball (0 : ℂ) ρ0 := mem_ball_zero_iff.mpr (hw_norm ▸ hρ10)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hρ1)
  have hQl0 : (hermiteM m l l).eval w ≠ 0 :=
    hermiteM_diag_ne_zero_exterior_gen m hm l hr1 hr1_lb hw_norm.ge
  have hΦ_cl : ∀ j : Fin (d + 1), ∀ z ∈ closedBall (0 : ℂ) ρ0, ‖Φ j z‖ ≤ δ := by
    intro j z hz
    by_cases hj0 : j = 0
    · subst hj0; simpa [hΦ0] using hδ
    · rw [← closure_ball 0 hρ0.ne'] at hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hΦ_dc j hj0) ?_ hz
      intro z' hz'
      rw [frontier_ball 0 hρ0.ne'] at hz'
      exact hΦ_bd j hj0 z' hz'
  let F : Fin (d + 1) → ℂ → ℂ := fun j z => (A j).eval z * Φ j z
  have hF_dc : ∀ j, DiffContOnCl ℂ (F j) (ball 0 ρ0) := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simpa [F, hA0] using diffContOnCl_const (c := (0 : ℂ)) (s := ball (0 : ℂ) ρ0)
    · refine ⟨(A j).differentiable.differentiableOn.mul (hΦ_dc j hj0).differentiableOn, ?_⟩
      exact (A j).continuous.continuousOn.mul (hΦ_dc j hj0).continuousOn
  have hid := master_contour_identity m hm hρ0 B hB F hF_dc hcong l hw_ball hw0
  let g : ℂ → ℂ := fun z =>
    (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
      F j z * (mahlerN m j a).eval z * ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) /
      (z ^ Mtot * (z - w))
  have hdiv_id : (B l).eval w / (hermiteM m l l).eval w =
      F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z := by
    have hconst : (∮ z in C(0, ρ0),
        (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
          F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
          (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w =
        ∮ z in C(0, ρ0), g z := by
      rw [div_eq_mul_inv, mul_comm _ ((hermiteM m l l).eval w)⁻¹,
        ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
      dsimp only [g]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm ((hermiteM m l l).eval w)⁻¹]
      ring
    calc
      (B l).eval w / (hermiteM m l l).eval w
        = (F l w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
            (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
              F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
              (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w := by rw [hid]
      _ = F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ((∮ z in C(0, ρ0),
            (∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
              F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
              (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w) := by ring
      _ = F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z := by
          rw [hconst]
  have hg_bd : ∀ z ∈ sphere (0 : ℂ) ρ0,
      ‖g z‖ ≤ (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
    intro z hz
    have hz_norm : ‖z‖ = ρ0 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hρ0)
    have hzw_norm : ρ0 - ρ1 ≤ ‖z - w‖ := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
      linarith
    have hzw_pos : 0 < ρ0 - ρ1 := sub_pos.mpr hρ10
    have hg_rew : g z =
        (∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) / (z - w) := by
      have hsum_j : ∑ a : Fin (d + 1), ∑ j : Fin (d + 1),
          F j z * (mahlerN m j a).eval z * ((hermiteM m a l).eval w / (hermiteM m l l).eval w) =
          ∑ j ∈ Finset.univ.erase 0, ∑ a : Fin (d + 1),
            F j z * (mahlerN m j a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) := by
        rw [Finset.sum_comm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
        have hzero0 : ∑ a : Fin (d + 1),
            F 0 z * (mahlerN m 0 a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [F, hA0]
        rw [hzero0, zero_add]
      have hdiv_z :
          (∑ j ∈ Finset.univ.erase 0, ∑ a : Fin (d + 1),
            F j z * (mahlerN m j a).eval z *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) / z ^ Mtot =
          ∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
            ∑ a : Fin (d + 1),
              ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hQj0 : (hermiteM m j j).eval z ≠ 0 :=
          hermiteM_diag_ne_zero_exterior_gen m hm j hr1 hr1_lb (hρ10.le.trans hz_norm.ge)
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [F]
        field_simp [hQj0, pow_ne_zero Mtot hz0]
      dsimp only [g]
      rw [hsum_j, div_mul_eq_div_div, hdiv_z]
    rw [hg_rew, norm_div]
    have hnum_bd :
        ‖∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
        δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hΦj : ‖Φ j z‖ ≤ δ := hΦ_cl j z (mem_closedBall_zero_iff.mpr hz_norm.le)
      have hAj : ‖(A j).eval z / (hermiteM m j j).eval z‖ ≤ (ρ1 / ρ0) * M j := by
        have hmmp := exterior_mmp_ratio_le_gen m hm j (A j) (hA j) hr1 hr1_lb (hM_bd j hj0)
          (hz_norm ▸ hρ10)
        simpa [Mtot, ρ1, hz_norm] using hmmp
      have hF12 :
          ‖∑ a : Fin (d + 1),
              ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
              ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
          ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul]
        have hf1 : ‖(hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot‖ ≤
            hpF1BoundGen r0 m j a := by
          dsimp only [hpF1BoundGen]
          by_cases hja : j = a
          · subst hja
            rw [if_pos rfl]
            exact hermiteM_diag_mul_mahlerN_circle_upper_gen m hm j hr0 hz_norm
          · rw [if_neg hja]
            exact hermiteM_offdiag_mul_mahlerN_circle_upper_gen m hm hja hr0 hz_norm
        have hf2 : ‖(hermiteM m a l).eval w / (hermiteM m l l).eval w‖ ≤
            hpF2BoundGen r1 m l a := by
          dsimp only [hpF2BoundGen]
          by_cases hal : a = l
          · subst hal
            rw [if_pos rfl, div_self hQl0, norm_one]
          · rw [if_neg hal]
            exact hermiteM_ratio_circle_upper_gen m hm hal hr1 hr1_lb hw_norm
        exact mul_le_mul hf1 hf2 (norm_nonneg _) (hpF1BoundGen_nonneg hr0 m j a)
      rw [norm_mul, norm_mul]
      calc
        ‖Φ j z‖ * ‖(A j).eval z / (hermiteM m j j).eval z‖ * ‖∑ a : Fin (d + 1), _‖
          ≤ (δ * ((ρ1 / ρ0) * M j)) *
              ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
            refine mul_le_mul (mul_le_mul hΦj hAj (norm_nonneg _) hδ) hF12 (norm_nonneg _) ?_
            exact mul_nonneg hδ (mul_nonneg (by positivity) (hM0 j hj0))
        _ = δ * (ρ1 / ρ0) *
              (M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by
            ring
    have hsum_nonneg : 0 ≤ δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
      refine mul_nonneg (mul_nonneg hδ (by positivity)) (Finset.sum_nonneg fun j hj => ?_)
      exact mul_nonneg (hM0 j (Finset.ne_of_mem_erase hj))
        (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hpF1BoundGen_nonneg hr0 _ _ _) (hpF2BoundGen_nonneg hr1 hr1_lb _ _ _))
    calc
      ‖∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a : Fin (d + 1),
            ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ / ‖z - w‖
        ≤ (δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
            M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) /
            (ρ0 - ρ1) :=
          div_le_div₀ hsum_nonneg hnum_bd hzw_pos hzw_norm
      _ = (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) * ∑ j ∈ Finset.univ.erase 0,
            M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by ring
  have hint_bd :
      ‖(2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖ ≤
        δ * ((r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by
    have hsm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ0.le hg_bd
    rw [smul_eq_mul] at hsm
    refine hsm.trans_eq ?_
    have hM0_ne : (Mtot : ℝ) ≠ 0 := by positivity
    have hr_ne : r0 - r1 ≠ 0 := sub_ne_zero.mpr hr10.ne'
    have hpref : ρ0 * (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) = δ * (r1 / (r0 - r1)) := by
      dsimp only [ρ1, ρ0]
      field_simp [hM0_ne, hr0p.ne', hr_ne]
    rw [← mul_assoc, hpref, mul_assoc]
  have hfirst_bd : ‖F l w / (hermiteM m l l).eval w‖ ≤ δ * M l := by
    have heq : F l w / (hermiteM m l l).eval w =
        Φ l w * ((A l).eval w / (hermiteM m l l).eval w) := by
      dsimp only [F]
      ring
    rw [heq, norm_mul]
    have hΦl : ‖Φ l w‖ ≤ δ :=
      hΦ_cl l w (mem_closedBall_zero_iff.mpr (hw_norm ▸ hρ10.le))
    exact mul_le_mul hΦl (hM_bd l hl w hw) (norm_nonneg _) hδ
  rw [hdiv_id]
  calc
    ‖F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖
      ≤ ‖F l w / (hermiteM m l l).eval w‖ + ‖(2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖ :=
        norm_sub_le _ _
    _ ≤ δ * M l + δ * ((r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) :=
        add_le_add hfirst_bd hint_bd
    _ = δ * (M l + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by ring

private lemma general_wronskian_stability_gen {d Mtot : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (hM : Mtot = ∑ c, m c)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin Mtot)
    (f_pert f_exp : Fin Mtot → ℂ → ℂ)
    (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0)
    (r0 : ℝ) (hr0 : 0 < r0)
    (δ : ℝ) (hδ : 0 ≤ δ) (K_op : ℝ) (hK : 0 ≤ K_op)
    (hf_exp : ∀ j i w, f_exp (e ⟨j, i⟩) w = w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w))
    (hf_pert : ∀ j i w,
      f_pert (e ⟨j, i⟩) w = w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)))
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 (r0 * (Mtot : ℝ))))
    (hKop : ∀ (μ : ℂ) (A B : Fin (d + 1) → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < Mtot, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ K_op * δ) :
    complexWronskian Mtot f_exp 0 ≠ 0 ∧
      ‖complexWronskian Mtot f_pert 0 / complexWronskian Mtot f_exp 0 - 1‖ ≤
        (1 + K_op * δ) ^ (∑ j ∈ Finset.univ.erase 0, m j) - 1 := by
  subst hM
  have hMtot : 1 ≤ ∑ c, m c :=
    (hm 0).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  set ρ0 : ℝ := r0 * ((∑ c, m c : ℕ) : ℝ)
  have hρ0 : 0 < ρ0 := by positivity
  have hΦ_cd : ∀ j : Fin (d + 1), ContDiffAt ℂ (∑ c, m c) (Φ j) 0 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [hΦ0]; exact contDiffAt_const
    · have h0nhds : ball (0 : ℂ) ρ0 ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hρ0)
      exact (((hΦ_dc j hj0).differentiableOn.contDiffOn isOpen_ball).contDiffAt h0nhds).of_le
        le_top
  have hG_exp_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w)) 0 :=
    fun j => contDiffAt_cexp_const_mul (j : ℂ) (∑ c, m c) 0
  have hG_pert_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) 0 :=
    fun j => (hG_exp_cd j).mul (contDiffAt_const.add (hΦ_cd j))
  let Te := wronskianMat (∑ c, m c) f_exp
  let TG := wronskianMat (∑ c, m c) f_pert
  have hTe_inj : ∀ v : Fin (∑ c, m c) → ℂ, Te *ᵥ v = 0 → v = 0 := by
    intro v hv
    let B := polysOfVec m e v
    have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), (0 : ℂ) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      intro k hk
      have hrw := congrFun hv ⟨k, hk⟩
      rw [Pi.zero_apply, wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd
        hf_exp v ⟨k, hk⟩] at hrw
      simpa using hrw
    have hB0 : ∀ l : Fin (d + 1), B l = 0 := by
      intro l
      have hid := fun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) =>
        master_contour_identity m hm one_pos B (polysOfVec_natDegree_lt m hm e v)
          (fun _ _ => 0) (fun _ => diffContOnCl_const) hcong l hw hw0
      by_contra hl0
      have hsph_none : ∀ w ∈ sphere (0 : ℂ) (1 / 2 : ℝ), (B l).eval w = 0 := by
        intro w hw
        have hw_norm : ‖w‖ = (1 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
        have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
        have heq := hid hw_ball hw0
        have hint0 : (∮ z in C(0, (1 : ℝ)), (0 : ℂ)) = 0 := by
          simpa using circleIntegral.integral_const_mul (0 : ℂ) (fun _ => (1 : ℂ)) 0 1
        simp only [zero_mul, Finset.sum_const_zero, zero_div] at heq
        rw [hint0, mul_zero, sub_self] at heq
        exact heq
      obtain ⟨w, hw, hne⟩ := poly_nonzero_on_sphere_exists hl0 (by norm_num : (0 : ℝ) < 1 / 2)
      exact hne (hsph_none w hw)
    exact (polysOfVec_eq_zero_iff m e v).mp hB0
  have hTe_det : Te.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hTe_inj v hmul)
  refine ⟨hTe_det, ?_⟩
  change ‖TG.det / Te.det - 1‖ ≤ _
  have hTe_unit : IsUnit Te.det := isUnit_iff_ne_zero.mpr hTe_det
  have hdiv_det : TG.det / Te.det = (Te⁻¹ * TG).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    field_simp [hTe_det]
  let P : Matrix (Fin (∑ c, m c)) (Fin (∑ c, m c)) ℂ := Te⁻¹ * (TG - Te)
  have h1P : Te⁻¹ * TG = 1 + P := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hTe_unit]
    abel
  rw [hdiv_det, h1P]
  let p : Fin (∑ c, m c) → Prop := fun s => (e.symm s).1 = 0
  have hP_col0 : ∀ r s : Fin (∑ c, m c), p s → P r s = 0 := by
    intro r s hs
    have hTG_col0 : ∀ k : Fin (∑ c, m c), (TG - Te) k s = 0 := by
      intro k
      have h0 : f_pert s = f_exp s := by
        ext w
        rcases hxy : e.symm s with ⟨j0, i0⟩
        have hj0 : j0 = 0 := by simpa [p, hxy] using hs
        subst hj0
        have hs_eq : s = e ⟨0, i0⟩ := by
          rw [← hxy]
          exact (e.apply_symm_apply s).symm
        rw [hs_eq, hf_pert, hf_exp, hΦ0]
        simp
      dsimp only [Matrix.sub_apply, TG, Te, wronskianMat]
      rw [h0, sub_self]
    dsimp only [P, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hTG_col0 k, mul_zero]
  have htwo : (1 + P).det =
      (Matrix.toSquareBlockProp (1 + P) p).det *
        (Matrix.toSquareBlockProp (1 + P) fun i => ¬ p i).det := by
    refine Matrix.twoBlockTriangular_det (1 + P) p fun i hi j hj => ?_
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [Matrix.add_apply, Matrix.one_apply_ne hij, hP_col0 i j hj]
  have hblock1 : Matrix.toSquareBlockProp (1 + P) p = 1 := by
    ext i j
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.add_apply,
      hP_col0 i.1 j.1 j.2, add_zero, Matrix.one_apply, Subtype.ext_iff]
  let P_sub : Matrix {s : Fin (∑ c, m c) // ¬ p s} {s : Fin (∑ c, m c) // ¬ p s} ℂ :=
    Matrix.toSquareBlockProp P (fun i => ¬ p i)
  have hblock2 : Matrix.toSquareBlockProp (1 + P) (fun i => ¬ p i) = 1 + P_sub := by
    ext i j
    simp [P_sub, Matrix.toSquareBlockProp_def, Matrix.one_apply, Subtype.coe_inj]
  rw [htwo, hblock1, Matrix.det_one, one_mul, hblock2]
  have hcard_eq : Fintype.card {s : Fin (∑ c, m c) // ¬ p s} = ∑ j ∈ Finset.univ.erase 0, m j := by
    let e_sub : (Σ j : {j : Fin (d + 1) // j ≠ 0}, Fin (m j.1)) ≃
        {s : Fin (∑ c, m c) // ¬ p s} :=
      { toFun := fun ⟨j, i⟩ => ⟨e ⟨j.1, i⟩, by simp [p, j.2]⟩
        invFun := fun s => ⟨⟨(e.symm s.1).1, s.2⟩, (e.symm s.1).2⟩
        left_inv := fun ⟨⟨j, hj⟩, i⟩ => by
          have hmk : ∀ (x : Σ a : Fin (d + 1), Fin (m a)) (hx : x = ⟨j, i⟩) (hx1 : x.1 ≠ 0),
              (⟨⟨x.1, hx1⟩, x.2⟩ : Σ a : {a : Fin (d + 1) // a ≠ 0}, Fin (m a)) =
                ⟨⟨j, hj⟩, i⟩ := fun _ hx _ => by cases hx; rfl
          exact hmk _ (e.symm_apply_apply ⟨j, i⟩) _
        right_inv := fun s => by
          ext
          simp }
    rw [← Fintype.card_congr e_sub, Fintype.card_sigma]
    have hfilt : ∑ j : {j : Fin (d + 1) // j ≠ 0}, Fintype.card (Fin (m j.1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => j ≠ 0), m j := by
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter (fun j : Fin (d + 1) => j ≠ 0))
        (by simp) m).symm
    rw [hfilt]
    congr 1
    ext j
    simp
  rw [← hcard_eq]
  refine norm_det_one_add_sub_one_le P_sub (mul_nonneg hK hδ) fun μ v_sub hv0 hmul => ?_
  let v : Fin (∑ c, m c) → ℂ := fun s => if h : ¬ p s then v_sub ⟨s, h⟩ else 0
  let w : Fin (∑ c, m c) → ℂ := P *ᵥ v
  let A : Fin (d + 1) → Polynomial ℂ := polysOfVec m e v
  let B : Fin (d + 1) → Polynomial ℂ := polysOfVec m e w
  have hA0 : A 0 = 0 := by
    dsimp only [A, polysOfVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp_e : p (e ⟨0, i⟩) := by simp [p]
    have hv_zero : v (e ⟨0, i⟩) = 0 := dif_neg (not_not.mpr hp_e)
    simp [hv_zero]
  have hA_ne : ∃ l, l ≠ 0 ∧ A l ≠ 0 := by
    have hv_ex : ∃ s : {s : Fin (∑ c, m c) // ¬ p s}, v_sub s ≠ 0 :=
      Function.ne_iff.mp hv0
    rcases hv_ex with ⟨⟨s, hs⟩, hsv⟩
    refine ⟨(e.symm s).1, hs, ?_⟩
    intro h0
    have hc := congrArg (fun q => Polynomial.coeff q (e.symm s).2) h0
    rw [Polynomial.coeff_zero, polysOfVec_coeff] at hc
    have hes : e ⟨(e.symm s).1, (e.symm s).2⟩ = s := e.apply_symm_apply s
    have hvs : v s = v_sub ⟨s, hs⟩ := dif_pos hs
    rw [hes, hvs] at hc
    exact hsv hc
  have hBw_eq : ∀ l, l ≠ 0 → B l = μ • A l := by
    intro l hl
    dsimp only [A, B, polysOfVec]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp_e : ¬ p (e ⟨l, i⟩) := by simp [p, hl]
    have hw_sub : w (e ⟨l, i⟩) = (P_sub *ᵥ v_sub) ⟨e ⟨l, i⟩, hp_e⟩ := by
      dsimp only [w, P_sub, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => ¬ p s)]
      have hzero_part : ∑ x ∈ Finset.univ.filter (fun s => ¬ ¬ p s),
          P (e ⟨l, i⟩) x * v x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hpx : p x := by simpa using (Finset.mem_filter.mp hx).2
        simp [v, hpx]
      rw [hzero_part, add_zero]
      have h_sub_sum : ∑ x : {s : Fin (∑ c, m c) // ¬ p s},
          P.toSquareBlockProp (fun i => ¬ p i) ⟨e ⟨l, i⟩, hp_e⟩ x * v_sub x =
          ∑ x : {s : Fin (∑ c, m c) // ¬ p s}, P (e ⟨l, i⟩) x.1 * v x.1 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [Matrix.toSquareBlockProp_def, v, s.2]
      rw [h_sub_sum]
      exact Finset.sum_subtype (p := fun s => ¬ p s)
        (Finset.univ.filter (fun s => ¬ p s)) (by simp) (fun x => P (e ⟨l, i⟩) x * v x)
    have hmu := congrFun hmul ⟨e ⟨l, i⟩, hp_e⟩
    rw [← hw_sub, Pi.smul_apply, smul_eq_mul] at hmu
    have hve : v (e ⟨l, i⟩) = v_sub ⟨e ⟨l, i⟩, hp_e⟩ := dif_pos hp_e
    rw [hmu, ← hve, ← smul_eq_mul μ, ← Polynomial.smul_C, smul_mul_assoc]
  have hTe_w : Te *ᵥ w = (TG - Te) *ᵥ v := by
    dsimp only [w, P]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTe_unit,
      Matrix.one_mul]
  have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
      ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
        ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
    intro k hk
    have hr := congrFun hTe_w ⟨k, hk⟩
    rw [Matrix.sub_mulVec, Pi.sub_apply] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp w ⟨k, hk⟩] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_pert _ hG_pert_cd hf_pert v ⟨k, hk⟩] at hr
    rw [wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp v ⟨k, hk⟩] at hr
    have hs1 : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z)) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_exp_cd j).of_le (by exact_mod_cast hk.le))
    have hs_pert : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
          (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_pert_cd j).of_le (by exact_mod_cast hk.le))
    have hs_exp : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z)) 0 := by
      refine ContDiffAt.sum fun j _ => ?_
      exact (contDiffAt_poly_eval _ k 0).mul ((hG_exp_cd j).of_le (by exact_mod_cast hk.le))
    have hfun_eq :
        (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
            (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) -
          (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z)) =
          fun z : ℂ => ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z) := by
      ext z
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs2 : ContDiffAt ℂ k
        (fun z : ℂ => ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) *
          Complex.exp ((j : ℂ) * z)) 0 := by
      rw [← hfun_eq]
      exact hs_pert.sub hs_exp
    rw [iteratedDeriv_fun_sub hs1 hs2]
    rw [← iteratedDeriv_fun_sub hs_pert hs_exp] at hr
    have hr' : iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z)) 0 =
        iteratedDeriv k ((fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z *
            (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) -
          (fun z : ℂ => ∑ j : Fin (d + 1), (A j).eval z * Complex.exp ((j : ℂ) * z))) 0 := hr
    rw [hfun_eq] at hr'
    exact sub_eq_zero.mpr hr'
  exact hKop μ A B (polysOfVec_natDegree_lt m hm e v) (polysOfVec_natDegree_lt m hm e w)
    hA0 hA_ne hBw_eq hcong

private lemma hp_stability_core_dn1_gen {m0 m1 : ℕ} (hm0 : 1 ≤ m0) (hm1 : 1 ≤ m1)
    (r1 r0 K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (hK1 : 1 + (r1 / (r0 - r1)) * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) ≤
      K_op)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 (r0 * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 ≠ 0 ∧
      ‖complexWronskian (m0 + m1)
          (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
        complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
        (1 + K_op * δ) ^ m1 - 1 := by
  have hr0 : 2 < r0 := hr1.trans hr10
  have hr0p : 0 < r0 := by linarith
  have hK_nn : 0 ≤ K_op := by
    have hr12 : 0 < r1 - 2 := sub_pos.mpr hr1
    have hr02 : 0 < r0 - 2 := sub_pos.mpr hr0
    have hr01 : 0 < r0 - r1 := sub_pos.mpr hr10
    have hr1p : 0 < r1 := by linarith
    have hden : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hr1_lb
    have hpos : 0 ≤ 1 + (r1 / (r0 - r1)) *
        (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) := by
      dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; positivity
    exact hpos.trans hK1
  let m : Fin 2 → ℕ := ![m0, m1]
  have hm : ∀ c : Fin 2, 1 ≤ m c := fun c => by fin_cases c <;> simp [m, hm0, hm1]
  have hM : m0 + m1 = ∑ c : Fin 2, m c := by simp [m, Fin.sum_univ_two]
  have herase : ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, m j = m1 := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 2)) m (Finset.mem_univ 0)
    rw [Fin.sum_univ_two] at hs
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs ⊢
    omega
  let Φ : Fin 2 → ℂ → ℂ := fun j => if j = 0 then 0 else Φ1
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hf_exp : ∀ (j : Fin 2) (i : Fin (m j)) (w : ℂ),
      hpSystem1 m0 m1 Complex.exp (hpIndexEquiv1 m0 m1 ⟨j, i⟩) w =
        w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w) := by
    intro j i w
    rcases j with ⟨_ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.castAdd m1 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_left]
      simp
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd m0 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_right]
      simp
    · omega
  have hf_pert : ∀ (j : Fin 2) (i : Fin (m j)) (w : ℂ),
      hpSystem1 m0 m1 (fun z => Complex.exp z * (1 + Φ1 z)) (hpIndexEquiv1 m0 m1 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) := by
    intro j i w
    rcases j with ⟨_ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.castAdd m1 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_left]
      conv_lhs => change w ^ (i : ℕ); rw [← mul_one (w ^ (i : ℕ))]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 2) = 0 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv1 m0 m1 ⟨⟨_, hj⟩, i⟩ = Fin.natAdd m0 ⟨i.1, hi⟩ from rfl]
      rw [hpSystem1, Fin.addCases_right]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 2) = 1 from Fin.ext rfl]
      simp [Φ]
    · omega
  have hΦ_dc' : ∀ j : Fin 2, j ≠ 0 →
      DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((m0 + m1 : ℕ) : ℝ))) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simpa [Φ] using hΦ1_dc
  have hΦ_bd' : ∀ j : Fin 2, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) (r0 * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ := by
    intro j hj z hz
    fin_cases j
    · exact absurd rfl hj
    · rw [← hM] at hz
      simpa [Φ] using hΦ1_bd z hz
  have hKop : ∀ (μ : ℂ) (A B : Fin 2 → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < m0 + m1, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 2, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 2, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ K_op * δ := by
    intro μ A B hA hB hA0 ⟨l, hl0, hAl⟩ hBw hcong
    have hl1 : l = 1 := by fin_cases l <;> simp_all
    subst hl1
    obtain ⟨w1, hw1_sph, hM1_bd, hM1_pos⟩ :=
      poly_exists_isMaxOn_sphere_ratio_gen m hm 1 (A 1) hr1 hr1_lb
    set M1 : ℝ := ‖(A 1).eval w1 / (hermiteM m 1 1).eval w1‖
    have hM1p : 0 < M1 := hM1_pos hAl
    let M : Fin 2 → ℝ := fun j => if j = 1 then M1 else 0
    have hM0 : ∀ j : Fin 2, j ≠ 0 → 0 ≤ M j := by
      intro j _; dsimp only [M]; split_ifs <;> linarith
    have hM_bd : ∀ j : Fin 2, j ≠ 0 →
        ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
          ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j := by
      intro j hj w hw
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      simpa [M] using hM1_bd w hw
    have hΦ_dc_sum : ∀ j : Fin 2, j ≠ 0 →
        DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((∑ c, m c : ℕ) : ℝ))) := by
      simpa only [← hM] using hΦ_dc'
    have hcong_sum : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 2, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 2, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      simpa only [← hM] using hcong
    have hmcb := master_contour_weighted_bound_gen m hm hr1 hr1_lb hr10 A B hA hB hA0 Φ hΦ0
      hδ hΦ_dc_sum hΦ_bd' hcong_sum M hM0 hM_bd (by decide : (1 : Fin 2) ≠ 0) hw1_sph
    have hLHS : ‖(B 1).eval w1 / (hermiteM m 1 1).eval w1‖ = ‖μ‖ * M1 := by
      rw [hBw 1 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    set Mtot : ℕ := ∑ c, m c
    have hMpos : (0 : ℝ) < (Mtot : ℝ) := by
      have : 1 ≤ Mtot := by rw [← hM]; omega
      positivity
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ)
    set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    have hx_sum : x0 + x1 = 1 := by
      dsimp only [x0, x1]
      rw [← add_div, ← Nat.cast_add, show m 0 + m 1 = Mtot by simp [Mtot, Fin.sum_univ_two]]
      exact div_self hMpos.ne'
    have hx01 : x0 * x1 ≤ 1 / 4 := by nlinarith [sq_nonneg (x0 - x1)]
    have hFsum : ∑ a : Fin 2, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a =
        hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1) := by
      rw [Fin.sum_univ_two]
      simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0),
        if_neg (by decide : (0 : Fin 2) ≠ 1)]
      have h01 : |((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ)| = 1 := by norm_num
      rw [h01, one_mul]
      dsimp only [x0, x1]
      ring
    rw [herase1, Finset.sum_singleton, hFsum] at hmcb
    have hM_val : M 1 = M1 := by simp [M]
    rw [hLHS, hM_val] at hmcb
    have hc12_nn : 0 ≤ hpOffdiagC r0 * hpRatioC r1 := by
      have hr12 : 0 < r1 - 2 := sub_pos.mpr hr1
      have hr02 : 0 < r0 - 2 := sub_pos.mpr hr0
      have hr1p : 0 < r1 := by linarith
      have hden : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
        rw [sub_pos, div_lt_one (by positivity)]; exact hr1_lb
      dsimp only [hpOffdiagC, hpRatioC]; positivity
    have hFsum_le : hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1) ≤
        hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hx01 hc12_nn)
    have hrow : 1 + (r1 / (r0 - r1)) *
        (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1)) ≤ K_op := by
      have hr_nn : 0 ≤ r1 / (r0 - r1) := by
        have : 0 < r1 := by linarith
        have : 0 < r0 - r1 := sub_pos.mpr hr10
        positivity
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFsum_le hr_nn)).trans hK1
    have hle_mul : ‖μ‖ * M1 ≤ (K_op * δ) * M1 := by
      calc
        ‖μ‖ * M1 ≤ δ * (M1 + (r1 / (r0 - r1)) *
            (M1 * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1)))) := hmcb
        _ = (δ * (1 + (r1 / (r0 - r1)) *
            (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1)))) * M1 := by ring
        _ ≤ (K_op * δ) * M1 := by
            refine mul_le_mul_of_nonneg_right ?_ hM1p.le
            rw [mul_comm K_op δ]
            exact mul_le_mul_of_nonneg_left hrow hδ
    exact le_of_mul_le_mul_right hle_mul hM1p
  have hgen := general_wronskian_stability_gen m hm hM (hpIndexEquiv1 m0 m1)
    (hpSystem1 m0 m1 (fun z => Complex.exp z * (1 + Φ1 z)))
    (hpSystem1 m0 m1 Complex.exp) Φ hΦ0 r0 hr0p δ hδ K_op hK_nn
    hf_exp hf_pert hΦ_dc' hKop
  simpa only [herase] using hgen

private lemma hp_stability_core_dn2_gen {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0)
    (r1 r0 w_opt K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    (hr10 : r1 < r0) (hw_pos : 0 < w_opt)
    (hK1 : 1 + (r1 / (r0 - r1)) *
      ((hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
        w_opt * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ))) ≤ K_op)
    (hK2 : w_opt + (r1 / (r0 - r1)) *
      (((hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)) +
        w_opt * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ))) ≤ w_opt * K_op)
    (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2_dc : DiffContOnCl ℂ Φ2 (ball 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 ≠ 0 ∧
      ‖complexWronskian (m0 + m1 + m2)
          (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
            (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
        complexWronskian (m0 + m1 + m2)
          (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
        (1 + K_op * δ) ^ (m1 + m2) - 1 := by
  have hr0 : 2 < r0 := hr1.trans hr10
  have hr0p : 0 < r0 := by linarith
  have hr12 : 0 < r1 - 2 := sub_pos.mpr hr1
  have hr02 : 0 < r0 - 2 := sub_pos.mpr hr0
  have hr01 : 0 < r0 - r1 := sub_pos.mpr hr10
  have hr1p : 0 < r1 := by linarith
  have hden : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hr1_lb
  have hU_nn : 0 ≤ hpDiagUb r0 := by dsimp only [hpDiagUb]; positivity
  have hc1_nn : 0 ≤ hpOffdiagC r0 := by dsimp only [hpOffdiagC]; positivity
  have hc2_nn : 0 ≤ hpRatioC r1 := by dsimp only [hpRatioC]; positivity
  have hc12_nn : 0 ≤ hpOffdiagC r0 * hpRatioC r1 := mul_nonneg hc1_nn hc2_nn
  have hc1_c2_sum : 0 ≤ hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1 :=
    add_nonneg hc1_nn (mul_nonneg hU_nn hc2_nn)
  have hU_c2_c1 : 0 ≤ hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0 :=
    add_nonneg (mul_nonneg hU_nn hc2_nn) hc1_nn
  have hr_nn : 0 ≤ r1 / (r0 - r1) := by positivity
  have hK_nn : 0 ≤ K_op := by
    have hpos : 0 ≤ 1 + (r1 / (r0 - r1)) *
        ((hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
          w_opt * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ))) := by positivity
    exact hpos.trans hK1
  have hm1 : 1 ≤ m1 := hm2.trans hm21
  have hm0 : 1 ≤ m0 := hm1.trans hm10
  let m : Fin 3 → ℕ := ![m0, m1, m2]
  have hm : ∀ c : Fin 3, 1 ≤ m c := fun c => by fin_cases c <;> simp [m, hm0, hm1, hm2]
  have hM : m0 + m1 + m2 = ∑ c : Fin 3, m c := by simp [m, Fin.sum_univ_three, add_assoc]
  have herase : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, m j = m1 + m2 := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) m (Finset.mem_univ 0)
    rw [Fin.sum_univ_three] at hs
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs ⊢
    omega
  let Φ : Fin 3 → ℂ → ℂ := ![0, Φ1, Φ2]
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hf_exp : ∀ (j : Fin 3) (i : Fin (m j)) (w : ℂ),
      hpSystem2 m0 m1 m2 Complex.exp (fun z => Complex.exp (2 * z))
          (hpIndexEquiv2 m0 m1 m2 ⟨j, i⟩) w =
        w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w) := by
    intro j i w
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.castAdd m1 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_left]
      simp
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.natAdd m0 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_right]
      simp
    · have hi : (i : ℕ) < m2 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.natAdd (m0 + m1) ⟨i.1, hi⟩ from rfl]
      rw [hpSystem2, Fin.addCases_right]
      simp
    · omega
  have hf_pert : ∀ (j : Fin 3) (i : Fin (m j)) (w : ℂ),
      hpSystem2 m0 m1 m2 (fun z => Complex.exp z * (1 + Φ1 z))
          (fun z => Complex.exp (2 * z) * (1 + Φ2 z))
          (hpIndexEquiv2 m0 m1 m2 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) := by
    intro j i w
    rcases j with ⟨_ | _ | _ | j, hj⟩
    · have hi : (i : ℕ) < m0 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.castAdd m1 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_left]
      conv_lhs => change w ^ (i : ℕ); rw [← mul_one (w ^ (i : ℕ))]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 3) = 0 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m1 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.castAdd m2 (Fin.natAdd m0 ⟨i.1, hi⟩) from rfl]
      rw [hpSystem2, Fin.addCases_left, hpSystem1, Fin.addCases_right]
      congr 1
      rw [show (⟨_, hj⟩ : Fin 3) = 1 from Fin.ext rfl]
      simp [Φ]
    · have hi : (i : ℕ) < m2 := by have h := i.isLt; dsimp only [m] at h; exact h
      rw [show hpIndexEquiv2 m0 m1 m2 ⟨⟨_, hj⟩, i⟩ =
        Fin.natAdd (m0 + m1) ⟨i.1, hi⟩ from rfl]
      rw [hpSystem2, Fin.addCases_right]
      congr 1
    · omega
  have hΦ_dc' : ∀ j : Fin 3, j ≠ 0 →
      DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simpa [Φ] using hΦ1_dc
    · simpa [Φ] using hΦ2_dc
  have hΦ_bd' : ∀ j : Fin 3, j ≠ 0 →
      ∀ z ∈ sphere (0 : ℂ) (r0 * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ := by
    intro j hj z hz
    fin_cases j
    · exact absurd rfl hj
    · rw [← hM] at hz; simpa [Φ] using hΦ1_bd z hz
    · rw [← hM] at hz; simpa [Φ] using hΦ2_bd z hz
  have hKop : ∀ (μ : ℂ) (A B : Fin 3 → Polynomial ℂ),
      (∀ j, (A j).natDegree < m j) → (∀ j, (B j).natDegree < m j) →
      A 0 = 0 → (∃ l, l ≠ 0 ∧ A l ≠ 0) →
      (∀ l, l ≠ 0 → B l = μ • A l) →
      (∀ k < m0 + m1 + m2, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 3, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 3, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0) →
      ‖μ‖ ≤ K_op * δ := by
    intro μ A B hA hB hA0 ⟨l, hl0, hAl⟩ hBw hcong
    obtain ⟨w1, hw1_sph, hM1_bd, hM1_pos⟩ :=
      poly_exists_isMaxOn_sphere_ratio_gen m hm 1 (A 1) hr1 hr1_lb
    obtain ⟨w2, hw2_sph, hM2_bd, hM2_pos⟩ :=
      poly_exists_isMaxOn_sphere_ratio_gen m hm 2 (A 2) hr1 hr1_lb
    set M1 : ℝ := ‖(A 1).eval w1 / (hermiteM m 1 1).eval w1‖
    set M2 : ℝ := ‖(A 2).eval w2 / (hermiteM m 2 2).eval w2‖
    set S : ℝ := max M1 (w_opt⁻¹ * M2)
    have hM1_le_S : M1 ≤ S := le_max_left _ _
    have hM2_le_S : M2 ≤ w_opt * S := by
      have h1 : w_opt⁻¹ * M2 ≤ S := le_max_right M1 (w_opt⁻¹ * M2)
      calc
        M2 = w_opt * (w_opt⁻¹ * M2) := by field_simp [hw_pos.ne']
        _ ≤ w_opt * S := mul_le_mul_of_nonneg_left h1 hw_pos.le
    have hSp : 0 < S := by
      fin_cases l
      · exact absurd rfl hl0
      · exact lt_of_lt_of_le (hM1_pos hAl) hM1_le_S
      · have h2 : 0 < w_opt⁻¹ * M2 := mul_pos (inv_pos.mpr hw_pos) (hM2_pos hAl)
        exact lt_of_lt_of_le h2 (le_max_right _ _)
    let M : Fin 3 → ℝ := ![0, M1, M2]
    have hM0 : ∀ j : Fin 3, j ≠ 0 → 0 ≤ M j := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact norm_nonneg _
      · exact norm_nonneg _
    have hM_bd : ∀ j : Fin 3, j ≠ 0 →
        ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
          ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j := by
      intro j hj w hw
      fin_cases j
      · exact absurd rfl hj
      · simpa [M] using hM1_bd w hw
      · simpa [M] using hM2_bd w hw
    have hΦ_dc_sum : ∀ j : Fin 3, j ≠ 0 →
        DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((∑ c, m c : ℕ) : ℝ))) := by
      simpa only [← hM] using hΦ_dc'
    have hcong_sum : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin 3, (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin 3, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
      simpa only [← hM] using hcong
    have herase2 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    set Mtot : ℕ := ∑ c, m c
    have hMpos : (0 : ℝ) < (Mtot : ℝ) := by
      have : 1 ≤ Mtot := by rw [← hM]; omega
      positivity
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ)
    set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    set x2 : ℝ := (m 2 : ℝ) / (Mtot : ℝ)
    have hx0 : 0 ≤ x0 := by positivity
    have hx1 : 0 ≤ x1 := by positivity
    have hx2 : 0 ≤ x2 := by positivity
    have hx21 : x2 ≤ x1 := div_le_div_of_nonneg_right (by exact_mod_cast hm21) hMpos.le
    have hx10 : x1 ≤ x0 := div_le_div_of_nonneg_right (by exact_mod_cast hm10) hMpos.le
    have hx_sum : x0 + x1 + x2 = 1 := by
      dsimp only [x0, x1, x2]
      rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
        show m 0 + m 1 + m 2 = Mtot by simp [Mtot, Fin.sum_univ_three, add_assoc]]
      exact div_self hMpos.ne'
    have hx1_le : x1 ≤ 1 / 2 := by linarith only [hx2, hx10, hx_sum]
    have hx2_le : x2 ≤ 1 / 3 := by linarith only [hx21, hx10, hx_sum]
    have hx1_02 : x1 * (x0 + x2) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (x1 - (x0 + x2)), hx_sum]
    have hx10_prod : x1 * x0 ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (x1 - x0), hx0, hx1, hx2, hx_sum]
    have hx20_prod : x2 * x0 ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (x2 - x0), hx0, hx1, hx2, hx_sum]
    have hx2_01 : x2 * (x0 / 4 + x1) ≤ 1 / 4 := by
      have h1 : x2 * (x0 + x1) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (x2 - (x0 + x1)), hx_sum]
      nlinarith only [h1, hx0, hx2]
    have h10 : |((1 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 1 := by norm_num
    have h12 : |((1 : Fin 3) : ℝ) - ((2 : Fin 3) : ℝ)| = 1 := by norm_num
    have h20 : |((2 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 2 := by norm_num
    have h21 : |((2 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ)| = 1 := by norm_num
    rcases le_total (w_opt⁻¹ * M2) M1 with hS1 | hS2
    · have hSM1 : S = M1 := max_eq_left hS1
      have hmcb := master_contour_weighted_bound_gen m hm hr1 hr1_lb hr10 A B hA hB hA0 Φ hΦ0
        hδ hΦ_dc_sum hΦ_bd' hcong_sum M hM0 hM_bd (by decide : (1 : Fin 3) ≠ 0) hw1_sph
      have hLHS : ‖(B 1).eval w1 / (hermiteM m 1 1).eval w1‖ = ‖μ‖ * S := by
        rw [hSM1, hBw 1 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
      rw [herase2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hmcb
      have hF11 : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a =
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x1 * (x0 + x2)) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte, if_neg (by decide : (1 : Fin 3) ≠ 0),
          if_neg (by decide : (1 : Fin 3) ≠ 2), if_neg (by decide : (0 : Fin 3) ≠ 1),
          if_neg (by decide : (2 : Fin 3) ≠ 1)]
        rw [h10, h12]
        dsimp only [x0, x1, x2]
        ring
      have hF21 : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a =
          (hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * x1 +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (x1 * x0) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 1)]
        rw [h20, h21, h10, h12]
        dsimp only [x0, x1]
        ring
      have hF11_le : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a ≤
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ) := by
        rw [hF11]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx1_02 hc12_nn)
      have hF21_le : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a ≤
          (hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ) := by
        rw [hF21]
        exact add_le_add (mul_le_mul_of_nonneg_left hx1_le hc1_c2_sum)
          (mul_le_mul_of_nonneg_left hx10_prod (by positivity))
      have hF21_0 : 0 ≤ ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (hpF1BoundGen_nonneg hr0 _ _ _) (hpF2BoundGen_nonneg hr1 hr1_lb _ _ _)
      have hM_val1 : M 1 = S := by simp [M, hSM1]
      have hM_val2 : M 2 = M2 := by simp [M]
      rw [hLHS, hM_val1, hM_val2] at hmcb
      have hbr : S + (r1 / (r0 - r1)) *
          (S * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a +
            M2 * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a) ≤ K_op * S := by
        calc
          S + (r1 / (r0 - r1)) *
              (S * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a +
                M2 * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a)
            ≤ S + (r1 / (r0 - r1)) *
                (S * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
                  (w_opt * S) * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
                    (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ))) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hF11_le hSp.le)
                (mul_le_mul hM2_le_S hF21_le hF21_0 (by positivity))) hr_nn)
          _ = (1 + (r1 / (r0 - r1)) *
              ((hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
                w_opt * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
                  (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)))) * S := by ring
          _ ≤ K_op * S := mul_le_mul_of_nonneg_right hK1 hSp.le
      have hle_mul : ‖μ‖ * S ≤ (K_op * δ) * S := by
        calc
          ‖μ‖ * S ≤ δ * (S + (r1 / (r0 - r1)) * _) := hmcb
          _ ≤ δ * (K_op * S) := mul_le_mul_of_nonneg_left hbr hδ
          _ = (K_op * δ) * S := by ring
      exact le_of_mul_le_mul_right hle_mul hSp
    · have hSM2 : S = w_opt⁻¹ * M2 := max_eq_right hS2
      have hM2_eq : M2 = w_opt * S := by
        rw [hSM2]
        field_simp [hw_pos.ne']
      have hmcb := master_contour_weighted_bound_gen m hm hr1 hr1_lb hr10 A B hA hB hA0 Φ hΦ0
        hδ hΦ_dc_sum hΦ_bd' hcong_sum M hM0 hM_bd (by decide : (2 : Fin 3) ≠ 0) hw2_sph
      have hLHS : ‖(B 2).eval w2 / (hermiteM m 2 2).eval w2‖ = w_opt * (‖μ‖ * S) := by
        rw [hBw 2 (by decide), Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul]
        change ‖μ‖ * M2 = w_opt * (‖μ‖ * S)
        rw [hM2_eq]; ring
      rw [herase2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hmcb
      have hF12 : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a =
          (hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * x2 +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (x2 * x0) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_neg (by decide : (0 : Fin 3) ≠ 2)]
        rw [h10, h12, h20, h21]
        dsimp only [x0, x2]
        ring
      have hF22 : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a =
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x2 * (x0 / 4 + x1)) := by
        rw [Fin.sum_univ_three]
        simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 2)]
        rw [h20, h21]
        dsimp only [x0, x1, x2]
        ring
      have hF12_le : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a ≤
          (hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ) := by
        rw [hF12]
        exact add_le_add (mul_le_mul_of_nonneg_left hx2_le hU_c2_c1)
          (mul_le_mul_of_nonneg_left hx20_prod (by positivity))
      have hF22_le : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a ≤
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ) := by
        rw [hF22]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx2_01 hc12_nn)
      have hF12_0 : 0 ≤ ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a :=
        Finset.sum_nonneg fun a _ =>
          mul_nonneg (hpF1BoundGen_nonneg hr0 _ _ _) (hpF2BoundGen_nonneg hr1 hr1_lb _ _ _)
      have hM_val1 : M 1 = M1 := by simp [M]
      have hM_val2 : M 2 = w_opt * S := by simp [M, hM2_eq]
      rw [hLHS, hM_val1, hM_val2] at hmcb
      have hbr : w_opt * S + (r1 / (r0 - r1)) *
          (M1 * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a +
            (w_opt * S) * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a) ≤
          w_opt * (K_op * S) := by
        calc
          w_opt * S + (r1 / (r0 - r1)) *
              (M1 * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a +
                (w_opt * S) * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a)
            ≤ w_opt * S + (r1 / (r0 - r1)) *
                (S * ((hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
                    (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)) +
                  (w_opt * S) * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ))) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul hM1_le_S hF12_le hF12_0 hSp.le)
                (mul_le_mul_of_nonneg_left hF22_le (by positivity))) hr_nn)
          _ = (w_opt + (r1 / (r0 - r1)) *
              (((hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
                  (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)) +
                w_opt * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)))) * S := by ring
          _ ≤ (w_opt * K_op) * S := mul_le_mul_of_nonneg_right hK2 hSp.le
          _ = w_opt * (K_op * S) := by ring
      have hle_mul : w_opt * (‖μ‖ * S) ≤ w_opt * ((K_op * δ) * S) := by
        calc
          w_opt * (‖μ‖ * S) ≤ δ * (w_opt * S + (r1 / (r0 - r1)) * _) := hmcb
          _ ≤ δ * (w_opt * (K_op * S)) := mul_le_mul_of_nonneg_left hbr hδ
          _ = w_opt * ((K_op * δ) * S) := by ring
      have hle_S : ‖μ‖ * S ≤ (K_op * δ) * S := le_of_mul_le_mul_left hle_mul hw_pos
      exact le_of_mul_le_mul_right hle_S hSp
  have hgen := general_wronskian_stability_gen m hm hM (hpIndexEquiv2 m0 m1 m2)
    (hpSystem2 m0 m1 m2 (fun z => Complex.exp z * (1 + Φ1 z))
      (fun z => Complex.exp (2 * z) * (1 + Φ2 z)))
    (hpSystem2 m0 m1 m2 Complex.exp (fun z => Complex.exp (2 * z)))
    Φ hΦ0 r0 hr0p δ hδ K_op hK_nn hf_exp hf_pert hΦ_dc' hKop
  simpa only [herase] using hgen

/-- Parameterized Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 1`
(`DiffContOnCl` version on `ball 0 (r0 * (m0 + m1))`). -/
theorem wronskian_stability_dn1_diffContOnCl_gen {m0 m1 : ℕ} (hm1 : 1 ≤ m1) (hm10 : m1 ≤ m0)
    (r1 r0 K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (hK1 : 1 + (r1 / (r0 - r1)) * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) ≤
      K_op)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 (r0 * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1)
        (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
      complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
      (1 + K_op * δ) ^ m1 - 1 :=
  (hp_stability_core_dn1_gen (hm1.trans hm10) hm1 r1 r0 K_op hr1 hr1_lb hr10 hK1
    Φ1 hδ hΦ1_dc hΦ1_bd).2

/-- Parameterized Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 1`
(`DifferentiableOn` version on `closedBall 0 (r0 * (m0 + m1))`). -/
theorem wronskian_stability_dn1_gen {m0 m1 : ℕ} (hm1 : 1 ≤ m1) (hm10 : m1 ≤ m0)
    (r1 r0 K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (hK1 : 1 + (r1 / (r0 - r1)) * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) ≤
      K_op)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1 : DifferentiableOn ℂ Φ1 (closedBall 0 (r0 * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ closedBall (0 : ℂ) (r0 * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1)
        (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
      complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
      (1 + K_op * δ) ^ m1 - 1 := by
  have hr0p : 0 < r0 := by linarith
  have hρ0 : r0 * ((m0 + m1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine wronskian_stability_dn1_diffContOnCl_gen hm1 hm10 r1 r0 K_op hr1 hr1_lb hr10 hK1 Φ1 hδ
    ⟨hΦ1.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ1.continuousOn⟩ ?_
  exact fun z hz => hΦ1_bd z (sphere_subset_closedBall hz)

/-- Parameterized Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 2`
(`DiffContOnCl` version on `ball 0 (r0 * (m0 + m1 + m2))`). -/
theorem wronskian_stability_dn2_diffContOnCl_gen {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0)
    (r1 r0 w_opt K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    (hr10 : r1 < r0) (hw_pos : 0 < w_opt)
    (hK1 : 1 + (r1 / (r0 - r1)) *
      ((hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
        w_opt * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ))) ≤ K_op)
    (hK2 : w_opt + (r1 / (r0 - r1)) *
      (((hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)) +
        w_opt * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ))) ≤ w_opt * K_op)
    (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2_dc : DiffContOnCl ℂ Φ2 (ball 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
          (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
      complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
      (1 + K_op * δ) ^ (m1 + m2) - 1 :=
  (hp_stability_core_dn2_gen hm2 hm21 hm10 r1 r0 w_opt K_op hr1 hr1_lb hr10 hw_pos hK1 hK2
    Φ1 Φ2 hδ hΦ1_dc hΦ2_dc hΦ1_bd hΦ2_bd).2

/-- Parameterized Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 2`
(`DifferentiableOn` version on `closedBall 0 (r0 * (m0 + m1 + m2))`). -/
theorem wronskian_stability_dn2_gen {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0)
    (r1 r0 w_opt K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    (hr10 : r1 < r0) (hw_pos : 0 < w_opt)
    (hK1 : 1 + (r1 / (r0 - r1)) *
      ((hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) +
        w_opt * ((hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * (1 / 2 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ))) ≤ K_op)
    (hK2 : w_opt + (r1 / (r0 - r1)) *
      (((hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * (1 / 3 : ℝ) +
          (hpOffdiagC r0 * hpRatioC r1 / 2) * (1 / 4 : ℝ)) +
        w_opt * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ))) ≤ w_opt * K_op)
    (Φ1 Φ2 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1 : DifferentiableOn ℂ Φ1 (closedBall 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ2 : DifferentiableOn ℂ Φ2 (closedBall 0 (r0 * ((m0 + m1 + m2 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ closedBall (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ)
    (hΦ2_bd : ∀ z ∈ closedBall (0 : ℂ) (r0 * ((m0 + m1 + m2 : ℕ) : ℝ)), ‖Φ2 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 (fun w => Complex.exp w * (1 + Φ1 w))
          (fun w => Complex.exp (2 * w) * (1 + Φ2 w))) 0 /
      complexWronskian (m0 + m1 + m2)
        (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 - 1‖ ≤
      (1 + K_op * δ) ^ (m1 + m2) - 1 := by
  have hr0p : 0 < r0 := by linarith
  have hρ0 : r0 * ((m0 + m1 + m2 : ℕ) : ℝ) ≠ 0 := by positivity
  refine wronskian_stability_dn2_diffContOnCl_gen hm2 hm21 hm10 r1 r0 w_opt K_op hr1 hr1_lb hr10
    hw_pos hK1 hK2 Φ1 Φ2 hδ
    ⟨hΦ1.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ1.continuousOn⟩
    ⟨hΦ2.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ0).symm ▸ hΦ2.continuousOn⟩
    (fun z hz => hΦ1_bd z (sphere_subset_closedBall hz))
    (fun z hz => hΦ2_bd z (sphere_subset_closedBall hz))

end SingmastersConjecture.Outer.SqrtLogBound
