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
dual polynomial matrix `N(z)` purely algebraically over `ℂ[X]`, proves the Master Contour
Identity, the repaired finite-difference Laurent coefficient bounds, the zero-free exterior and
ratio bounds, and the Exterior-MMP Wronskian stability theorems for both `d_n = 2`
(`wronskian_stability_dn2`, `wronskian_stability_dn2_gen`) and `d_n = 1`
(`wronskian_stability_dn1`, `wronskian_stability_dn1_gen`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Topology
open scoped BigOperators Matrix Polynomial Real
open Polynomial (C X)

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

private noncomputable def hermiteInvSer (δ : ℂ) (m N : ℕ) : ℂ[X] :=
  ∑ r ∈ Finset.range N, C ((-1 : ℂ) ^ r * (((m - 1 + r).choose r : ℕ) : ℂ) * δ⁻¹ ^ (m + r)) * X ^ r

private noncomputable def hermiteSeries {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) : ℂ[X] :=
  ∏ c ∈ Finset.univ.erase b, hermiteInvSer ((b : ℂ) - (c : ℂ)) (n c) (n b)

private noncomputable def hermiteQ {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) : ℂ[X] :=
  ∑ k ∈ Finset.range (n b),
    C ((hermiteSeries n b).coeff (n b - 1 - k) / (k.factorial : ℂ)) * X ^ k

private noncomputable def hermiteM {d : ℕ} (m : Fin (d + 1) → ℕ) (a j : Fin (d + 1)) : ℂ[X] :=
  hermiteQ (fun c => m c + if c = a then 1 else 0) j

private noncomputable def piPoly {d : ℕ} (m : Fin (d + 1) → ℕ) (a : Fin (d + 1)) : ℂ[X] :=
  ∏ c : Fin (d + 1), (X - C (c : ℂ)) ^ (m c - if c = a then 1 else 0)

private noncomputable def mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) : ℂ[X] :=
  let Mtot : ℕ := ∑ c, m c
  C (m a : ℂ) * ∑ r ∈ Finset.range Mtot,
    C ((r.factorial : ℂ) * ((piPoly m a).comp (X + C (j : ℂ))).coeff r) * X ^ (Mtot - 1 - r)

private noncomputable def expTrunc (M j : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range M, C ((j : ℂ) ^ k / (k.factorial : ℂ)) * X ^ k

private lemma fin_coe_sub_ne_zero {d : ℕ} {a b : Fin (d + 1)} (h : a ≠ b) :
    (a : ℂ) - (b : ℂ) ≠ 0 :=
  sub_ne_zero.mpr fun heq => h (Fin.ext (Nat.cast_injective heq))

private lemma fin_le_sum {d : ℕ} (m : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : m j ≤ ∑ c, m c :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

private lemma fin_sum_pos {d : ℕ} {m : Fin (d + 1) → ℕ} (hm : ∀ c, 1 ≤ m c) : 1 ≤ ∑ c, m c :=
  (hm 0).trans (fin_le_sum m 0)

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (f : ℕ → R) (r : ℕ) :
    (∑ k ∈ Finset.range N, C (f k) * X ^ k).coeff r = if r < N then f r else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp

private lemma coeff_mul_congr_ring {R : Type*} [CommSemiring R] {N : ℕ} {f₁ f₂ g₁ g₂ : R[X]}
    (hf : ∀ r < N, f₁.coeff r = f₂.coeff r) (hg : ∀ r < N, g₁.coeff r = g₂.coeff r)
    {r : ℕ} (hr : r < N) : (f₁ * g₁).coeff r = (f₂ * g₂).coeff r := by
  simp only [Polynomial.coeff_mul]
  exact Finset.sum_congr rfl fun ij hij => by
    have := Finset.mem_antidiagonal.mp hij; rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private lemma coeff_pow_congr_ring {R : Type*} [CommSemiring R] {N : ℕ} {f₁ f₂ : R[X]}
    (hf : ∀ r < N, f₁.coeff r = f₂.coeff r) (n : ℕ) {r : ℕ} (hr : r < N) :
    (f₁ ^ n).coeff r = (f₂ ^ n).coeff r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact coeff_mul_congr_ring (fun _ hs => ih hs) hf hr

private lemma coeff_prod_congr_ring {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι) (N : ℕ)
    (f₁ f₂ : ι → R[X]) (hf : ∀ c ∈ s, ∀ r < N, (f₁ c).coeff r = (f₂ c).coeff r) :
    ∀ r < N, (∏ c ∈ s, f₁ c).coeff r = (∏ c ∈ s, f₂ c).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro r hr; rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_congr_ring (hf a (Finset.mem_insert_self a s))
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc)) hr

private lemma coeff_hermiteInvSer {δ : ℂ} {m N r : ℕ} (hr : r < N) :
    (hermiteInvSer δ m N).coeff r =
      (-1 : ℂ) ^ r * (((m - 1 + r).choose r : ℕ) : ℂ) * δ⁻¹ ^ (m + r) := by
  rw [hermiteInvSer, coeff_sum_C_mul_X_pow, if_pos hr]

private lemma coeff_hermiteInvSer_mul_pow {δ : ℂ} (hδ : δ ≠ 0) {m N : ℕ} (hm : 1 ≤ m) :
    ∀ {r : ℕ}, r < N → (hermiteInvSer δ m N * (C δ + X) ^ m).coeff r = if r = 0 then 1 else 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro r hr; rw [pow_one, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
    rcases r with _ | r
    · rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_hermiteInvSer hr]; simp [hδ]
    · rw [Polynomial.coeff_mul_X, coeff_hermiteInvSer hr,
        coeff_hermiteInvSer (Nat.lt_of_succ_lt hr), if_neg (by omega)]
      simp only [Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
        show 1 + (r + 1) = (1 + r) + 1 by omega, pow_succ]
      rw [show (-1 : ℂ) ^ r * -1 * (δ⁻¹ ^ (1 + r) * δ⁻¹) * δ =
        -((-1 : ℂ) ^ r * δ⁻¹ ^ (1 + r) * (δ⁻¹ * δ)) by ring, inv_mul_cancel₀ hδ]; ring
  | succ m hm ih =>
    intro r hr
    have hstep : ∀ s < N, (hermiteInvSer δ (m + 1) N * (C δ + X)).coeff s =
        (hermiteInvSer δ m N).coeff s := fun s hs => by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      rcases s with _ | s
      · rw [Polynomial.coeff_mul_X_zero, add_zero, coeff_hermiteInvSer hs, coeff_hermiteInvSer hs]
        simp [pow_succ, hδ]
      · rw [Polynomial.coeff_mul_X, coeff_hermiteInvSer hs,
          coeff_hermiteInvSer (Nat.lt_of_succ_lt hs), coeff_hermiteInvSer hs]
        have hch : ((m + s + 1).choose (s + 1) : ℂ) =
            ((m - 1 + (s + 1)).choose (s + 1) : ℕ) + ((m + s).choose s : ℕ) := by
          rw [show m - 1 + (s + 1) = m + s by omega]; norm_cast
          rw [Nat.choose_succ_succ', add_comm]
        have hpow : δ⁻¹ ^ (m + 1 + (s + 1)) * δ = δ⁻¹ ^ (m + (s + 1)) := by
          rw [show m + 1 + (s + 1) = (m + (s + 1)) + 1 by omega, pow_succ, mul_assoc,
            inv_mul_cancel₀ hδ, mul_one]
        rw [show m + 1 - 1 + (s + 1) = m + s + 1 by omega, show m + 1 - 1 + s = m + s by omega,
          show m + 1 + s = m + (s + 1) by omega,
          mul_assoc ((-1 : ℂ) ^ (s + 1) * ↑((m + s + 1).choose (s + 1))), hpow, hch, pow_succ]
        ring
    rw [pow_succ', ← mul_assoc, coeff_mul_congr_ring hstep (fun _ _ => rfl) hr, ih hr]

private lemma coeff_hermiteSeries_mul_prod {d : ℕ} {n : Fin (d + 1) → ℕ} (hn : ∀ c, 1 ≤ n c)
    (b : Fin (d + 1)) {r : ℕ} (hr : r < n b) :
    (hermiteSeries n b *
      ∏ c ∈ Finset.univ.erase b, (C ((b : ℂ) - (c : ℂ)) + X) ^ n c).coeff r =
      if r = 0 then 1 else 0 := by
  rw [hermiteSeries, ← Finset.prod_mul_distrib]
  refine (coeff_prod_congr_ring _ (n b) _ (fun _ => 1) (fun c hc s hs => ?_) r hr).trans ?_
  · rw [coeff_hermiteInvSer_mul_pow (fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm)
      (hn c) hs]
    rcases s with _ | s <;> simp [Polynomial.coeff_one]
  · rw [Finset.prod_const_one]; rcases r with _ | r <;> simp [Polynomial.coeff_one]

private lemma coeff_hermiteQ {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) {k : ℕ}
    (hk : k < n b) :
    (hermiteQ n b).coeff k = (hermiteSeries n b).coeff (n b - 1 - k) / (k.factorial : ℂ) := by
  rw [hermiteQ, coeff_sum_C_mul_X_pow, if_pos hk]

private lemma coeff_hermiteQ_ge {d : ℕ} (n : Fin (d + 1) → ℕ) (b : Fin (d + 1)) {k : ℕ}
    (hk : n b ≤ k) : (hermiteQ n b).coeff k = 0 := by
  rw [hermiteQ, coeff_sum_C_mul_X_pow, if_neg (by omega)]

private lemma coeff_expTrunc {M j k : ℕ} (hk : k < M) :
    (expTrunc M j).coeff k = (j : ℂ) ^ k / (k.factorial : ℂ) := by
  rw [expTrunc, coeff_sum_C_mul_X_pow, if_pos hk]

private lemma coeff_comp_X_sub_C_lead (A : ℂ[X]) (b : ℂ) {m : ℕ} (hm : A.natDegree ≤ m) :
    (A.comp (X - C b)).coeff m = A.coeff m := by
  conv_lhs => rw [A.as_sum_range' (m + 1) (Nat.lt_succ_of_le hm)]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    sub_eq_add_neg, ← map_neg, Polynomial.coeff_X_add_C_pow]
  rw [Finset.sum_eq_single m (fun r hr hne => by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hr; omega)]; simp)
    (by simp)]
  simp

private lemma coeff_mul_top {f g : ℂ[X]} {p q : ℕ} (hf : f.natDegree ≤ p) (hg : g.natDegree ≤ q) :
    (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (p, q)]
  · intro ij hij hne; have := Finset.mem_antidiagonal.mp hij
    by_cases h1 : p < ij.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul]
    · have h2 : q < ij.2 := by by_contra; exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero]
  · simp

private lemma hermiteQ_expTrunc_sum_coeff {d : ℕ} (n : Fin (d + 1) → ℕ) (hn : ∀ c, 1 ≤ n c)
    {k : ℕ} (hk : k < ∑ c, n c) :
    (∑ b : Fin (d + 1), hermiteQ n b * expTrunc (∑ c, n c) (b : ℕ)).coeff k =
      if k = (∑ c, n c) - 1 then (((∑ c, n c) - 1).factorial : ℂ)⁻¹ else 0 := by
  set N : ℕ := ∑ c, n c
  set P : ℂ[X] := X ^ k
  let A : Fin (d + 1) → ℂ[X] := fun b =>
    ∑ r ∈ Finset.range (n b), C (((P.comp (X + C (b : ℂ))) * hermiteSeries n b).coeff r) * X ^ r
  let As : Fin (d + 1) → ℂ[X] := fun b => (A b).comp (X - C (b : ℂ))
  let prodOther : Fin (d + 1) → ℂ[X] := fun b =>
    ∏ c ∈ Finset.univ.erase b, (X - C (c : ℂ)) ^ n c
  let H : ℂ[X] := P - ∑ b : Fin (d + 1), As b * prodOther b
  have hNpos : 1 ≤ N := fin_sum_pos hn
  have hmon_lin : ∀ s : Finset (Fin (d + 1)),
      (∏ c ∈ s, (X - C (c : ℂ)) ^ n c).Monic ∧
      (∏ c ∈ s, (X - C (c : ℂ)) ^ n c).natDegree = ∑ c ∈ s, n c := fun s =>
    ⟨Polynomial.monic_prod_of_monic _ _ fun (c : Fin (d + 1)) _ =>
        (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c), by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun (c : Fin (d + 1)) _ =>
        (Polynomial.monic_X_sub_C (c : ℂ)).pow (n c)]
      simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
        Polynomial.natDegree_X_sub_C, mul_one]⟩
  have hA_deg : ∀ b, (A b).natDegree ≤ n b - 1 := fun b =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hr =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hr; omega)
  have hAs_deg : ∀ b, (As b).natDegree ≤ n b - 1 := fun b =>
    Polynomial.natDegree_comp_le.trans
      (by rw [Polynomial.natDegree_X_sub_C, mul_one]; exact hA_deg b)
  have hprod_deg : ∀ b, (prodOther b).natDegree = N - n b := fun b => by
    rw [(hmon_lin _).2]; have := Finset.sum_erase_add Finset.univ n (Finset.mem_univ b); omega
  have hdvd : ∀ b : Fin (d + 1), (X - C (b : ℂ)) ^ n b ∣ H := fun b => by
    suffices X ^ n b ∣ H.comp (X + C (b : ℂ)) by
      rcases this with ⟨q, hq⟩
      refine ⟨q.comp (X - C (b : ℂ)), ?_⟩
      have hq' := congrArg (fun p => p.comp (X - C (b : ℂ))) hq
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.X_pow_comp] at hq'
      exact hq'
    refine Polynomial.X_pow_dvd_iff.mpr fun r hr => ?_
    simp only [H, Polynomial.sub_comp, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by
      rcases (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hb'.symm, Finset.mem_univ b⟩) :
          (X - C (b : ℂ)) ^ n b ∣ prodOther b') with ⟨q, hq⟩
      have hdvd_X : X ^ n b ∣ (prodOther b').comp (X + C (b : ℂ)) :=
        ⟨q.comp (X + C (b : ℂ)), by
          dsimp only [prodOther]
          rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]⟩
      exact (Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdvd_X _)) r hr) (by simp)]
    have hAsb : (As b).comp (X + C (b : ℂ)) = A b := by simp [As, Polynomial.comp_assoc]
    have hprodb : (prodOther b).comp (X + C (b : ℂ)) =
        ∏ c ∈ Finset.univ.erase b, (C ((b : ℂ) - (c : ℂ)) + X) ^ n c := by
      simp only [prodOther, Polynomial.prod_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      exact Finset.prod_congr rfl fun _ _ => by simp only [sub_eq_add_neg, map_add, map_neg]; ring
    have hA_eq : ∀ s < n b, (A b).coeff s =
        ((P.comp (X + C (b : ℂ))) * hermiteSeries n b).coeff s := fun s hs => by
      dsimp only [A]; rw [coeff_sum_C_mul_X_pow, if_pos hs]
    have h1_eq : ∀ s < n b, (hermiteSeries n b * ∏ c ∈ Finset.univ.erase b,
        (C ((b : ℂ) - (c : ℂ)) + X) ^ n c).coeff s = (1 : ℂ[X]).coeff s := fun s hs => by
      rw [coeff_hermiteSeries_mul_prod hn b hs]; rcases s with _ | s <;> simp [Polynomial.coeff_one]
    rw [hAsb, hprodb, coeff_mul_congr_ring hA_eq (fun _ _ => rfl) hr, mul_assoc,
      coeff_mul_congr_ring (fun _ _ => rfl) h1_eq hr, mul_one, sub_self]
  have hDdvdH : (∏ c : Fin (d + 1), (X - C (c : ℂ)) ^ n c) ∣ H :=
    Finset.prod_dvd_of_coprime (fun x _ y _ hxy => IsCoprime.pow ⟨C ((y : ℂ) - (x : ℂ))⁻¹,
      -C ((y : ℂ) - (x : ℂ))⁻¹, by
        rw [show C ((y : ℂ) - (x : ℂ))⁻¹ * (X - C (x : ℂ)) +
            -C ((y : ℂ) - (x : ℂ))⁻¹ * (X - C (y : ℂ)) =
            C (((y : ℂ) - (x : ℂ))⁻¹ * ((y : ℂ) - (x : ℂ))) by simp only [map_mul, map_sub]; ring,
          inv_mul_cancel₀ (fin_coe_sub_ne_zero hxy.symm), Polynomial.C_1]⟩) fun b _ => hdvd b
  have hHdeg : H.natDegree < N := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (by simpa [P] using hk) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hNpos, fun b _ => Polynomial.natDegree_mul_le.trans_lt (by
      have := hn b; have := hAs_deg b; have := hprod_deg b; have := fin_le_sum n b; omega)⟩
  have hP_eq : P = ∑ b : Fin (d + 1), As b * prodOther b := sub_eq_zero.mp (by
    by_contra hne
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hDdvdH hne) ((hmon_lin _).2 ▸ hHdeg))
  have hP_coeff : P.coeff (N - 1) = ∑ b : Fin (d + 1),
      ((P.comp (X + C (b : ℂ))) * hermiteSeries n b).coeff (n b - 1) := by
    conv_lhs => rw [hP_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hn b; have := fin_le_sum n b
    rw [show N - 1 = (n b - 1) + (N - n b) by omega, coeff_mul_top (hAs_deg b) (hprod_deg b).le,
      ← hprod_deg b, Polynomial.coeff_natDegree, (hmon_lin _).1.leadingCoeff, mul_one,
      coeff_comp_X_sub_C_lead _ _ (hA_deg b), coeff_sum_C_mul_X_pow, if_pos (by omega)]
  have hLHS : (∑ b : Fin (d + 1), hermiteQ n b * expTrunc N (b : ℕ)).coeff k =
      ((k.factorial : ℂ)⁻¹) * P.coeff (N - 1) := by
    rw [hP_coeff, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hPk : P.comp (X + C (b : ℂ)) = ∑ i ∈ Finset.range (k + 1),
        C (((k.choose i : ℕ) : ℂ) * (b : ℂ) ^ (k - i)) * X ^ i := by
      simp only [P, Polynomial.X_pow_comp, add_pow]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [map_mul, map_pow, Polynomial.C_eq_natCast]; ring
    rw [hPk, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_expTrunc (lt_of_le_of_lt (Nat.sub_le k i) hk)]
    by_cases hin : i < n b
    · rw [coeff_hermiteQ n b hin, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        if_pos (by omega)]
      have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
          (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
      rw [← hch]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i)),
        Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne']
    · have := hn b
      rw [coeff_hermiteQ_ge n b (not_lt.mp hin), zero_mul, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero, mul_zero]
  rw [hLHS]; simp only [P, Polynomial.coeff_X_pow]
  split_ifs with h1 h2
  · subst h2; simp
  · omega
  · omega
  · ring

private lemma natDegree_piPoly {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a : Fin (d + 1)) : (piPoly m a).natDegree = (∑ c, m c) - 1 := by
  rw [piPoly, Polynomial.natDegree_prod_of_monic _ _ fun (c : Fin (d + 1)) _ =>
    (Polynomial.monic_X_sub_C (c : ℂ)).pow _]
  simp only [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C _),
    Polynomial.natDegree_X_sub_C, mul_one]
  have ha := hm a
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1))) m (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin (d + 1)))
    (fun c => m c - if c = a then 1 else 0) (Finset.mem_univ a)
  have heq : ∑ c ∈ Finset.univ.erase a, (m c - if c = a then 1 else 0) =
      ∑ c ∈ Finset.univ.erase a, m c :=
    Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
  simp only [↓reduceIte] at h2; omega

private lemma coeff_mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (j a : Fin (d + 1)) {r : ℕ}
    (hr : r < ∑ c, m c) :
    (mahlerN m j a).coeff r = (m a : ℂ) * (((∑ c, m c) - 1 - r).factorial : ℂ) *
      ((piPoly m a).comp (X + C (j : ℂ))).coeff ((∑ c, m c) - 1 - r) := by
  set Mtot : ℕ := ∑ c, m c
  simp only [mahlerN, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Mtot - 1 - r) (fun b hb hne => if_neg (by
      have := Finset.mem_range.mp hb; omega))
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos (by omega), mul_assoc]

private lemma mahlerN_natDegree_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j a : Fin (d + 1)) :
    (mahlerN m j a).natDegree ≤ if j = a then (∑ c, m c) - m j else (∑ c, m c) - m j - 1 := by
  let Mtot : ℕ := ∑ c, m c
  let k : ℕ := m j - if j = a then 1 else 0
  have hmle := fin_le_sum m j; have hmj := hm j
  have hk_dvd : X ^ k ∣ (piPoly m a).comp (X + C (j : ℂ)) := by
    rcases (Finset.dvd_prod_of_mem _ (Finset.mem_univ j) : (X - C (j : ℂ)) ^ k ∣ piPoly m a) with
      ⟨q, hq⟩
    exact ⟨q.comp (X + C (j : ℂ)), by
      rw [piPoly, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
  by_cases hM : Mtot ≤ r
  · simp only [mahlerN, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_zero fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega), mul_zero]
  · rw [coeff_mahlerN m j a (not_le.mp hM), (Polynomial.X_pow_dvd_iff.mp hk_dvd) _ (by
      dsimp only [Mtot, k] at hr ⊢
      by_cases hja : j = a <;> simp only [hja, ↓reduceIte] at hr ⊢ <;> omega), mul_zero]

private lemma hermiteM_natDegree_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a j : Fin (d + 1)) : (hermiteM m a j).natDegree ≤ if j = a then m j else m j - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
    coeff_hermiteQ_ge _ j (by
      have := hm j; by_cases hja : j = a <;> simp only [hja, ↓reduceIte] at hk ⊢ <;> omega)

private lemma coeff_mahlerN_diag {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (a : Fin (d + 1)) :
    (mahlerN m a a).coeff ((∑ c, m c) - m a) =
      ((m a).factorial : ℂ) * ∏ c ∈ Finset.univ.erase a, ((a : ℂ) - (c : ℂ)) ^ m c := by
  have hma := hm a; have hle := fin_le_sum m a
  rw [coeff_mahlerN m a a (by omega), show (∑ c, m c) - 1 - ((∑ c, m c) - m a) = m a - 1 by omega]
  have hpi : (piPoly m a).comp (X + C (a : ℂ)) = X ^ (m a - 1) *
      ∏ c ∈ Finset.univ.erase a, (X + C ((a : ℂ) - (c : ℂ))) ^ m c := by
    rw [piPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [if_true, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    congr 1; refine Finset.prod_congr rfl fun c hc => ?_
    rw [if_neg (Finset.ne_of_mem_erase hc), Nat.sub_zero]
    congr 1; simp only [sub_eq_add_neg, map_add, map_neg]; ring
  rw [hpi, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, zero_add]
  exact congrArg (· * _) (by exact_mod_cast Nat.mul_factorial_pred (by omega))

private lemma coeff_hermiteM_diag {d : ℕ} (m : Fin (d + 1) → ℕ) (a : Fin (d + 1)) :
    (hermiteM m a a).coeff (m a) =
      (((m a).factorial : ℂ) * ∏ c ∈ Finset.univ.erase a, ((a : ℂ) - (c : ℂ)) ^ m c)⁻¹ := by
  rw [hermiteM, coeff_hermiteQ _ a (by simp), show (m a + if a = a then 1 else 0) - 1 - m a = 0 by
    simp, hermiteSeries, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have h0 : ∀ c ∈ Finset.univ.erase a,
      (hermiteInvSer ((a : ℂ) - (c : ℂ)) (m c + if c = a then 1 else 0)
        (m a + if a = a then 1 else 0)).eval 0 = (((a : ℂ) - (c : ℂ)) ^ m c)⁻¹ := fun c hc => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_hermiteInvSer (by simp),
      if_neg (Finset.ne_of_mem_erase hc)]; simp [inv_pow]
  rw [Finset.prod_congr rfl h0, Finset.prod_inv_distrib]; ring

private lemma hermiteM_diag_mul_mahlerN_leading {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) :
    (hermiteM m j j * mahlerN m j j).coeff (∑ c, m c) = 1 := by
  have hle := fin_le_sum m j
  rw [← Nat.add_sub_cancel' hle, coeff_mul_top (by simpa using hermiteM_natDegree_le m hm j j)
    (by simpa using mahlerN_natDegree_le m hm j j), coeff_hermiteM_diag, coeff_mahlerN_diag m hm j]
  exact inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _
      (fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm)))

private lemma coeff_mahlerN_cong {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j a : Fin (d + 1)) {r : ℕ} (hr : r < ∑ c, m c) :
    (mahlerN m j a).coeff r = (mahlerN m 0 a * expTrunc (∑ c, m c) (j : ℕ)).coeff r := by
  set Mtot : ℕ := ∑ c, m c
  have hPdeg : (piPoly m a).natDegree < Mtot := by
    rw [natDegree_piPoly m hm a]; have := hm a; have := fin_le_sum m a; omega
  have hcomp : ∀ k < Mtot, ((piPoly m a).comp (X + C (j : ℂ))).coeff k =
      ∑ s ∈ Finset.Ico k Mtot,
        (piPoly m a).coeff s * ((s.choose k : ℕ) : ℂ) * (j : ℂ) ^ (s - k) := by
    intro k hk; conv_lhs => rw [(piPoly m a).as_sum_range' Mtot hPdeg]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_add_C_pow]
    rw [← Finset.sum_range_add_sum_Ico _ hk.le, Finset.sum_eq_zero fun s hs => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs), Nat.cast_zero, mul_zero, mul_zero],
      zero_add]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [coeff_mahlerN m j a hr, hcomp (Mtot - 1 - r) (by omega), Finset.mul_sum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (mahlerN m 0 a).coeff x * (expTrunc Mtot (j : ℕ)).coeff y),
    ← Finset.sum_range_reflect (fun x =>
      (mahlerN m 0 a).coeff x * (expTrunc Mtot (j : ℕ)).coeff (r - x)) (r + 1)]
  set k : ℕ := Mtot - 1 - r
  refine Finset.sum_nbij' (fun s => s - k) (fun u => k + u)
    (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
    (fun u hu => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hu; omega))
    (fun s hs => by have := Finset.mem_Ico.mp hs; omega) (fun u _ => by omega) fun s hs => ?_
  have hsk := Finset.mem_Ico.mp hs; set u := s - k
  rw [show r + 1 - 1 - u = r - u by omega, show r - (r - u) = u by omega,
    coeff_mahlerN m 0 a (by omega), coeff_expTrunc (by omega)]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Polynomial.C_0, add_zero,
    Polynomial.comp_X]
  rw [show Mtot - 1 - (r - u) = s by omega]
  have hch : ((s.choose k : ℕ) : ℂ) * (k.factorial : ℂ) * (u.factorial : ℂ) =
      (s.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsk.1
  rw [← hch]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)]

private lemma hermiteM_mul_mahlerN {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (b a : Fin (d + 1)) :
    ∑ j : Fin (d + 1), hermiteM m b j * mahlerN m j a = if b = a then X ^ (∑ c, m c) else 0 := by
  set Mtot : ℕ := ∑ c, m c
  set S : ℂ[X] := ∑ j : Fin (d + 1), hermiteM m b j * mahlerN m j a
  have hzero_lt : ∀ r < Mtot, S.coeff r = 0 := fun r hr => by
    have hcong : S.coeff r = (mahlerN m 0 a *
        ∑ j : Fin (d + 1), hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)).coeff r := by
      have h1 : S.coeff r =
          (∑ j, hermiteM m b j * (mahlerN m 0 a * expTrunc Mtot (j : ℕ))).coeff r := by
        simp only [S, Polynomial.finsetSum_coeff]
        exact Finset.sum_congr rfl fun j _ =>
          coeff_mul_congr_ring (fun _ _ => rfl) (fun s hs => coeff_mahlerN_cong m hm j a hs) hr
      have h2 : (∑ j, hermiteM m b j * (mahlerN m 0 a * expTrunc Mtot (j : ℕ))) =
          mahlerN m 0 a * ∑ j, hermiteM m b j * expTrunc Mtot (j : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2]
      refine coeff_mul_congr_ring (fun _ _ => rfl) (fun s hs => ?_) hr
      simp only [Polynomial.finsetSum_coeff]
      exact Finset.sum_congr rfl fun j _ => coeff_mul_congr_ring (fun _ _ => rfl)
        (fun t ht => by rw [coeff_expTrunc (by omega), coeff_expTrunc (by omega)])
        (Nat.lt_succ_self s)
    rw [hcong, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have := Finset.mem_antidiagonal.mp hij
    let n : Fin (d + 1) → ℕ := fun c => m c + if c = b then 1 else 0
    have hsum_n : ∑ c, n c = Mtot + 1 := by simp [n, Finset.sum_add_distrib, Mtot]
    have hzero := hermiteQ_expTrunc_sum_coeff n (fun c => by dsimp [n]; have := hm c; omega)
      (k := ij.2) (by omega)
    rw [hsum_n, Nat.add_sub_cancel, if_neg (by omega)] at hzero
    rw [show (∑ j, hermiteM m b j * expTrunc (Mtot + 1) (j : ℕ)).coeff ij.2 = 0 from hzero,
      mul_zero]
  have hterm_deg : ∀ j : Fin (d + 1), (hermiteM m b j * mahlerN m j a).natDegree ≤
      (if j = b then m j else m j - 1) + (if j = a then Mtot - m j else Mtot - m j - 1) := fun j =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hermiteM_natDegree_le m hm b j)
      (mahlerN_natDegree_le m hm j a))
  have hdeg : S.natDegree ≤ Mtot := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => by
    have htd := hterm_deg j; have hmj := hm j; have hjM := fin_le_sum m j
    by_cases hjb : j = b <;> by_cases hja : j = a
    · rw [if_pos hjb, if_pos hja] at htd; omega
    · rw [if_pos hjb, if_neg hja] at htd; omega
    · rw [if_neg hjb, if_pos hja] at htd; omega
    · rw [if_neg hjb, if_neg hja] at htd; omega
  have htop : S.coeff Mtot = if b = a then 1 else 0 := by
    by_cases hba : b = a
    · subst hba; rw [if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single b
        (fun j _ hjb => by
          have htd := hterm_deg j; have hmj := hm j; have hjM := fin_le_sum m j
          rw [if_neg hjb, if_neg hjb] at htd
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)) (by simp)]
      exact hermiteM_diag_mul_mahlerN_leading m hm b
    · rw [if_neg hba, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have htd := hterm_deg j; have hmj := hm j; have hma := hm a; have hjM := fin_le_sum m j
      by_cases hjb : j = b <;> by_cases hja : j = a
      · exact absurd (hjb.symm.trans hja) hba
      · have : m j + m a ≤ Mtot :=
          Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ a) hja
        rw [if_pos hjb, if_neg hja] at htd; omega
      · rw [if_neg hjb, if_pos hja] at htd; omega
      · rw [if_neg hjb, if_neg hja] at htd; omega
  ext r; rcases lt_trichotomy r Mtot with hlt | rfl | hgt
  · rw [hzero_lt r hlt]; split_ifs <;> simp [Polynomial.coeff_X_pow, hlt.ne]
  · rw [htop]; split_ifs <;> simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)]
    split_ifs <;> simp [Polynomial.coeff_X_pow, hgt.ne']

private lemma mahlerN_mul_hermiteM {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (j l : Fin (d + 1)) :
    ∑ a : Fin (d + 1), mahlerN m j a * hermiteM m a l = if j = l then X ^ (∑ c, m c) else 0 := by
  set Mtot : ℕ := ∑ c, m c
  have heval : ∀ z : ℂ, z ≠ 0 → (∑ a, mahlerN m j a * hermiteM m a l).eval z =
      (if j = l then X ^ Mtot else (0 : ℂ[X])).eval z := fun z hz => by
    have hzM : z ^ Mtot ≠ 0 := pow_ne_zero Mtot hz
    let Mz : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun b k => (hermiteM m b k).eval z
    let Nz : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      fun k a => (z ^ Mtot)⁻¹ * (mahlerN m k a).eval z
    have hMN : Mz * Nz = 1 := by
      ext b a
      have h := congrArg (Polynomial.eval z) (hermiteM_mul_mahlerN m hm b a)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      calc ∑ k, Mz b k * Nz k a
          = (z ^ Mtot)⁻¹ * ∑ k, (hermiteM m b k).eval z * (mahlerN m k a).eval z := by
            dsimp only [Mz, Nz]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = if b = a then 1 else 0 := by
            rw [h]; split_ifs
            · simpa [Mtot] using inv_mul_cancel₀ hzM
            · simp
    have hdet := Matrix.isUnit_det_of_right_inverse hMN
    have hNM : Nz * Mz = 1 := by
      rw [show Nz = Mz⁻¹ by
        rw [← Matrix.one_mul Nz, ← Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc, hMN,
          Matrix.mul_one], Matrix.nonsing_inv_mul _ hdet]
    have hjl : (z ^ Mtot)⁻¹ * ∑ a, (mahlerN m j a).eval z * (hermiteM m a l).eval z =
        if j = l then 1 else 0 := by
      have h := congrFun (congrFun hNM j) l
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [Finset.mul_sum]; simpa only [Mz, Nz, mul_assoc] using h
    have hmul := congrArg (z ^ Mtot * ·) hjl
    simp only [← mul_assoc, mul_inv_cancel₀ hzM, one_mul] at hmul
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]; rw [hmul]; split_ifs <;> simp
  exact Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz =>
      heval z (by simpa using hz.2))

/-! ## Section 3: Analytic Taylor Helpers and Master Contour Identity (`Theorem A.2`) -/

private lemma contDiffAt_poly_eval (p : ℂ[X]) (n : WithTop ℕ∞) (z : ℂ) :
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

private lemma iteratedDeriv_eval_polynomial (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => p.eval z) 0 = (k.factorial : ℂ) * p.coeff k := by
  have heval : (fun z : ℂ => p.eval z) =
      fun z : ℂ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    ext z; conv_lhs => rw [p.as_sum_range]
    simp [Polynomial.eval_finsetSum]
  rw [heval, iteratedDeriv_fun_sum fun i _ => contDiffAt_const.mul (contDiffAt_id.pow i)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k (fun _ _ hne => by simp [hne.symm])
      (fun h => absurd (Finset.mem_range.mpr hk) h)]; simp [mul_comm]
  · rw [Finset.sum_eq_zero fun i hi => by
        simp [show k ≠ i by have := Finset.mem_range.mp hi; omega],
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma iteratedDeriv_cexp_nat_mul (j k : ℕ) :
    iteratedDeriv k (fun z : ℂ => Complex.exp ((j : ℂ) * z)) 0 = (j : ℂ) ^ k := by
  have hexp : ∀ n z, iteratedDeriv n Complex.exp z = Complex.exp z := fun n => by
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [iteratedDeriv_succ', Complex.deriv_exp, ih]
  rw [congrFun (iteratedDeriv_comp_const_mul (n := k) Complex.differentiable_exp.contDiff
    (j : ℂ)) 0, hexp, mul_zero, Complex.exp_zero, mul_one]

private lemma iteratedDeriv_polynomial_mul_cexp (P : ℂ[X]) {j M k : ℕ} (hk : k < M) :
    iteratedDeriv k (fun z : ℂ => P.eval z * Complex.exp ((j : ℂ) * z)) 0 =
      (k.factorial : ℂ) * (P * expTrunc M j).coeff k := by
  rw [iteratedDeriv_fun_mul (contDiffAt_poly_eval P k 0) (contDiffAt_cexp_const_mul (j : ℂ) k 0)]
  simp_rw [iteratedDeriv_eval_polynomial, iteratedDeriv_cexp_nat_mul]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => P.coeff a * (expTrunc M j).coeff b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_expTrunc (by omega)]
  have hch : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [← hch]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))]

private lemma iteratedDeriv_mahlerN_sub_zero {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j a : Fin (d + 1)) {k : ℕ} (hk : k < ∑ c, m c) :
    iteratedDeriv k (fun z : ℂ =>
      (mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) 0 = 0 := by
  rw [iteratedDeriv_fun_sub (contDiffAt_poly_eval _ k 0)
      ((contDiffAt_poly_eval _ k 0).mul (contDiffAt_cexp_const_mul (j : ℂ) k 0)),
    iteratedDeriv_eval_polynomial, iteratedDeriv_polynomial_mul_cexp _ hk,
    coeff_mahlerN_cong m hm j a hk, sub_self]

private lemma iteratedDeriv_mul_eq_zero_of_lt {M : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffAt ℂ M f 0) (hg : ContDiffAt ℂ M g 0)
    (hf0 : ∀ k < M, iteratedDeriv k f 0 = 0) {k : ℕ} (hk : k < M) :
    iteratedDeriv k (fun z : ℂ => f z * g z) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast hk.le))
    (hg.of_le (by exact_mod_cast hk.le))]
  exact Finset.sum_eq_zero fun i hi => by
    rw [hf0 i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk), mul_zero, zero_mul]

private noncomputable def divZPow : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => dslope (divZPow k f) 0

private lemma divZPow_props {ρ0 : ℝ} (hρ0 : 0 < ρ0) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (ball 0 ρ0)) :
    ∀ k : ℕ, (∀ j < k, iteratedDeriv j H 0 = 0) →
      DifferentiableOn ℂ (divZPow k H) (ball 0 ρ0) ∧
      (∀ z : ℂ, z ≠ 0 → divZPow k H z = H z / z ^ k) ∧
      (∀ z : ℂ, z ^ k * divZPow k H z = H z) := fun k => by
  induction k with
  | zero => intro _; exact ⟨hH, fun _ _ => by simp [divZPow], fun _ => by simp [divZPow]⟩
  | succ k ih =>
    intro hk
    obtain ⟨hd_k, hdiv_k, hmul_k⟩ := ih fun j hj => hk j (Nat.lt_succ_of_lt hj)
    have hnhds : ball (0 : ℂ) ρ0 ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hρ0)
    have hg0 : divZPow k H 0 = 0 := by
      have hderiv_eq : iteratedDeriv k (fun z : ℂ => z ^ k * divZPow k H z) 0 = 0 := by
        rw [show (fun z : ℂ => z ^ k * divZPow k H z) = H from funext hmul_k]
        exact hk k (Nat.lt_succ_self k)
      rw [iteratedDeriv_fun_mul (by fun_prop)
        (((hd_k.contDiffOn isOpen_ball).contDiffAt hnhds).of_le le_top)] at hderiv_eq
      simp only [iteratedDeriv_fun_pow_zero] at hderiv_eq
      rw [Finset.sum_eq_single k (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h)] at hderiv_eq
      simp only [Nat.choose_self, Nat.cast_one, one_mul, ↓reduceIte, Nat.sub_self,
        iteratedDeriv_zero] at hderiv_eq
      exact (mul_eq_zero.mp hderiv_eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hdiv_succ : ∀ z : ℂ, z ≠ 0 → divZPow (k + 1) H z = H z / z ^ (k + 1) := fun z hz => by
      rw [divZPow, dslope_of_ne _ hz, slope_def_module, sub_zero, hg0, sub_zero, smul_eq_mul,
        hdiv_k z hz, pow_succ]
      field_simp [hz]
    refine ⟨(Complex.differentiableOn_dslope hnhds).mpr hd_k, hdiv_succ, fun z => ?_⟩
    by_cases hz : z = 0
    · subst hz; simp only [zero_pow (Nat.succ_ne_zero k), zero_mul]
      exact (hk 0 (Nat.zero_lt_succ k)).symm.trans (by simp)
    · rw [hdiv_succ z hz, mul_div_cancel₀ _ (pow_ne_zero _ hz)]

private lemma cauchy_truncation_eq {M : ℕ} {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    {H : ℂ → ℂ} (hH : DiffContOnCl ℂ H (ball 0 ρ0))
    (hderiv : ∀ k < M, iteratedDeriv k H 0 = 0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    H w = w ^ M * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), H z / (z ^ M * (z - w))) := by
  obtain ⟨hd, hdiv, hmul⟩ := divZPow_props hρ0 H hH.differentiableOn M hderiv
  have hdc : DiffContOnCl ℂ (divZPow M H) (ball 0 ρ0) := ⟨hd, by
    rw [closure_ball 0 hρ0.ne']; intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact (hd.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ0))).continuousWithinAt
    · refine ((hH.continuousOn_ball z hz).div (continuousAt_id.pow M).continuousWithinAt
        (pow_ne_zero M hz0)).congr_of_eventuallyEq ?_ (hdiv z hz0)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with u hu using hdiv u hu⟩
  have hcif := hdc.circleIntegral_sub_inv_smul hw
  have hcongr : (∮ z in C(0, ρ0), (z - w)⁻¹ • divZPow M H z) =
      ∮ z in C(0, ρ0), H z / (z ^ M * (z - w)) :=
    circleIntegral.integral_congr hρ0.le fun z hz => by
      have hz0 : z ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ0)
      rw [smul_eq_mul, hdiv z hz0]; field_simp [hz0]
  rw [hcongr] at hcif
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [hcif, smul_eq_mul, ← mul_assoc (2 * π * I : ℂ)⁻¹, inv_mul_cancel₀ h2pi, one_mul, hmul w]

private lemma circleIntegrable_div_pow_sub {f : ℂ → ℂ} {M : ℕ} {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    {w : ℂ} (hw : w ∈ ball 0 ρ0) (hf : ContinuousOn f (sphere 0 ρ0)) :
    CircleIntegrable (fun z : ℂ => f z / (z ^ M * (z - w))) 0 ρ0 :=
  ContinuousOn.circleIntegrable hρ0.le fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ0)
    have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h => by
      subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw; linarith
    exact (hf z hz).div ((continuousAt_id.pow M).mul
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
      (mul_ne_zero (pow_ne_zero M hz0) hzw)

private lemma circleIntegral_inv_pow_sub_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {ρ0 : ℝ} (hρ0 : 0 < ρ0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    (∮ z in C(0, ρ0), (z ^ n * (z - w))⁻¹) = 0 := by
  have hz_ne : ∀ z ∈ sphere (0 : ℂ) ρ0, z ≠ 0 ∧ z - w ≠ 0 := fun z hz =>
    ⟨norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ0),
      sub_ne_zero.mpr fun h => by
        subst h; rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hw; linarith⟩
  have hi_zpow : ∀ m : ℤ, CircleIntegrable (fun z : ℂ => (z - 0) ^ m) 0 ρ0 := fun _ =>
    circleIntegrable_sub_zpow_iff.mpr (.inr (.inr (by
      rw [abs_of_pos hρ0, mem_sphere_zero_iff_norm, norm_zero]; exact hρ0.ne)))
  have hi_inv : ∀ k : ℕ, CircleIntegrable (fun z : ℂ => (z ^ k * (z - w))⁻¹) 0 ρ0 := fun k => by
    simpa [one_div] using circleIntegrable_div_pow_sub (f := fun _ => 1) (M := k) hρ0 hw
      continuousOn_const
  by_cases hw0 : w = 0
  · subst hw0
    rw [circleIntegral.integral_congr hρ0.le (g := fun z => (z - 0) ^ (-(n + 1 : ℤ))) fun z hz => by
      simp only [sub_zero, zpow_neg, zpow_add₀ (hz_ne z hz).1, zpow_natCast, zpow_one]]
    exact circleIntegral.integral_sub_zpow_of_ne (by omega : -(n + 1 : ℤ) ≠ -1) 0 0 ρ0
  · induction n, hn using Nat.le_induction with
    | base =>
      refine (mul_eq_zero.mp ?_).resolve_left hw0
      rw [← circleIntegral.integral_const_mul,
        circleIntegral.integral_congr hρ0.le (g := fun z => (z - w)⁻¹ - (z - 0)⁻¹) fun z hz => by
          obtain ⟨hz0, hzw⟩ := hz_ne z hz; dsimp only; rw [pow_one, sub_zero]
          field_simp [hz0, hzw]; ring,
        circleIntegral.integral_sub (by simpa using hi_inv 0) (by simpa using hi_zpow (-1)),
        circleIntegral.integral_sub_inv_of_mem_ball hw,
        circleIntegral.integral_sub_center_inv 0 hρ0.ne', sub_self]
    | succ n hn ih =>
      refine (mul_eq_zero.mp ?_).resolve_left hw0
      rw [← circleIntegral.integral_const_mul,
        circleIntegral.integral_congr hρ0.le
          (g := fun z => (z ^ n * (z - w))⁻¹ - (z - 0) ^ (-(n + 1 : ℤ))) fun z hz => by
          obtain ⟨hz0, hzw⟩ := hz_ne z hz
          simp only [sub_zero, zpow_neg, zpow_add₀ hz0, zpow_natCast, zpow_one, pow_succ]
          field_simp [pow_ne_zero n hz0, hz0, hzw]; ring,
        circleIntegral.integral_sub (hi_inv n) (hi_zpow _), ih,
        circleIntegral.integral_sub_zpow_of_ne (by omega : -(n + 1 : ℤ) ≠ -1) 0 0 ρ0, sub_self]

private lemma circleIntegral_poly_div_pow_sub_eq_zero {M : ℕ} {P : ℂ[X]}
    (hP : P.natDegree < M) {ρ0 : ℝ} (hρ0 : 0 < ρ0) {w : ℂ} (hw : w ∈ ball 0 ρ0) :
    (∮ z in C(0, ρ0), P.eval z / (z ^ M * (z - w))) = 0 := by
  have hcongr : (∮ z in C(0, ρ0), P.eval z / (z ^ M * (z - w))) =
      ∮ z in C(0, ρ0), ∑ k ∈ Finset.range M, P.coeff k * z ^ k / (z ^ M * (z - w)) :=
    circleIntegral.integral_congr hρ0.le fun z _ => by
      conv_lhs => rw [P.as_sum_range' M hP]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_div]
  have hint : ∀ k ∈ Finset.range M,
      CircleIntegrable (fun z : ℂ => P.coeff k * z ^ k / (z ^ M * (z - w))) 0 ρ0 := fun k _ =>
    circleIntegrable_div_pow_sub (M := M) hρ0 hw (continuousOn_const.mul (continuousOn_id.pow k))
  rw [hcongr, circleIntegral.integral_fun_sum hint]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkM : k < M := Finset.mem_range.mp hk
  have hk_eq : (∮ z in C(0, ρ0), P.coeff k * z ^ k / (z ^ M * (z - w))) =
      P.coeff k * ∮ z in C(0, ρ0), (z ^ (M - k) * (z - w))⁻¹ := by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hρ0.le fun z hz => by
      have hz0 : z ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hρ0)
      have hpow : z ^ M = z ^ k * z ^ (M - k) := by rw [← pow_add, Nat.add_sub_of_le hkM.le]
      rw [hpow]; field_simp [pow_ne_zero k hz0, pow_ne_zero (M - k) hz0]
  rw [hk_eq, circleIntegral_inv_pow_sub_eq_zero (by omega) hρ0 hw, mul_zero]

/-- `Theorem A.2` (`⋆_HP`): Exact Master Contour Identity on `|z| = ρ0` for any `w ∈ ball 0 ρ0`,
`w ≠ 0`. -/
private lemma master_contour_identity {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (B : Fin (d + 1) → ℂ[X]) (hB : ∀ j, (B j).natDegree < m j)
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
  have hMtot : 1 ≤ Mtot := fin_sum_pos hm
  have hF_smooth : ∀ j, ContDiffAt ℂ Mtot (F j) 0 := fun j =>
    ((hF j).differentiableOn.contDiffOn isOpen_ball |>.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ0))).of_le le_top
  let P : Fin (d + 1) → ℂ[X] := fun a => ∑ j, B j * mahlerN m j a
  have hP_deg : ∀ a, (P a).natDegree < Mtot := fun a => by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hMtot, fun j _ => Polynomial.natDegree_mul_le.trans_lt ?_⟩
    have := hB j; have h2 := mahlerN_natDegree_le m hm j a; have := hm j; have := fin_le_sum m j
    dsimp only [Mtot] at *; by_cases hja : j = a
    · rw [if_pos hja] at h2; omega
    · rw [if_neg hja] at h2; omega
  let H : Fin (d + 1) → ℂ → ℂ := fun a z => (P a).eval z - ∑ j, F j z * (mahlerN m j a).eval z
  have hH_dc : ∀ a, DiffContOnCl ℂ (H a) (ball 0 ρ0) := fun a =>
    (P a).differentiable.diffContOnCl.sub
      ⟨DifferentiableOn.fun_sum fun j _ =>
          (hF j).differentiableOn.mul (mahlerN m j a).differentiable.differentiableOn,
        by rw [closure_ball 0 hρ0.ne']
           exact continuousOn_finsetSum _ fun j _ =>
             (hF j).continuousOn_ball.mul (mahlerN m j a).continuous.continuousOn⟩
  have hH_deriv : ∀ a, ∀ k < Mtot, iteratedDeriv k (H a) 0 = 0 := fun a k hk => by
    let err : ℂ → ℂ := fun z =>
      ∑ j, (B j).eval z * Complex.exp ((j : ℂ) * z) - ∑ j, F j z * Complex.exp ((j : ℂ) * z)
    have herr_s : ContDiffAt ℂ Mtot err 0 :=
      (ContDiffAt.sum fun j _ => (contDiffAt_poly_eval (B j) Mtot 0).mul
        (contDiffAt_cexp_const_mul (j : ℂ) Mtot 0)).sub
      (ContDiffAt.sum fun j _ => (hF_smooth j).mul (contDiffAt_cexp_const_mul (j : ℂ) Mtot 0))
    have hHa_eq : H a = fun z =>
        (∑ j, ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) *
          ((B j).eval z - F j z)) + err z * (mahlerN m 0 a).eval z := by
      ext z; simp only [H, P, err, Polynomial.eval_finsetSum, Polynomial.eval_mul, sub_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hs1 : ∀ j, ContDiffAt ℂ k (fun z =>
        ((mahlerN m j a).eval z - (mahlerN m 0 a).eval z * Complex.exp ((j : ℂ) * z)) *
          ((B j).eval z - F j z)) 0 := fun j =>
      (contDiffAt_mahlerN_sub m j a k 0).mul
        ((contDiffAt_poly_eval _ k 0).sub ((hF_smooth j).of_le (by exact_mod_cast hk.le)))
    rw [hHa_eq, iteratedDeriv_fun_add (ContDiffAt.sum fun j _ => hs1 j)
        ((herr_s.of_le (by exact_mod_cast hk.le)).mul (contDiffAt_poly_eval _ k 0)),
      iteratedDeriv_fun_sum fun j _ => hs1 j,
      Finset.sum_eq_zero fun j _ => iteratedDeriv_mul_eq_zero_of_lt
        (contDiffAt_mahlerN_sub m j a Mtot 0) ((contDiffAt_poly_eval _ Mtot 0).sub (hF_smooth j))
        (fun _ hs => iteratedDeriv_mahlerN_sub_zero m hm j a hs) hk,
      iteratedDeriv_mul_eq_zero_of_lt herr_s (contDiffAt_poly_eval _ Mtot 0) hcong hk, add_zero]
  have hnum_cont : ∀ a, ContinuousOn (fun z => ∑ j, F j z * (mahlerN m j a).eval z) (sphere 0 ρ0) :=
    fun a => continuousOn_finsetSum _ fun j _ =>
      ((hF j).continuousOn_ball.mono sphere_subset_closedBall).mul
        (mahlerN m j a).continuous.continuousOn
  have hPa_eq : ∀ a : Fin (d + 1), (P a).eval w = ∑ j, F j w * (mahlerN m j a).eval w -
      w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
        (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w))) := fun a => by
    have hcauchy := cauchy_truncation_eq hρ0 (hH_dc a) (hH_deriv a) hw
    have hsplit : (∮ z in C(0, ρ0), H a z / (z ^ Mtot * (z - w))) =
        (∮ z in C(0, ρ0), (P a).eval z / (z ^ Mtot * (z - w))) -
          ∮ z in C(0, ρ0), (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)) := by
      rw [← circleIntegral.integral_sub
        (circleIntegrable_div_pow_sub hρ0 hw (P a).continuous.continuousOn)
        (circleIntegrable_div_pow_sub hρ0 hw (hnum_cont a))]
      exact circleIntegral.integral_congr hρ0.le fun _ _ => sub_div _ _ _
    rw [hsplit, circleIntegral_poly_div_pow_sub_eq_zero (hP_deg a) hρ0 hw, zero_sub, mul_neg,
      mul_neg] at hcauchy
    dsimp only [H] at hcauchy; linear_combination hcauchy
  have hcollapse : ∀ g : Fin (d + 1) → ℂ,
      ∑ a, (∑ j, g j * (mahlerN m j a).eval w) * (hermiteM m a l).eval w =
        w ^ Mtot * g l := fun g => by
    simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    have hNM : ∀ j, ∑ a, (mahlerN m j a).eval w * (hermiteM m a l).eval w =
        if j = l then w ^ Mtot else 0 := fun j => by
      have h := congrArg (Polynomial.eval w) (mahlerN_mul_hermiteM m hm j l)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul] at h
      rw [h]; dsimp only [Mtot]; split_ifs <;> simp
    simp_rw [mul_assoc, ← Finset.mul_sum, hNM]; simp [mul_comm]
  refine mul_left_cancel₀ (pow_ne_zero Mtot hw0) ?_
  have hLHS : w ^ Mtot * (B l).eval w = ∑ a, (P a).eval w * (hermiteM m a l).eval w := by
    simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_mul] using
      (hcollapse fun j => (B j).eval w).symm
  have hRHS2 : ∑ a, (w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
        (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) * (hermiteM m a l).eval w =
      w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
        (∑ a, ∑ j, F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
          (z ^ Mtot * (z - w))) := by
    have h1 : ∀ a, (w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0),
          (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))) * (hermiteM m a l).eval w =
        w ^ Mtot * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), ((hermiteM m a l).eval w *
          ∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w))) := fun a => by
      have hcm := circleIntegral.integral_const_mul ((hermiteM m a l).eval w)
        (fun z => (∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w))) 0 ρ0
      simp_rw [← mul_div_assoc] at hcm; rw [hcm]; ring
    have hint : ∀ a ∈ (Finset.univ : Finset (Fin (d + 1))), CircleIntegrable (fun z : ℂ =>
        ((hermiteM m a l).eval w * ∑ j, F j z * (mahlerN m j a).eval z) / (z ^ Mtot * (z - w)))
        0 ρ0 := fun a _ =>
      circleIntegrable_div_pow_sub (M := Mtot) hρ0 hw (continuousOn_const.mul (hnum_cont a))
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, ← Finset.mul_sum,
      ← circleIntegral.integral_fun_sum hint]
    congr 2; refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hLHS, Finset.sum_congr rfl fun a _ => by rw [hPa_eq a, sub_mul], Finset.sum_sub_distrib,
    hcollapse (fun j => F j w), hRHS2]
  ring

/-! ## Section 4: Repaired Finite-Difference Laurent Product Bounds (`Lemma A.3`) -/

private lemma sum_neg_one_pow_mul_choose_mul_choose (p n d : ℕ) :
    ∑ u ∈ Finset.range (p + 1),
      (-1 : ℂ) ^ (p - u) * (p.choose u : ℂ) * (((n + u).choose d : ℕ) : ℂ) =
      if p ≤ d then (n.choose (d - p) : ℂ) else 0 := by
  have h1X : ∀ k r : ℕ, ((1 + X : ℂ[X]) ^ k).coeff r = (k.choose r : ℂ) := fun k r => by
    rw [add_comm (1 : ℂ[X]), ← Polynomial.C_1, Polynomial.coeff_X_add_C_pow, one_pow, one_mul]
  have hpoly : (1 + X : ℂ[X]) ^ n * X ^ p =
      ∑ u ∈ Finset.range (p + 1),
        C ((-1 : ℂ) ^ (p - u) * (p.choose u : ℂ)) * (1 + X : ℂ[X]) ^ (n + u) := by
    nth_rw 2 [show X = (1 + X : ℂ[X]) + (-1) by ring]
    rw [add_pow (1 + X : ℂ[X]) (-1) p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_add, map_mul, map_pow, map_neg, Polynomial.C_1, Polynomial.C_eq_natCast]; ring
  have hc := congrArg (fun q => Polynomial.coeff q d) hpoly
  rw [Polynomial.coeff_mul_X_pow', Polynomial.finsetSum_coeff] at hc
  simp only [Polynomial.coeff_C_mul, h1X] at hc
  exact hc.symm

private lemma eight_mul_choose_le_three_mul_two_pow :
    ∀ k ≥ 3, ∀ p : ℕ, 8 * k.choose p ≤ 3 * 2 ^ k := fun k hk => by
  induction k, hk using Nat.le_induction with
  | base => intro p; rcases p with _ | _ | _ | _ | p <;> simp [Nat.choose_eq_zero_of_lt]
  | succ k hk ih =>
    intro p; rcases p with _ | p
    · have : (2 ^ 3 : ℕ) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using (show 8 ≤ 3 * 2 ^ (k + 1) by omega)
    · rw [Nat.choose_succ_succ', mul_add, pow_succ]; linarith [ih p, ih (p + 1)]

private noncomputable def geomPoly (M : ℕ) : ℝ[X] := ∑ r ∈ Finset.range M, X ^ r

private lemma coeff_geomPoly {M r : ℕ} : (geomPoly M).coeff r = if r < M then 1 else 0 := by
  simp [geomPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]

private lemma coeff_geomPoly_pow_le {M p b : ℕ} (hp : 1 ≤ p) :
    ((geomPoly M) ^ p).coeff b ≤ (((p + b - 1).choose b : ℕ) : ℝ) := by
  induction p, hp using Nat.le_induction generalizing b with
  | base =>
    rw [pow_one, coeff_geomPoly]; simp only [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one]
    split_ifs <;> norm_num
  | succ p hp ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((geomPoly M) ^ p).coeff i * (geomPoly M).coeff j)]
    calc ∑ i ∈ Finset.range (b + 1), ((geomPoly M) ^ p).coeff i * (geomPoly M).coeff (b - i)
        ≤ ∑ i ∈ Finset.range (b + 1), (((i + (p - 1)).choose (p - 1) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (geomPoly M).coeff (b - i) ≤ 1 := by
              rw [coeff_geomPoly]; split_ifs <;> norm_num
            have h0 : 0 ≤ (geomPoly M).coeff (b - i) := by
              rw [coeff_geomPoly]; split_ifs <;> norm_num
            refine (mul_le_mul ih h1 h0 (Nat.cast_nonneg _)).trans_eq ?_
            rw [mul_one, show p + i - 1 = i + (p - 1) by omega, Nat.choose_symm_add]
      _ = (((p + 1 + b - 1).choose b : ℕ) : ℝ) := by
          norm_cast
          rw [Nat.sum_range_add_choose, show b + (p - 1) + 1 = p + b by omega,
            show p - 1 + 1 = p by omega, show p + 1 + b - 1 = p + b by omega,
            add_comm p b, Nat.choose_symm_add]

private lemma diag_comb_sum_le {k D m : ℕ} (hk : 2 ≤ k) :
    ∑ p ∈ Finset.range k,
      (if p = 0 then (0 : ℝ)
      else ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) *
        (D : ℝ) ^ p * (m : ℝ) ^ (k - p)) ≤
      (3 / 32 : ℝ) * (2 * ((D + m : ℕ) : ℝ)) ^ k := by
  by_cases hk2 : k = 2
  · subst hk2; rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, zero_add, one_ne_zero, Nat.sub_self, Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one,
      show (2 : ℕ) - 1 = 1 by rfl, Nat.cast_add]
    nlinarith [sq_nonneg ((D : ℝ) - (m : ℝ)), mul_nonneg (Nat.cast_nonneg (α := ℝ) D)
      (Nat.cast_nonneg (α := ℝ) m)]
  · have hk3 : 3 ≤ k := by omega
    have hterm : ∀ p ∈ Finset.range k,
        (if p = 0 then (0 : ℝ)
        else ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) *
          (D : ℝ) ^ p * (m : ℝ) ^ (k - p)) ≤
          (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) := by
      intro p hp; have hpk : p < k := Finset.mem_range.mp hp
      by_cases hp0 : p = 0
      · rw [if_pos hp0]; positivity
      · rw [if_neg hp0]; have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        have h1 : k * (k - 1).choose (p - 1) = p * k.choose p := by
          have hs := Nat.add_one_mul_choose_eq (k - 1) (p - 1)
          rw [show k - 1 + 1 = k by omega, show p - 1 + 1 = p by omega, mul_comm _ p] at hs
          exact hs
        have h2 : k * (k - 1).choose p = (k - p) * k.choose p := by
          have hs := Nat.add_one_mul_choose_eq (k - 1) (k - 1 - p)
          rw [show k - 1 + 1 = k by omega, show k - 1 - p + 1 = k - p by omega,
            Nat.choose_symm (by omega : p ≤ k - 1), Nat.choose_symm (by omega : p ≤ k),
            mul_comm _ (k - p)] at hs; exact hs
        have h4 : 4 * (p * (k - p)) ≤ k * k := by
          zify [hp1, hpk.le]; nlinarith [sq_nonneg ((p : ℤ) - ((k : ℤ) - p))]
        have hnat : 32 * ((k - 1).choose p * (k - 1).choose (p - 1)) ≤ 3 * 2 ^ k * k.choose p := by
          refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k * k by positivity)
          calc (k * k) * (32 * ((k - 1).choose p * (k - 1).choose (p - 1)))
              = 32 * ((k * (k - 1).choose (p - 1)) * (k * (k - 1).choose p)) := by ring
            _ = (4 * (p * (k - p))) * (8 * k.choose p) * k.choose p := by rw [h1, h2]; ring
            _ ≤ (k * k) * (3 * 2 ^ k) * k.choose p :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul h4
                  (eight_mul_choose_le_three_mul_two_pow k hk3 p))
            _ = (k * k) * (3 * 2 ^ k * k.choose p) := by ring
        have hreal : ((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ) ≤
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) := by
          have : (32 : ℝ) * (((k - 1).choose p : ℝ) * ((k - 1).choose (p - 1) : ℝ)) ≤
              3 * 2 ^ k * ((k.choose p : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hreal
          (show 0 ≤ (D : ℝ) ^ p * (m : ℝ) ^ (k - p) by positivity)
    calc ∑ p ∈ Finset.range k, _
        ≤ ∑ p ∈ Finset.range k,
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ Finset.range (k + 1),
            (3 / 32 : ℝ) * 2 ^ k * ((k.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (k - p) := by
          rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (by positivity)
      _ = (3 / 32 : ℝ) * 2 ^ k *
            ∑ p ∈ Finset.range (k + 1), (D : ℝ) ^ p * (m : ℝ) ^ (k - p) * (k.choose p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (3 / 32 : ℝ) * (2 * ((D + m : ℕ) : ℝ)) ^ k := by
          rw [← add_pow (D : ℝ) (m : ℝ) k, Nat.cast_add, mul_pow]; ring

private lemma offdiag_comb_sum_le (s D m : ℕ) :
    ∑ p ∈ Finset.range (s + 1),
      ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) ≤
      (2 * ((D + m : ℕ) : ℝ)) ^ s := by
  calc ∑ p ∈ Finset.range (s + 1),
        ((s.choose p : ℕ) : ℝ) * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p)
      ≤ ∑ p ∈ Finset.range (s + 1),
          (2 : ℝ) ^ s * ((s.choose p : ℕ) : ℝ) * (D : ℝ) ^ p * (m : ℝ) ^ (s - p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hch : ((s.choose p : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
          exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp).trans_eq
            (Nat.sum_range_choose s)
        gcongr
    _ = (2 : ℝ) ^ s *
          ∑ p ∈ Finset.range (s + 1), (D : ℝ) ^ p * (m : ℝ) ^ (s - p) * ((s.choose p : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (2 * ((D + m : ℕ) : ℝ)) ^ s := by rw [← add_pow (D : ℝ) (m : ℝ) s, Nat.cast_add, mul_pow]

/-! ### Bivariate Polynomial Evaluation & Truncated Congruence -/

private noncomputable def hpHomogEval (mEff nEff s : ℕ) (P : ℂ[X][X]) : ℂ :=
  ∑ p ∈ Finset.range (s + 1), (P.coeff p).coeff (s - p) *
    if p ≤ mEff then (((nEff + (s - p)).factorial : ℕ) : ℂ) / (((mEff - p).factorial : ℕ) : ℂ)
    else 0

private lemma hpHomogEval_add (mEff nEff s : ℕ) (P₁ P₂ : ℂ[X][X]) :
    hpHomogEval mEff nEff s (P₁ + P₂) =
      hpHomogEval mEff nEff s P₁ + hpHomogEval mEff nEff s P₂ := by
  simp only [hpHomogEval, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private lemma hpHomogEval_sum {ι : Type*} (mEff nEff s : ℕ) (t : Finset ι) (f : ι → ℂ[X][X]) :
    hpHomogEval mEff nEff s (∑ i ∈ t, f i) = ∑ i ∈ t, hpHomogEval mEff nEff s (f i) := by
  simp only [hpHomogEval, Polynomial.finsetSum_coeff, Finset.sum_mul]; exact Finset.sum_comm

private lemma hpHomogEval_smul_C (mEff nEff s : ℕ) (c : ℂ) (P : ℂ[X][X]) :
    hpHomogEval mEff nEff s (C (C c) * P) = c * hpHomogEval mEff nEff s P := by
  simp only [hpHomogEval, Polynomial.coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma hpHomogEval_congr_mod {mEff nEff s : ℕ} {P₁ P₂ : ℂ[X][X]}
    (h : ∀ p ≤ mEff, P₁.coeff p = P₂.coeff p) :
    hpHomogEval mEff nEff s P₁ = hpHomogEval mEff nEff s P₂ :=
  Finset.sum_congr rfl fun p _ => by by_cases hpm : p ≤ mEff <;> simp [hpm, h]

private lemma hpHomogEval_monomial (mEff nEff s p q : ℕ) (c : ℂ) :
    hpHomogEval mEff nEff s (C (C c * X ^ q) * X ^ p) =
      if p + q = s then
        c * if p ≤ mEff then (((nEff + q).factorial : ℕ) : ℂ) / (((mEff - p).factorial : ℕ) : ℂ)
        else 0
      else 0 := by
  simp only [hpHomogEval, Polynomial.coeff_C_mul_X_pow]
  by_cases hpq : p + q = s
  · rw [if_pos hpq, Finset.sum_eq_single p
      (fun _ _ hne => by rw [if_neg hne, Polynomial.coeff_zero, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      if_pos rfl, show s - p = q by omega, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · rw [if_neg hpq]
    refine Finset.sum_eq_zero fun p' hp' => ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp')
    by_cases heq : p' = p
    · subst heq; rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), zero_mul]
    · rw [if_neg heq, Polynomial.coeff_zero, zero_mul]

private lemma hpHomogEval_sub_pow_mul_pow (mEff nEff s a b : ℕ) (hmn : mEff ≤ nEff + s) :
    hpHomogEval mEff nEff s ((X - C X) ^ a * X ^ b) =
      if a + b = s then
        (-1 : ℂ) ^ a * (((nEff + s - mEff).factorial : ℕ) : ℂ) *
          if a ≤ nEff + s - mEff then ((nEff.choose (nEff + s - mEff - a) : ℕ) : ℂ) else 0
      else 0 := by
  have hsub : (X - C X : ℂ[X][X]) ^ a * X ^ b =
      ∑ u ∈ Finset.range (a + 1),
        C (C ((-1 : ℂ) ^ (a - u) * (a.choose u : ℂ)) * X ^ (a - u)) * X ^ (u + b) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (-C (X : ℂ[X])) ^ (a - u) = C (C ((-1 : ℂ) ^ (a - u)) * X ^ (a - u)) by
        rw [← map_neg, ← map_pow, show (-X : ℂ[X]) = C (-1) * X by simp, mul_pow,
          ← Polynomial.C_pow],
      show ((a.choose u : ℕ) : ℂ[X][X]) = C (C (a.choose u : ℂ)) by simp, pow_add]
    simp only [map_mul]; ring
  rw [hsub, hpHomogEval_sum]
  by_cases hab : a + b = s
  · rw [if_pos hab]; set d : ℕ := nEff + s - mEff
    have hterm : ∀ u ∈ Finset.range (a + 1),
        hpHomogEval mEff nEff s
          (C (C ((-1 : ℂ) ^ (a - u) * (a.choose u : ℂ)) * X ^ (a - u)) * X ^ (u + b)) =
          (-1 : ℂ) ^ a * (d.factorial : ℂ) *
            ((-1 : ℂ) ^ u * (a.choose u : ℂ) * (((nEff + (a - u)).choose d : ℕ) : ℂ)) := by
      intro u hu; have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [hpHomogEval_monomial, if_pos (by omega)]
      by_cases hub : u + b ≤ mEff
      · rw [if_pos hub]
        have hfac : (((nEff + (a - u)).choose d : ℕ) : ℂ) * (d.factorial : ℂ) *
            (((mEff - (u + b)).factorial : ℕ) : ℂ) = (((nEff + (a - u)).factorial : ℕ) : ℂ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ nEff + (a - u))
          rw [show nEff + (a - u) - d = mEff - (u + b) by omega] at h; exact_mod_cast h
        have hsign : (-1 : ℂ) ^ (a - u) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ u := by
          rw [show a = (a - u) + u by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
        rw [← hfac, hsign]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (mEff - (u + b)))]
      · rw [if_neg hub, mul_zero, Nat.choose_eq_zero_of_lt (by omega : nEff + (a - u) < d),
          Nat.cast_zero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrefl : ∑ u ∈ Finset.range (a + 1),
        (-1 : ℂ) ^ u * (a.choose u : ℂ) * (((nEff + (a - u)).choose d : ℕ) : ℂ) =
        ∑ v ∈ Finset.range (a + 1),
          (-1 : ℂ) ^ (a - v) * (a.choose v : ℂ) * (((nEff + v).choose d : ℕ) : ℂ) := by
      rw [← Finset.sum_range_reflect (fun v =>
        (-1 : ℂ) ^ (a - v) * (a.choose v : ℂ) * (((nEff + v).choose d : ℕ) : ℂ)) (a + 1)]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hua : u ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [show a + 1 - 1 - u = a - u by omega, Nat.sub_sub_self hua, Nat.choose_symm hua]
    rw [hrefl, sum_neg_one_pow_mul_choose_mul_choose a nEff d]
  · rw [if_neg hab]
    exact Finset.sum_eq_zero fun u hu => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [hpHomogEval_monomial, if_neg (by omega)]

private noncomputable def substUT : ℂ[X][X] →+* ℂ[X][X] :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom C) (X - C X)

private lemma hpHomogEval_substUT {mEff nEff s : ℕ} (H : ℂ[X][X]) (hmn : mEff ≤ nEff + s) :
    hpHomogEval mEff nEff s (substUT H) =
      ∑ a ∈ Finset.range (s + 1), ((H.coeff a).coeff (s - a)) *
        ((-1 : ℂ) ^ a * (((nEff + s - mEff).factorial : ℕ) : ℂ) *
          if a ≤ nEff + s - mEff then ((nEff.choose (nEff + s - mEff - a) : ℕ) : ℂ) else 0) := by
  induction H using Polynomial.induction_on' with
  | add H₁ H₂ ih₁ ih₂ =>
    rw [map_add, hpHomogEval_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Polynomial.coeff_add, add_mul]
  | monomial a f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add (Polynomial.monomial a) f₁ f₂, map_add, hpHomogEval_add, ih₁, ih₂,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Polynomial.coeff_add, add_mul]
    | monomial b c =>
      have hsub : substUT (Polynomial.monomial a (Polynomial.monomial b c)) =
          C (C c) * ((X - C X) ^ a * X ^ b) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_mul, map_pow, map_pow, map_mul, map_pow,
          show substUT (C (C c)) = C (C c) by simp [substUT],
          show substUT (C X) = X by simp [substUT],
          show substUT X = X - C X by simp [substUT]]; ring
      rw [hsub, hpHomogEval_smul_C, hpHomogEval_sub_pow_mul_pow mEff nEff s a b hmn]
      by_cases hab : a + b = s
      · rw [if_pos hab, Finset.sum_eq_single a
          (fun _ _ hne => by
            rw [Polynomial.coeff_monomial, if_neg hne.symm, Polynomial.coeff_zero, zero_mul])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
          Polynomial.coeff_monomial, if_pos rfl, Polynomial.coeff_monomial,
          if_pos (by omega : b = s - a)]
      · rw [if_neg hab, mul_zero]
        refine (Finset.sum_eq_zero fun a' ha' => ?_).symm
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
        by_cases heq : a = a'
        · subst heq; rw [Polynomial.coeff_monomial, if_pos rfl, Polynomial.coeff_monomial,
            if_neg (by omega), zero_mul]
        · rw [Polynomial.coeff_monomial, if_neg heq, Polynomial.coeff_zero, zero_mul]

/-! ### Majorization & `hermiteM * mahlerN` Coefficient Bounds (`Lemma A.3`) -/

private lemma choose_mul_factorial_le_pow (n r : ℕ) :
    ((n.choose r : ℕ) : ℝ) * (r.factorial : ℝ) ≤ (n : ℝ) ^ r := by
  exact_mod_cast (by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial n r)]
    exact Nat.descFactorial_le_pow n r : n.choose r * r.factorial ≤ n ^ r)

private def IsMajorized (A : ℂ[X][X]) (M : ℝ[X][X]) : Prop :=
  ∀ a b : ℕ, ‖(A.coeff a).coeff b‖ ≤ (M.coeff a).coeff b

private lemma isMajorized_one : IsMajorized (1 : ℂ[X][X]) (1 : ℝ[X][X]) := fun a b => by
  rcases a with _ | a <;> rcases b with _ | b <;> simp [Polynomial.coeff_one]

private lemma isMajorized_mul {A₁ A₂ : ℂ[X][X]} {M₁ M₂ : ℝ[X][X]}
    (h1 : IsMajorized A₁ M₁) (h2 : IsMajorized A₂ M₂) :
    IsMajorized (A₁ * A₂) (M₁ * M₂) := fun a b => by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h1 ij.1 uv.1) (h2 ij.2 uv.2) (norm_nonneg _)
    (le_trans (norm_nonneg _) (h1 ij.1 uv.1))

private lemma isMajorized_pow {A : ℂ[X][X]} {M : ℝ[X][X]} (h : IsMajorized A M) (n : ℕ) :
    IsMajorized (A ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using isMajorized_one
  | succ n ih => rw [pow_succ, pow_succ]; exact isMajorized_mul ih h

private lemma isMajorized_prod {ι : Type*} (s : Finset ι) (A : ι → ℂ[X][X]) (M : ι → ℝ[X][X])
    (h : ∀ c ∈ s, IsMajorized (A c) (M c)) : IsMajorized (∏ c ∈ s, A c) (∏ c ∈ s, M c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMajorized_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isMajorized_mul (h a (Finset.mem_insert_self a s))
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

private noncomputable def geomPolyC (x : ℂ) (K : ℕ) : ℂ[X] :=
  ∑ r ∈ Finset.range K, C ((-x) ^ r) * X ^ r

private lemma coeff_geomPolyC {x : ℂ} {K r : ℕ} :
    (geomPolyC x K).coeff r = if r < K then (-x) ^ r else 0 := by
  rw [geomPolyC, coeff_sum_C_mul_X_pow]

private lemma one_add_mul_geomPolyC (x : ℂ) (K : ℕ) {r : ℕ} (hr : r < K) :
    ((1 + C x * X) * geomPolyC x K).coeff r = if r = 0 then 1 else 0 := by
  rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rcases r with _ | r
  · rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, coeff_geomPolyC, if_pos hr]; simp
  · rw [Polynomial.coeff_X_mul, coeff_geomPolyC, if_pos hr, coeff_geomPolyC,
      if_pos (by omega : r < K), if_neg (Nat.succ_ne_zero r), pow_succ']; ring

private noncomputable def factorUT (x : ℂ) (K : ℕ) : ℂ[X][X] :=
  1 - C (C x * geomPolyC x K) * X

private lemma isMajorized_geomPolyC {x : ℂ} (hx : ‖x‖ ≤ 1) (K : ℕ) :
    IsMajorized (C (geomPolyC x K)) (C (geomPoly K)) := fun a b => by
  rcases a with _ | a
  · simp only [Polynomial.coeff_C_zero, coeff_geomPolyC, coeff_geomPoly]
    split_ifs
    · rw [norm_pow, norm_neg]; exact pow_le_one₀ (norm_nonneg x) hx
    · simp
  · simp [Polynomial.coeff_C_succ]

private lemma isMajorized_factorUT {x : ℂ} (hx : ‖x‖ ≤ 1) (K : ℕ) :
    IsMajorized (factorUT x K) (1 + C (geomPoly K) * X) := fun a b => by
  rw [factorUT, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_one, ← pow_one (X : ℂ[X][X]), ← pow_one (X : ℝ[X][X]),
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  rcases a with _ | _ | a
  · rcases b with _ | b <;> simp [Polynomial.coeff_one]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, zero_add, Polynomial.coeff_neg, norm_neg,
      Polynomial.coeff_C_mul, norm_mul, coeff_geomPolyC, coeff_geomPoly]
    split_ifs
    · rw [norm_pow, norm_neg]
      exact mul_le_one₀ hx (pow_nonneg (norm_nonneg x) b) (pow_le_one₀ (norm_nonneg x) hx)
    · simp
  · simp

private noncomputable def liftT : ℂ[X] →+* ℂ[X][X] := Polynomial.mapRingHom (C : ℂ →+* ℂ[X])

private lemma liftT_coeff (f : ℂ[X]) (r : ℕ) : (liftT f).coeff r = C (f.coeff r) := by simp [liftT]

private lemma substUT_C_poly (f : ℂ[X]) : substUT (C f) = liftT f := by
  ext r; simp [substUT, liftT, Polynomial.coeff_map]

private lemma hermiteM_mul_mahlerN_cong_substUT {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (a j b : Fin (d + 1)) :
    let n : Fin (d + 1) → ℕ := fun c => m c + if c = a then 1 else 0
    let e : Fin (d + 1) → ℕ := fun c => m c - if c = b then 1 else 0
    let K : ℕ := n j
    let x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
    let P_ST : ℂ[X][X] :=
      (∏ c ∈ Finset.univ.erase j, C ((1 + C (x c) * X) ^ e c)) *
        liftT (∏ c ∈ Finset.univ.erase j,
          C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
    ∀ opt : ℂ[X], (∀ c ∈ Finset.univ.erase j, e c ≤ n c) →
      (∀ r < K, (opt * ∏ c ∈ Finset.univ.erase j, (1 + C (x c) * X) ^ (n c - e c)).coeff r =
        if r = 0 then 1 else 0) →
      ∀ p < K, (substUT (C opt * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c)).coeff p =
        P_ST.coeff p := by
  intro n e K x P_ST opt hle hopt p hp
  let D_c : Fin (d + 1) → ℂ[X][X] := fun c => liftT ((1 + C (x c) * X) ^ n c)
  let G_c : Fin (d + 1) → ℂ[X][X] := fun c =>
    liftT (C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
  let D := ∏ c ∈ Finset.univ.erase j, D_c c
  let G := ∏ c ∈ Finset.univ.erase j, G_c c
  let S_1 : Fin (d + 1) → ℂ[X][X] := fun c => C (1 + C (x c) * X)
  let S_c : Fin (d + 1) → ℂ[X][X] := fun c => C ((1 + C (x c) * X) ^ e c)
  let Q_ST := substUT (C opt * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c)
  have hGD : ∀ r < K, (G * D).coeff r = (1 : ℂ[X][X]).coeff r := fun r hr => by
    rw [show G * D = ∏ c ∈ Finset.univ.erase j, (G_c c * D_c c) from Finset.prod_mul_distrib.symm]
    refine (coeff_prod_congr_ring _ K _ (fun _ => 1) (fun c hc t ht => ?_) r hr).trans (by simp)
    have hδ := fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm
    have hlin : C ((j : ℂ) - (c : ℂ)) * (1 + C (x c) * X) = C ((j : ℂ) - (c : ℂ)) + X := by
      dsimp only [x]; rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ,
        Polynomial.C_1, one_mul]
    have hprod_eq : G_c c * D_c c = liftT (hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K *
        (C ((j : ℂ) - (c : ℂ)) + X) ^ n c) := by
      simp only [G_c, D_c, ← map_mul]; congr 1; rw [← hlin, mul_pow, ← Polynomial.C_pow]; ring
    rw [hprod_eq, liftT_coeff,
      coeff_hermiteInvSer_mul_pow hδ (by dsimp [n]; have := hm c; omega) ht]
    rcases t with _ | t <;> simp [Polynomial.coeff_one]
  have hfac_step : ∀ c, ∀ r < K,
      (substUT (factorUT (x c) K) * liftT (1 + C (x c) * X)).coeff r =
        (S_1 c).coeff r := fun c r hr => by
    have h2 : substUT (factorUT (x c) K) * liftT (1 + C (x c) * X) = liftT (1 + C (x c) * X) -
        (liftT (C (x c)) * (liftT (1 + C (x c) * X) * liftT (geomPolyC (x c) K))) * (X - C X) := by
      rw [factorUT, map_sub, map_one, map_mul, substUT_C_poly,
        show substUT X = X - C X by simp [substUT],
        sub_mul, one_mul, map_mul]; ring
    have hinv : ∀ t < K, (liftT (1 + C (x c) * X) * liftT (geomPolyC (x c) K)).coeff t =
        (1 : ℂ[X][X]).coeff t := fun t ht => by
      rw [← map_mul, liftT_coeff, one_add_mul_geomPolyC (x c) K ht]
      rcases t with _ | t <;> simp [Polynomial.coeff_one]
    have hcancel :
        ((liftT (C (x c)) * (liftT (1 + C (x c) * X) * liftT (geomPolyC (x c) K))) *
          (X - C X)).coeff r =
        (liftT (C (x c)) * (X - C X)).coeff r :=
      coeff_mul_congr_ring (fun t ht => by
        rw [coeff_mul_congr_ring (fun _ _ => rfl) hinv ht, mul_one]) (fun _ _ => rfl) hr
    rw [h2, Polynomial.coeff_sub, hcancel, ← Polynomial.coeff_sub]; congr 1; simp [liftT, S_1]; ring
  have hQ_D : ∀ r < K, (Q_ST * D).coeff r = (∏ c ∈ Finset.univ.erase j, S_c c).coeff r :=
    fun r hr => by
    have hsplit : Q_ST * D =
        liftT (opt * ∏ c ∈ Finset.univ.erase j, (1 + C (x c) * X) ^ (n c - e c)) *
        ∏ c ∈ Finset.univ.erase j,
          (substUT (factorUT (x c) K) * liftT (1 + C (x c) * X)) ^ e c := by
      have hQ : Q_ST = liftT opt * ∏ c ∈ Finset.univ.erase j, substUT (factorUT (x c) K) ^ e c := by
        dsimp only [Q_ST]; rw [map_mul, substUT_C_poly, map_prod]
        exact congrArg _ (Finset.prod_congr rfl fun _ _ => map_pow _ _ _)
      have hD : D = (∏ c ∈ Finset.univ.erase j, liftT ((1 + C (x c) * X) ^ (n c - e c))) *
          ∏ c ∈ Finset.univ.erase j, liftT ((1 + C (x c) * X) ^ e c) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c hc => by
          dsimp only [D_c]; rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hle c hc)]
      have hprod2 : (∏ c ∈ Finset.univ.erase j, substUT (factorUT (x c) K) ^ e c) *
          (∏ c ∈ Finset.univ.erase j, liftT ((1 + C (x c) * X) ^ e c)) =
          ∏ c ∈ Finset.univ.erase j,
            (substUT (factorUT (x c) K) * liftT (1 + C (x c) * X)) ^ e c := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c _ => by rw [map_pow, ← mul_pow]
      rw [hQ, hD, map_mul, map_prod, mul_assoc,
        mul_left_comm (∏ c ∈ Finset.univ.erase j, substUT (factorUT (x c) K) ^ e c),
        ← mul_assoc (liftT opt), mul_assoc, hprod2, ← mul_assoc]
    have hopt_T : ∀ t < K,
        (liftT (opt * ∏ c ∈ Finset.univ.erase j, (1 + C (x c) * X) ^ (n c - e c))).coeff t =
          (1 : ℂ[X][X]).coeff t := fun t ht => by
      rw [liftT_coeff, hopt t ht]; rcases t with _ | t <;> simp [Polynomial.coeff_one]
    rw [hsplit, coeff_mul_congr_ring hopt_T (fun _ _ => rfl) hr, one_mul]
    exact coeff_prod_congr_ring _ K _ S_c (fun c _ t ht => by
      rw [coeff_pow_congr_ring (hfac_step c) (e c) ht]; simp [S_c, S_1, Polynomial.C_pow]) r hr
  have hDG : ∀ t < K, (D * G).coeff t = (1 : ℂ[X][X]).coeff t := fun t ht => mul_comm D G ▸ hGD t ht
  calc Q_ST.coeff p = ((Q_ST * D) * G).coeff p := by
        rw [mul_assoc, coeff_mul_congr_ring (fun _ _ => rfl) hDG hp, mul_one]
    _ = ((P_ST * D) * G).coeff p := coeff_mul_congr_ring (fun r hr => (hQ_D r hr).trans
        (show (P_ST * D).coeff r = (∏ c ∈ Finset.univ.erase j, S_c c).coeff r by
          rw [show P_ST = (∏ c ∈ Finset.univ.erase j, S_c c) * G by
              simp [P_ST, G, G_c, S_c, map_prod],
            mul_assoc, coeff_mul_congr_ring (fun _ _ => rfl) hGD hr, mul_one]).symm)
        (fun _ _ => rfl) hp
    _ = P_ST.coeff p := by rw [mul_assoc, coeff_mul_congr_ring (fun _ _ => rfl) hDG hp, mul_one]

private lemma norm_inv_sub_nat_le_one {d : ℕ} {j c : Fin (d + 1)} (hcj : c ≠ j) :
    ‖((j : ℂ) - (c : ℂ))⁻¹‖ ≤ 1 := by
  rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
  rw [show ((j : ℂ) - (c : ℂ)) = (((j : ℤ) - (c : ℤ) : ℤ) : ℂ) by simp, Complex.norm_intCast]
  have habs : (1 : ℤ) ≤ |(j : ℤ) - (c : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr fun h => hcj (Fin.ext (Int.ofNat.inj h).symm))
  exact_mod_cast habs

private lemma natDegree_hermiteM_mul_mahlerN_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (a j b : Fin (d + 1)) :
    (hermiteM m a j * mahlerN m j b).natDegree ≤
      (∑ c, m c) - (if j = a then 0 else 1) - (if j = b then 0 else 1) := by
  have h1 := hermiteM_natDegree_le m hm a j; have h2 := mahlerN_natDegree_le m hm j b
  have hmj := hm j; have hle := fin_le_sum m j
  refine Polynomial.natDegree_mul_le.trans ?_
  by_cases hjb : j = b
  · by_cases hja : j = a
    · rw [if_pos hja] at h1 ⊢; rw [if_pos hjb] at h2 ⊢; omega
    · rw [if_neg hja] at h1 ⊢; rw [if_pos hjb] at h2 ⊢; omega
  · have h2m : m j + m b ≤ ∑ c, m c :=
      Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ b) hjb
    have hmb := hm b
    by_cases hja : j = a
    · rw [if_pos hja] at h1 ⊢; rw [if_neg hjb] at h2 ⊢; omega
    · rw [if_neg hja] at h1 ⊢; rw [if_neg hjb] at h2 ⊢; omega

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
    let P_ST : ℂ[X][X] :=
      (∏ c ∈ Finset.univ.erase j, C ((1 + C (x c) * X) ^ e c)) *
        liftT (∏ c ∈ Finset.univ.erase j,
          C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)
    s ≤ mEff + (Mtot - 1 - nEff) →
    (hermiteM m a j * mahlerN m j b).coeff (mEff + (Mtot - 1 - nEff) - s) =
      (m b : ℂ) * C_prod * hpHomogEval mEff nEff s P_ST := by
  intro Mtot n e mEff nEff K x C_prod P_ST hs
  set L : ℕ := Mtot - 1 - nEff
  have hMtot : 1 ≤ Mtot := fin_sum_pos hm
  have hsum_e : ∑ c : Fin (d + 1), e c = Mtot - 1 := by
    have hb := Finset.sum_erase_add Finset.univ e (Finset.mem_univ b)
    have hmb := Finset.sum_erase_add Finset.univ m (Finset.mem_univ b)
    have heq : ∑ c ∈ Finset.univ.erase b, e c = ∑ c ∈ Finset.univ.erase b, m c :=
      Finset.sum_congr rfl fun c hc => by simp [e, Finset.ne_of_mem_erase hc]
    have := hm b; dsimp only [Mtot, e] at hb hmb heq ⊢; simp only [↓reduceIte] at hb; omega
  have hsum_erase_e : ∑ c ∈ Finset.univ.erase j, e c = L := by
    have := Finset.sum_erase_add Finset.univ e (Finset.mem_univ j); dsimp only [L, nEff]; omega
  have hnEff_lt : nEff < Mtot := by have := fin_le_sum e j; dsimp only [nEff]; omega
  have hnj : 1 ≤ n j := by dsimp [n]; have := hm j; omega
  let Cn : ℂ := ∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ n c
  let G1 : ℂ[X] := ∏ c ∈ Finset.univ.erase j,
    C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K
  have hM_coeff : ∀ p ≤ mEff,
      (hermiteM m a j).coeff (mEff - p) = Cn * G1.coeff p / (((mEff - p).factorial : ℕ) : ℂ) :=
      fun p hp => by
    rw [hermiteM, coeff_hermiteQ n j (by omega : mEff - p < n j),
      show n j - 1 - (mEff - p) = p by omega]
    have hser : hermiteSeries n j = C Cn * G1 := by
      dsimp only [hermiteSeries, Cn, G1]; rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c hc => ?_
      have hδ := fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm
      rw [← mul_assoc, ← Polynomial.C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hδ),
        Polynomial.C_1, one_mul]
    rw [hser, Polynomial.coeff_C_mul]
  let Ce : ℂ := ∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ e c
  let F_S : ℂ[X] := ∏ c ∈ Finset.univ.erase j, (1 + C (x c) * X) ^ e c
  have hF_deg : F_S.natDegree ≤ L := by
    refine (Polynomial.natDegree_prod_le _ _).trans (hsum_erase_e ▸ Finset.sum_le_sum fun c _ => ?_)
    have hlin : (1 + C (x c) * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact Polynomial.natDegree_pow_le.trans (by nlinarith)
  have hpi_eq : (piPoly m b).comp (X + C (j : ℂ)) = C Ce * X ^ nEff * F_S := by
    rw [piPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    have hprod_eq : ∏ c ∈ Finset.univ.erase j, (X + C (j : ℂ) - C (c : ℂ)) ^ e c = C Ce * F_S := by
      dsimp only [Ce, F_S]; rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c hc => ?_
      have hδ := fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm
      rw [map_pow, ← mul_pow]; congr 1; dsimp only [x]
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hδ, Polynomial.C_1,
        one_mul, map_sub]; ring
    change X ^ nEff * ∏ c ∈ Finset.univ.erase j, (X + C (j : ℂ) - C (c : ℂ)) ^ e c = _
    rw [hprod_eq]; ring
  have hN_coeff : ∀ q ≤ L, (mahlerN m j b).coeff (L - q) =
      (m b : ℂ) * Ce * (((nEff + q).factorial : ℕ) : ℂ) * F_S.coeff q := fun q hq => by
    rw [coeff_mahlerN m j b (by omega : L - q < Mtot), show Mtot - 1 - (L - q) = nEff + q by omega,
      hpi_eq, mul_assoc (C Ce), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      if_pos (by omega), show nEff + q - nEff = q by omega]; ring
  have hM_deg : (hermiteM m a j).natDegree ≤ mEff := by
    have h1 := hermiteM_natDegree_le m hm a j; dsimp only [mEff, n]
    by_cases hja : j = a <;> simp [hja] at h1 ⊢ <;> omega
  have hN_deg : (mahlerN m j b).natDegree ≤ L := by
    have h2 := mahlerN_natDegree_le m hm j b; have hmj := hm j; have hle := fin_le_sum m j
    dsimp only [L, nEff, e, Mtot]
    by_cases hjb : j = b
    · rw [if_pos hjb] at h2 ⊢; omega
    · rw [if_neg hjb] at h2 ⊢; omega
  have hP_coeff : ∀ p : ℕ, (P_ST.coeff p).coeff (s - p) = F_S.coeff (s - p) * G1.coeff p :=
    fun p => by
    rw [show P_ST = C F_S * liftT G1 by dsimp only [P_ST, F_S, G1]; rw [← map_prod],
      Polynomial.coeff_C_mul, liftT_coeff, Polynomial.coeff_mul_C]
  set r : ℕ := mEff + L - s
  rw [Polynomial.coeff_mul, hpHomogEval, Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := fun ij => ij.1 ≤ mEff ∧ ij.2 ≤ L) fun ij _ hne =>
    ⟨by by_contra h; exact hne (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hM_deg (by omega)), zero_mul]),
     by by_contra h; exact hne (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt hN_deg (by omega)), mul_zero])⟩]
  rw [← Finset.sum_filter_of_ne (p := fun p => p ≤ mEff ∧ s - p ≤ L) fun p _ hne =>
    ⟨by by_contra h; exact hne (by simp [h]),
     by by_contra h; exact hne (by
       rw [hP_coeff p, Polynomial.coeff_eq_zero_of_natDegree_lt
         (lt_of_le_of_lt hF_deg (by omega)), zero_mul, zero_mul, mul_zero])⟩]
  refine Finset.sum_nbij' (fun ij => mEff - ij.1) (fun p => (mEff - p, L - (s - p)))
    (fun ij hij => by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hij ⊢; omega)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hp ⊢; omega)
    (fun ij hij => by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      exact Prod.ext (by omega) (by omega))
    (fun p hp => by simp only [Finset.mem_filter] at hp; omega) fun ij hij => ?_
  rcases Finset.mem_filter.mp hij with ⟨ha, h1, h2⟩; have := Finset.mem_antidiagonal.mp ha
  set p := mEff - ij.1
  rw [show ij.1 = mEff - p by omega, show ij.2 = L - (s - p) by omega, hM_coeff p (by omega),
    hN_coeff (s - p) (by omega), hP_coeff p, if_pos (by omega)]
  dsimp only [C_prod]; ring

private lemma coeff_one_add_mul_X_pow (g : ℝ[X]) (D a b : ℕ) :
    (((1 + C g * X) ^ D).coeff a).coeff b = (D.choose a : ℝ) * (g ^ a).coeff b := by
  have h1 : ((1 + C g * X) ^ D).coeff a = C (D.choose a : ℝ) * g ^ a := by
    rw [add_comm (1 : ℝ[X][X]), add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (D + 1),
        ((C g * X) ^ i * 1 ^ (D - i) * (D.choose i : ℝ[X][X])).coeff a =
          if a = i then C (D.choose i : ℝ) * g ^ i else 0 := fun i _ => by
      rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
        show (D.choose i : ℝ[X][X]) = C (C (D.choose i : ℝ)) by simp,
        mul_right_comm (C (g ^ i)), ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
        mul_comm (g ^ i)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; split_ifs with ha
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.mp ha; omega)]; simp
  rw [h1, Polynomial.coeff_C_mul]

private lemma isMajorized_factorUT_prod {d : ℕ} (j : Fin (d + 1)) (e : Fin (d + 1) → ℕ) (K : ℕ) :
    IsMajorized (∏ c ∈ Finset.univ.erase j, factorUT (((j : ℂ) - (c : ℂ))⁻¹) K ^ e c)
      ((1 + C (geomPoly K) * X) ^ (∑ c ∈ Finset.univ.erase j, e c)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact isMajorized_prod _ _ _ fun c hc =>
    isMajorized_pow (isMajorized_factorUT (norm_inv_sub_nat_le_one (Finset.ne_of_mem_erase hc)) K) _

private lemma majorant_prod_coeff_bound {d : ℕ} (j : Fin (d + 1)) (e : Fin (d + 1) → ℕ)
    (K a' b' : ℕ) :
    ‖((∏ c ∈ Finset.univ.erase j, factorUT (((j : ℂ) - (c : ℂ))⁻¹) K ^ e c).coeff a').coeff b'‖ ≤
      if a' = 0 then (if b' = 0 then 1 else 0)
      else ((∑ c ∈ Finset.univ.erase j, e c).choose a' : ℝ) *
        (((a' + b' - 1).choose b' : ℕ) : ℝ) := by
  have hle := isMajorized_factorUT_prod j e K a' b'
  rw [coeff_one_add_mul_X_pow] at hle; refine hle.trans ?_
  by_cases ha0 : a' = 0
  · subst ha0; simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    rcases b' with _ | b' <;> simp [Polynomial.coeff_one]
  · rw [if_neg ha0]
    exact mul_le_mul_of_nonneg_left (coeff_geomPoly_pow_le (Nat.pos_of_ne_zero ha0))
      (Nat.cast_nonneg _)

private lemma majorant_prod_mul_geom_coeff_bound {d : ℕ} (j c0 : Fin (d + 1)) (hc0 : c0 ≠ j)
    (e : Fin (d + 1) → ℕ) (K a' b' : ℕ) :
    ‖((C (geomPolyC (((j : ℂ) - (c0 : ℂ))⁻¹) K) *
        ∏ c ∈ Finset.univ.erase j, factorUT (((j : ℂ) - (c : ℂ))⁻¹) K ^ e c).coeff a').coeff b'‖ ≤
      ((∑ c ∈ Finset.univ.erase j, e c).choose a' : ℝ) * (((a' + b').choose b' : ℕ) : ℝ) := by
  have hle := isMajorized_mul (isMajorized_geomPolyC (norm_inv_sub_nat_le_one hc0) K)
    (isMajorized_factorUT_prod j e K) a' b'
  rw [Polynomial.coeff_C_mul] at hle
  have ha1 : (((1 + C (geomPoly K) * X) ^ (∑ c ∈ Finset.univ.erase j, e c)).coeff a') =
      C (((∑ c ∈ Finset.univ.erase j, e c).choose a' : ℕ) : ℝ) * geomPoly K ^ a' := by
    ext b; rw [coeff_one_add_mul_X_pow, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_C_mul, ha1,
    show geomPoly K * (C (((∑ c ∈ Finset.univ.erase j, e c).choose a' : ℕ) : ℝ) * geomPoly K ^ a') =
      C (((∑ c ∈ Finset.univ.erase j, e c).choose a' : ℕ) : ℝ) * geomPoly K ^ (a' + 1) by
      rw [pow_succ]; ring, Polynomial.coeff_C_mul] at hle
  rw [Polynomial.coeff_C_mul]
  exact hle.trans (mul_le_mul_of_nonneg_left
    (by simpa only [show a' + 1 + b' - 1 = a' + b' by omega] using
      coeff_geomPoly_pow_le (M := K) (p := a' + 1) (b := b') (by omega))
    (Nat.cast_nonneg _))

private lemma hermiteM_diag_mul_mahlerN_coeff_eq_substUT {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ ∑ c, m c) :
    let Q_UT : ℂ[X][X] :=
      ∏ c ∈ Finset.univ.erase j, factorUT (((j : ℂ) - (c : ℂ))⁻¹) (m j + 1) ^ m c
    (hermiteM m j j * mahlerN m j j).coeff ((∑ c, m c) - k) =
      (m j : ℂ) * ∑ a' ∈ Finset.range (k + 1), ((Q_UT.coeff a').coeff (k - a')) *
        ((-1 : ℂ) ^ a' * (((k - 1).factorial : ℕ) : ℂ) *
          if a' ≤ k - 1 then (((m j - 1).choose (k - 1 - a') : ℕ) : ℂ) else 0) := by
  intro Q_UT; have hmj := hm j; have hle := fin_le_sum m j
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm j j j k (by simp; omega)
  simp only [↓reduceIte, Nat.add_sub_cancel] at heq
  rw [show m j + ((∑ c, m c) - 1 - (m j - 1)) - k = (∑ c, m c) - k by omega] at heq; rw [heq]
  have hC_prod :
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ (m c + if c = j then 1 else 0)) *
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ (m c - if c = j then 1 else 0)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun c hc => by
      have hcb := Finset.ne_of_mem_erase hc
      simp only [if_neg hcb, add_zero, Nat.sub_zero, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (fin_coe_sub_ne_zero hcb.symm))]
  have hcong : ∀ p ≤ m j, (substUT Q_UT).coeff p =
      ((∏ c ∈ Finset.univ.erase j,
          C ((1 + C (((j : ℂ) - (c : ℂ))⁻¹) * X) ^ (m c - if c = j then 1 else 0))) *
        liftT (∏ c ∈ Finset.univ.erase j, C (((j : ℂ) - (c : ℂ)) ^ (m c + if c = j then 1 else 0)) *
          hermiteInvSer ((j : ℂ) - (c : ℂ)) (m c + if c = j then 1 else 0) (m j + 1))).coeff p := by
    intro p hp
    have h1 := hermiteM_mul_mahlerN_cong_substUT m hm j j j 1
      (fun c hc => by simp [Finset.ne_of_mem_erase hc])
      (fun r _ => by
        rw [Finset.prod_eq_one fun c hc => by simp [Finset.ne_of_mem_erase hc], mul_one,
          Polynomial.coeff_one])
      p (by simp; omega)
    have hQ : C (1 : ℂ[X]) * ∏ c ∈ Finset.univ.erase j,
        factorUT (((j : ℂ) - (c : ℂ))⁻¹) (m j + if j = j then 1 else 0) ^
          (m c - if c = j then 1 else 0) = Q_UT := by
      rw [Polynomial.C_1, one_mul, if_pos rfl]
      exact Finset.prod_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
    dsimp only at h1; rw [hQ] at h1; simpa using h1
  rw [hC_prod, mul_one, ← hpHomogEval_congr_mod hcong, hpHomogEval_substUT Q_UT (by omega),
    show m j - 1 + k - m j = k - 1 by omega]

private lemma hermiteM_diag_mul_mahlerN_sub_one {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) :
    (hermiteM m j j * mahlerN m j j).coeff ((∑ c, m c) - 1) = 0 := by
  have hMtot : 1 ≤ ∑ c, m c := fin_sum_pos hm
  rw [hermiteM_diag_mul_mahlerN_coeff_eq_substUT m hm j le_rfl hMtot,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : ‖((∏ c ∈ Finset.univ.erase j,
      factorUT (((j : ℂ) - (c : ℂ))⁻¹) (m j + 1) ^ m c).coeff 0).coeff 1‖ ≤ 0 := by
    simpa using majorant_prod_coeff_bound j m (m j + 1) 0 1
  simp [norm_le_zero_iff.mp h0]

private lemma hermiteM_diag_mul_mahlerN_coeff_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {k : ℕ} (hk2 : 2 ≤ k) (hkM : k ≤ ∑ c, m c) :
    ‖(hermiteM m j j * mahlerN m j j).coeff ((∑ c, m c) - k)‖ ≤
      (3 / 32 : ℝ) * (2 * ((∑ c, m c : ℕ) : ℝ)) ^ k := by
  have hmj := hm j
  rw [hermiteM_diag_mul_mahlerN_coeff_eq_substUT m hm j (by omega) hkM, Finset.mul_sum,
    Finset.sum_range_succ, if_neg (by omega : ¬ k ≤ k - 1), mul_zero, mul_zero, mul_zero, add_zero]
  set Q_UT : ℂ[X][X] := ∏ c ∈ Finset.univ.erase j, factorUT (((j : ℂ) - (c : ℂ))⁻¹) (m j + 1) ^ m c
  set D_j : ℕ := ∑ c ∈ Finset.univ.erase j, m c
  have hDM : D_j + m j = ∑ c, m c := Finset.sum_erase_add _ m (Finset.mem_univ j)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a' ha' => ?_).trans
    ((diag_comb_sum_le hk2).trans_eq (by rw [hDM])))
  have hak : a' < k := Finset.mem_range.mp ha'; rw [if_pos (by omega : a' ≤ k - 1)]
  by_cases ha0 : a' = 0
  · subst ha0; rw [if_pos rfl]
    have hb : ‖(Q_UT.coeff 0).coeff k‖ ≤ 0 := by
      simpa [show k ≠ 0 by omega] using majorant_prod_coeff_bound j m (m j + 1) 0 k
    simp [norm_le_zero_iff.mp hb]
  · rw [if_neg ha0]
    have hb_maj : ‖(Q_UT.coeff a').coeff (k - a')‖ ≤
        (D_j.choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ) := by
      have hb := majorant_prod_coeff_bound j m (m j + 1) a' (k - a')
      simp only [ha0, ↓reduceIte, show a' + (k - a') - 1 = k - 1 by omega] at hb
      rwa [show (k - 1).choose (k - a') = (k - 1).choose (a' - 1) by
        rw [← Nat.choose_symm (by omega : k - a' ≤ k - 1), show k - 1 - (k - a') = a' - 1 by omega]]
        at hb
    have hm_ch : (m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ) ≤
        (m j : ℝ) ^ (k - a') / (((k - a' - 1).factorial : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : m j * (m j - 1).choose (k - 1 - a') * (k - a' - 1).factorial =
          (m j).choose (k - a') * (k - a').factorial := by
        have hs := Nat.add_one_mul_choose_eq (m j - 1) (k - 1 - a')
        rw [show m j - 1 + 1 = m j by omega, show k - 1 - a' + 1 = k - a' by omega] at hs
        rw [hs, mul_assoc, Nat.mul_factorial_pred (by omega : k - a' ≠ 0)]
      exact (by exact_mod_cast h1 : (m j : ℝ) * _ * _ = _).trans_le
        (choose_mul_factorial_le_pow (m j) (k - a'))
    have hD_ch : ((D_j.choose a' : ℕ) : ℝ) ≤ (D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (choose_mul_factorial_le_pow D_j a')
    have hfac_eq : ((k - 1).factorial : ℝ) = (((k - 1).choose a' : ℕ) : ℝ) *
        ((a'.factorial : ℕ) : ℝ) * (((k - a' - 1).factorial : ℕ) : ℝ) := by
      have hs := Nat.choose_mul_factorial_mul_factorial (by omega : a' ≤ k - 1)
      rw [show k - 1 - a' = k - a' - 1 by omega] at hs; exact_mod_cast hs.symm
    simp only [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc (m j : ℝ) * (‖(Q_UT.coeff a').coeff (k - a')‖ *
          ((((k - 1).factorial : ℕ) : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ)))
        = ‖(Q_UT.coeff a').coeff (k - a')‖ * (((k - 1).factorial : ℕ) : ℝ) *
            ((m j : ℝ) * (((m j - 1).choose (k - 1 - a') : ℕ) : ℝ)) := by ring
      _ ≤ (((D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ)) * ((k - 1).choose (a' - 1) : ℝ)) *
            (((k - 1).factorial : ℕ) : ℝ) *
            ((m j : ℝ) ^ (k - a') / (((k - a' - 1).factorial : ℕ) : ℝ)) := by
          have hb' := hb_maj.trans (mul_le_mul_of_nonneg_right hD_ch (by positivity)); gcongr
      _ = ((k - 1).choose a' : ℝ) * ((k - 1).choose (a' - 1) : ℝ) *
            (D_j : ℝ) ^ a' * (m j : ℝ) ^ (k - a') := by
          rw [hfac_eq]
          field_simp [show ((a'.factorial : ℕ) : ℝ) ≠ 0 by positivity,
            show (((k - a' - 1).factorial : ℕ) : ℝ) ≠ 0 by positivity]

private lemma hermiteM_single_extra_coeff_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {a j b c0 : Fin (d + 1)} (hc0 : c0 ≠ j)
    (hcase : (a = j ∧ b = c0) ∨ (a = c0 ∧ b = j)) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ ∑ c, m c) :
    ‖(hermiteM m a j * mahlerN m j b).coeff ((∑ c, m c) - k)‖ ≤
      (m b : ℝ) / |(j : ℝ) - (c0 : ℝ)| * (2 * ((∑ c, m c : ℕ) : ℝ)) ^ (k - 1) := by
  set n : Fin (d + 1) → ℕ := fun c => m c + if c = a then 1 else 0
  set e : Fin (d + 1) → ℕ := fun c => m c - if c = b then 1 else 0
  set x : Fin (d + 1) → ℂ := fun c => ((j : ℂ) - (c : ℂ))⁻¹
  set K : ℕ := n j
  have hmj := hm j; have hmc0 := hm c0
  have h2m : m j + m c0 ≤ ∑ c, m c :=
    Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ c0) hc0.symm
  have hnj : 1 ≤ n j := by dsimp [n]; omega
  have heff : n j - 1 = e j ∧ e j ≤ m j ∧ e j < ∑ c, m c := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n, e, hc0.symm] <;> omega
  obtain ⟨heff1, heff2, heff3⟩ := heff
  have hdiff : ∀ c ∈ Finset.univ.erase j, e c ≤ n c ∧ e c ≤ m c ∧
      n c - e c = if c = c0 then 1 else 0 := fun c hc => by
    have hcj := Finset.ne_of_mem_erase hc; have hmc := hm c
    by_cases hcc : c = c0 <;> rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [n, e, ha, hb, if_neg hcj, if_pos hcc]; omega
    · simp only [n, e, ha, hb, if_neg hcj, if_pos hcc]; omega
    · simp only [n, e, ha, hb, if_neg hcj, if_neg hcc]; omega
    · simp only [n, e, ha, hb, if_neg hcj, if_neg hcc]; omega
  have heq := hermiteM_mul_mahlerN_coeff_eq m hm a j b (k - 1)
    (by change k - 1 ≤ n j - 1 + ((∑ c, m c) - 1 - e j); omega)
  rw [show n j - 1 + ((∑ c, m c) - 1 - e j) - (k - 1) = (∑ c, m c) - k by omega] at heq
  set Q_UT : ℂ[X][X] := C (geomPolyC (x c0) K) * ∏ c ∈ Finset.univ.erase j, factorUT (x c) K ^ e c
  have hC : (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ))⁻¹ ^ n c) *
      (∏ c ∈ Finset.univ.erase j, ((j : ℂ) - (c : ℂ)) ^ e c) = ((j : ℂ) - (c0 : ℂ))⁻¹ := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_single c0]
    · have hc0m : c0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c0⟩
      have ⟨hle, _, hd⟩ := hdiff c0 hc0m; rw [if_pos rfl] at hd
      have hδ := fin_coe_sub_ne_zero hc0.symm
      rw [inv_pow, show n c0 = e c0 + 1 by omega, pow_succ]
      field_simp [pow_ne_zero (e c0) hδ, hδ]
    · intro c hc hcc; have ⟨hle, _, hd⟩ := hdiff c hc; rw [if_neg hcc] at hd
      rw [show n c = e c by omega, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm))]
    · exact fun h => absurd (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c0⟩) h
  have hcong : ∀ p ≤ n j - 1, (substUT Q_UT).coeff p =
      ((∏ c ∈ Finset.univ.erase j, C ((1 + C (x c) * X) ^ e c)) *
        liftT (∏ c ∈ Finset.univ.erase j,
          C (((j : ℂ) - (c : ℂ)) ^ n c) * hermiteInvSer ((j : ℂ) - (c : ℂ)) (n c) K)).coeff p := by
    intro p hp
    have hopt : ∀ r < K, (geomPolyC (x c0) K *
        ∏ c ∈ Finset.univ.erase j, (1 + C (x c) * X) ^ (n c - e c)).coeff r =
        if r = 0 then 1 else 0 := fun r hr => by
      have hc0m : c0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c0⟩
      rw [Finset.prod_eq_single c0 (fun c hc hcc => by rw [(hdiff c hc).2.2, if_neg hcc, pow_zero])
        (fun h => absurd hc0m h), (hdiff c0 hc0m).2.2, if_pos rfl, pow_one, mul_comm]
      exact one_add_mul_geomPolyC (x c0) K hr
    exact hermiteM_mul_mahlerN_cong_substUT m hm a j b (geomPolyC (x c0) K)
      (fun c hc => (hdiff c hc).1) hopt p (by change p < n j; omega)
  rw [heq, hC, ← hpHomogEval_congr_mod hcong, norm_mul, norm_mul, Complex.norm_natCast, norm_inv,
    show ‖(j : ℂ) - (c0 : ℂ)‖ = |(j : ℝ) - (c0 : ℝ)| by
      rw [show (j : ℂ) - (c0 : ℂ) = (((j : ℝ) - (c0 : ℝ) : ℝ) : ℂ) by simp, Complex.norm_real,
        Real.norm_eq_abs], div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set s : ℕ := k - 1; set D_j : ℕ := ∑ c ∈ Finset.univ.erase j, m c
  have hDe_le : ∑ c ∈ Finset.univ.erase j, e c ≤ D_j :=
    Finset.sum_le_sum fun c hc => (hdiff c hc).2.1
  have hDM : D_j + m j = ∑ c, m c := Finset.sum_erase_add _ m (Finset.mem_univ j)
  rw [heff1, show (fun c => m c - if c = b then 1 else 0) j = e j from rfl,
    hpHomogEval_substUT Q_UT (by omega)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a' ha' => ?_).trans
    ((offdiag_comb_sum_le s D_j (m j)).trans_eq (by rw [hDM])))
  have has : a' ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
  rw [show e j + s - e j = s by omega, if_pos has]
  have hb_maj : ‖(Q_UT.coeff a').coeff (s - a')‖ ≤
      ((D_j.choose a' : ℕ) : ℝ) * ((s.choose a' : ℕ) : ℝ) := by
    refine (majorant_prod_mul_geom_coeff_bound j c0 hc0 e K a' (s - a')).trans ?_
    rw [show a' + (s - a') = s by omega, Nat.choose_symm has]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose a' hDe_le))
      (Nat.cast_nonneg _)
  have hD_ch : ((D_j.choose a' : ℕ) : ℝ) ≤ (D_j : ℝ) ^ a' / ((a'.factorial : ℕ) : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (choose_mul_factorial_le_pow D_j a')
  have hm_ch : (((e j).choose (s - a') : ℕ) : ℝ) ≤
      (m j : ℝ) ^ (s - a') / (((s - a').factorial : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (Nat.choose_le_choose _ heff2)).trans
      ((le_div_iff₀ (by positivity)).mpr (choose_mul_factorial_le_pow (m j) (s - a')))
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  refine (mul_le_mul (hb_maj.trans (mul_le_mul_of_nonneg_right hD_ch (by positivity)))
    (mul_le_mul_of_nonneg_left hm_ch (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [show ((s.factorial : ℕ) : ℝ) = ((s.choose a' : ℕ) : ℝ) * ((a'.factorial : ℕ) : ℝ) *
      (((s - a').factorial : ℕ) : ℝ) by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial has).symm]
  field_simp [show ((a'.factorial : ℕ) : ℝ) ≠ 0 by positivity,
    show (((s - a').factorial : ℕ) : ℝ) ≠ 0 by positivity]

/-! ## Section 5: Zero-Free Exterior and Circle Product/Ratio Bounds (`Corollary A.4`) -/

private lemma real_geom_sum_range_shift_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ (k + s) ≤ q ^ s / (1 - q) := by
  have hid : (1 - q) * ∑ k ∈ Finset.range n, q ^ (k + s) = q ^ s * (1 - q ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_add, pow_add]; ring
  rw [le_div_iff₀' (sub_pos.mpr hq1), hid]
  nlinarith [pow_nonneg hq0 n, pow_nonneg hq0 s]

private lemma eval_div_pow_eq_sum_sub {P : ℂ[X]} {M : ℕ} (hdeg : P.natDegree ≤ M)
    {z : ℂ} (hz : z ≠ 0) :
    P.eval z / z ^ M = ∑ k ∈ Finset.range (M + 1), P.coeff (M - k) / z ^ k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_div,
    ← Finset.sum_range_reflect (fun k => P.coeff k * z ^ k / z ^ M) (M + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel,
    show z ^ M = z ^ (M - k) * z ^ k by rw [← pow_add, Nat.sub_add_cancel hkM]]
  field_simp [pow_ne_zero k hz, pow_ne_zero (M - k) hz]

private lemma poly_div_pow_norm_le_of_coeff_bound {P : ℂ[X]} {M : ℕ} (hM : 1 ≤ M)
    (hdeg : P.natDegree ≤ M - 1) {K r : ℝ} (hK : 0 ≤ K) (hr : 2 < r)
    (hcoeff : ∀ k, 1 ≤ k → k ≤ M → ‖P.coeff (M - k)‖ ≤ K * (2 * (M : ℝ)) ^ (k - 1))
    {z : ℂ} (hz : r * (M : ℝ) ≤ ‖z‖) :
    ‖P.eval z / z ^ M‖ ≤ (1 / (r - 2) : ℝ) * (K / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrM : 0 < r * (M : ℝ) := by positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hrM.trans_le hz)
  rw [eval_div_pow_eq_sum_sub (hdeg.trans (Nat.sub_le M 1)) hz0, Finset.sum_range_succ',
    Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < M),
    zero_div, add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range M,
      ‖P.coeff (M - (k + 1)) / z ^ (k + 1)‖ ≤ (K / (2 * (M : ℝ))) * (2 / r) ^ (k + 1) :=
      fun k hk => by
    have hc := hcoeff (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel] at hc; rw [norm_div, norm_pow]
    calc ‖P.coeff (M - (k + 1))‖ / ‖z‖ ^ (k + 1)
        ≤ (K * (2 * (M : ℝ)) ^ k) / (r * (M : ℝ)) ^ (k + 1) :=
          div_le_div₀ (by positivity) hc (by positivity) (pow_le_pow_left₀ hrM.le hz (k + 1))
      _ = (K / (2 * (M : ℝ))) * (2 / r) ^ (k + 1) := by
          rw [div_pow, mul_pow, mul_pow, pow_succ (2 : ℝ) k, pow_succ r k, pow_succ (M : ℝ) k]
          field_simp [show r ≠ 0 by linarith, hMpos.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (real_geom_sum_range_shift_le (by positivity) ((div_lt_one (by linarith)).mpr hr) 1 M)
    (by positivity)).trans_eq ?_
  field_simp [show r ≠ 0 by linarith, show r - 2 ≠ 0 by linarith, hMpos.ne']

private lemma hermiteM_diag_mul_mahlerN_div_sub_one_norm_le {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r : ℝ} (hr : 2 < r)
    {z : ℂ} (hz : r * ((∑ c, m c : ℕ) : ℝ) ≤ ‖z‖) :
    ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c) - 1‖ ≤
      (3 / 8 : ℝ) / (r * (r - 2)) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot := fin_sum_pos hm
  have hMpos : (0 : ℝ) < (Mtot : ℝ) := Nat.cast_pos.mpr hMtot
  have hrM : 0 < r * (Mtot : ℝ) := by positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hrM.trans_le hz)
  set P : ℂ[X] := hermiteM m j j * mahlerN m j j
  have hdeg : P.natDegree ≤ Mtot := by
    simpa [P, Mtot] using natDegree_hermiteM_mul_mahlerN_le m hm j j j
  rw [← Polynomial.eval_mul, eval_div_pow_eq_sum_sub hdeg hz0, Finset.sum_range_succ',
    Nat.sub_zero, pow_zero, div_one, hermiteM_diag_mul_mahlerN_leading m hm j, add_sub_cancel_right,
    show Mtot = (Mtot - 1) + 1 by omega, Finset.sum_range_succ', Nat.zero_add,
    show Mtot - 1 + 1 - 1 = Mtot - 1 by omega, hermiteM_diag_mul_mahlerN_sub_one m hm j,
    zero_div, add_zero]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (Mtot - 1),
      ‖P.coeff (Mtot - 1 + 1 - (k + 1 + 1)) / z ^ (k + 1 + 1)‖ ≤
        (3 / 32 : ℝ) * (2 / r) ^ (k + 2) := by
    intro k hk; have hkM : k + 2 ≤ Mtot := by have := Finset.mem_range.mp hk; omega
    rw [show Mtot - 1 + 1 - (k + 1 + 1) = Mtot - (k + 2) by omega,
      show k + 1 + 1 = k + 2 by omega, norm_div, norm_pow]
    calc ‖P.coeff (Mtot - (k + 2))‖ / ‖z‖ ^ (k + 2)
        ≤ ((3 / 32 : ℝ) * (2 * (Mtot : ℝ)) ^ (k + 2)) / (r * (Mtot : ℝ)) ^ (k + 2) :=
          div_le_div₀ (by positivity)
            (hermiteM_diag_mul_mahlerN_coeff_norm_le m hm j (by omega) hkM)
            (by positivity) (pow_le_pow_left₀ hrM.le hz (k + 2))
      _ = (3 / 32 : ℝ) * (2 / r) ^ (k + 2) := by
          rw [div_pow, mul_pow, mul_pow]; field_simp [show r ≠ 0 by linarith, hMpos.ne']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (real_geom_sum_range_shift_le (by positivity) ((div_lt_one (by linarith)).mpr hr) 2 (Mtot - 1))
    (by norm_num)).trans_eq ?_
  field_simp [show r ≠ 0 by linarith, show r - 2 ≠ 0 by linarith]; ring

/-- Outer-contour diagonal upper bound `1 + (3 / 8) / (r0 * (r0 - 2))` for `r0 > 2`. -/
noncomputable def hpDiagUb (r0 : ℝ) : ℝ := 1 + (3 / 8 : ℝ) / (r0 * (r0 - 2))

/-- Outer-contour off-diagonal decay factor `1 / (r0 - 2)` for `r0 > 2`. -/
noncomputable def hpOffdiagC (r0 : ℝ) : ℝ := 1 / (r0 - 2)

/-- Inner-contour Hermite ratio constant `(1 / (r1 - 2)) / (1 - (3 / 8) / (r1 * (r1 - 2)))`. -/
noncomputable def hpRatioC (r1 : ℝ) : ℝ :=
  (1 / (r1 - 2)) / (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)))

private lemma hermiteM_diag_mul_mahlerN_exterior_lower {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r1 : ℝ} (hr1 : 2 < r1) {w : ℂ}
    (hw : r1 * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (1 - (3 / 8 : ℝ) / (r1 * (r1 - 2))) * ‖w‖ ^ (∑ c, m c) ≤
      ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w‖ := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j hr1 hw
  have h1 : 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) ≤
      ‖(hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c)‖ := by
    have hsub := norm_sub_le ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c))
      ((hermiteM m j j).eval w * (mahlerN m j j).eval w / w ^ (∑ c, m c) - 1)
    simp only [sub_sub_cancel, norm_one] at hsub; linarith
  have hw_pos : 0 < ‖w‖ :=
    lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr (fin_sum_pos hm))) hw
  rw [norm_div, norm_pow] at h1
  exact (le_div_iff₀ (pow_pos hw_pos _)).mp h1

private lemma hermiteM_mahlerN_diag_ne_zero_exterior {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r1 : ℝ} (hr1 : 2 < r1)
    (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) {w : ℂ} (hw : r1 * ((∑ c, m c : ℕ) : ℝ) ≤ ‖w‖) :
    (hermiteM m j j).eval w ≠ 0 ∧ (mahlerN m j j).eval w ≠ 0 := by
  have hlow := hermiteM_diag_mul_mahlerN_exterior_lower m hm j hr1 hw
  have hw_pos : 0 < ‖w‖ :=
    lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr (fin_sum_pos hm))) hw
  have hnum_pos : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by nlinarith)]; exact hr1_lb
  exact mul_ne_zero_iff.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow))

private lemma hermiteM_diag_mul_mahlerN_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (j : Fin (d + 1)) {r0 : ℝ} (hr0 : 2 < r0) {z : ℂ}
    (hz : ‖z‖ = r0 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)‖ ≤ hpDiagUb r0 := by
  have hb := hermiteM_diag_mul_mahlerN_div_sub_one_norm_le m hm j hr0 hz.ge
  have htri := norm_le_norm_sub_add
    ((hermiteM m j j).eval z * (mahlerN m j j).eval z / z ^ (∑ c, m c)) 1
  rw [norm_one] at htri; dsimp only [hpDiagUb]; linarith

private lemma hermiteM_offdiag_mul_mahlerN_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {j a : Fin (d + 1)} (hja : j ≠ a) {r0 : ℝ} (hr0 : 2 < r0) {z : ℂ}
    (hz : ‖z‖ = r0 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ (∑ c, m c)‖ ≤
      hpOffdiagC r0 * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  have hdeg : (hermiteM m j j * mahlerN m j a).natDegree ≤ (∑ c, m c) - 1 := by
    simpa [if_neg hja] using natDegree_hermiteM_mul_mahlerN_le m hm j j a
  have hb := poly_div_pow_norm_le_of_coeff_bound (fin_sum_pos hm) hdeg (by positivity) hr0
    (fun _ hk1 hkM =>
      hermiteM_single_extra_coeff_norm_le m hm hja.symm (.inl ⟨rfl, rfl⟩) hk1 hkM) hz.ge
  rw [Polynomial.eval_mul] at hb; exact hb.trans_eq (by rw [hpOffdiagC, div_div])

private lemma hermiteM_ratio_circle_upper {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) {a l : Fin (d + 1)} (hal : a ≠ l)
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) {w : ℂ}
    (hw : ‖w‖ = r1 * ((∑ c, m c : ℕ) : ℝ)) :
    ‖(hermiteM m a l).eval w / (hermiteM m l l).eval w‖ ≤
      hpRatioC r1 * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ))) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot := fin_sum_pos hm
  have hdeg : (hermiteM m a l * mahlerN m l l).natDegree ≤ Mtot - 1 := by
    simpa [Mtot, if_neg hal.symm] using natDegree_hermiteM_mul_mahlerN_le m hm a l l
  have hnum := poly_div_pow_norm_le_of_coeff_bound hMtot hdeg (by positivity) hr1
    (fun _ hk1 hkM => hermiteM_single_extra_coeff_norm_le m hm hal (.inr ⟨rfl, rfl⟩) hk1 hkM) hw.ge
  rw [Polynomial.eval_mul] at hnum
  obtain ⟨hQ0, hN0⟩ := hermiteM_mahlerN_diag_ne_zero_exterior m hm l hr1 hr1_lb hw.ge
  have hw_pos : 0 < ‖w‖ := hw ▸ (by have : 0 < r1 := lt_trans zero_lt_two hr1; positivity)
  have heq : (hermiteM m a l).eval w / (hermiteM m l l).eval w =
      ((hermiteM m a l).eval w * (mahlerN m l l).eval w / w ^ Mtot) /
        ((hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot) := by
    field_simp [hQ0, hN0, pow_ne_zero Mtot (norm_pos_iff.mp hw_pos)]
  have hden_pos : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by nlinarith)]; exact hr1_lb
  have hden_low : 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) ≤
      ‖(hermiteM m l l).eval w * (mahlerN m l l).eval w / w ^ Mtot‖ := by
    rw [norm_div, norm_pow]
    exact (le_div_iff₀ (pow_pos hw_pos Mtot)).mpr
      (hermiteM_diag_mul_mahlerN_exterior_lower m hm l hr1 hw.ge)
  rw [heq, norm_div]
  refine (div_le_div₀ (by positivity) hnum hden_pos hden_low).trans_eq ?_
  rw [hpRatioC, div_div]; ring

/-! ## Section 6: Exterior MMP, Eigenvalue Bound, and General Wronskian Stability -/

private lemma poly_nonzero_on_sphere_exists {P : ℂ[X]} (hP : P ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ w ∈ sphere (0 : ℂ) R, P.eval w ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hball : ∀ w ∈ ball (0 : ℂ) R, P.eval w = 0 := fun w hw => norm_le_zero_iff.mp <|
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball P.differentiable.diffContOnCl
      (fun z hz => by rw [frontier_ball 0 hR.ne'] at hz; simp [hnone z hz]) (subset_closure hw)
  refine hP (Polynomial.eq_of_infinite_eval_eq P 0
    (((Set.Ioo_infinite hR).image Complex.ofReal_injective.injOn).mono ?_))
  rintro _ ⟨x, hx, rfl⟩; change P.eval (x : ℂ) = (0 : ℂ[X]).eval (x : ℂ); rw [Polynomial.eval_zero]
  exact hball (x : ℂ) (mem_ball_zero_iff.mpr (by rw [Complex.norm_of_nonneg hx.1.le]; exact hx.2))

private lemma poly_exists_isMaxOn_sphere_ratio {d : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (l : Fin (d + 1)) (A : ℂ[X])
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) :
    ∃ w0 ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
      (∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
        ‖A.eval w / (hermiteM m l l).eval w‖ ≤ ‖A.eval w0 / (hermiteM m l l).eval w0‖) ∧
      (A ≠ 0 → 0 < ‖A.eval w0 / (hermiteM m l l).eval w0‖) := by
  have hMtot := fin_sum_pos hm; set ρ1 : ℝ := r1 * ((∑ c, m c : ℕ) : ℝ)
  have hρ1 : 0 < ρ1 := by have : 0 < r1 := lt_trans zero_lt_two hr1; positivity
  have hne_Q : ∀ w ∈ sphere (0 : ℂ) ρ1, (hermiteM m l l).eval w ≠ 0 := fun w hw =>
    (hermiteM_mahlerN_diag_ne_zero_exterior m hm l hr1 hr1_lb (mem_sphere_zero_iff_norm.mp hw).ge).1
  obtain ⟨w0, hw0, hmax⟩ := (isCompact_sphere 0 ρ1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hρ1.le)
    ((A.continuous.continuousOn.div (hermiteM m l l).continuous.continuousOn hne_Q).norm)
  refine ⟨w0, hw0, fun _ hw => hmax hw, fun hA0 => ?_⟩
  obtain ⟨w1, hw1, hAw1⟩ := poly_nonzero_on_sphere_exists hA0 hρ1
  exact lt_of_lt_of_le (norm_pos_iff.mpr (div_ne_zero hAw1 (hne_Q w1 hw1))) (hmax hw1)

private lemma exterior_mmp_ratio_le {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (l : Fin (d + 1)) (A : ℂ[X]) (hA : A.natDegree < m l)
    {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    {M : ℝ} (hM : ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
      ‖A.eval w / (hermiteM m l l).eval w‖ ≤ M)
    {z : ℂ} (hz : r1 * ((∑ c, m c : ℕ) : ℝ) < ‖z‖) :
    ‖A.eval z / (hermiteM m l l).eval z‖ ≤ (r1 * ((∑ c, m c : ℕ) : ℝ) / ‖z‖) * M := by
  have hMtot := fin_sum_pos hm; set ρ1 : ℝ := r1 * ((∑ c, m c : ℕ) : ℝ)
  have hρ1 : 0 < ρ1 := by have : 0 < r1 := lt_trans zero_lt_two hr1; positivity
  set Q : ℂ[X] := hermiteM m l l; have hml : 1 ≤ m l := hm l
  have hA_deg : A.natDegree ≤ m l - 1 := by omega
  have hQ_deg : Q.natDegree ≤ m l := by simpa [Q] using hermiteM_natDegree_le m hm l l
  set P1 : ℂ[X] := Polynomial.reflect (m l - 1) A; set Q1 : ℂ[X] := Polynomial.reflect (m l) Q
  let R : ℂ → ℂ := fun u => P1.eval u / Q1.eval u
  have href_eval : ∀ (k : ℕ) (f : ℂ[X]), f.natDegree ≤ k → ∀ z0 : ℂ, z0 ≠ 0 →
      (Polynomial.reflect k f).eval z0⁻¹ * z0 ^ k = f.eval z0 := fun k f hf z0 hz0 => by
    let _inst : Invertible z0 := invertibleOfNonzero hz0
    simpa [invOf_eq_inv] using Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z0 k f hf
  have hQ1_ne : ∀ u ∈ closedBall (0 : ℂ) ρ1⁻¹, Q1.eval u ≠ 0 := fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0; rw [← Polynomial.coeff_zero_eq_eval_zero]
      simp only [Q1, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le (m l)), tsub_zero,
        Q, coeff_hermiteM_diag]
      exact inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun c hc => pow_ne_zero _
          (fin_coe_sub_ne_zero (Finset.ne_of_mem_erase hc).symm)))
    · have hw_ge : ρ1 ≤ ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (le_inv_comm₀ (norm_pos_iff.mpr hu0) hρ1).mp (mem_closedBall_zero_iff.mp hu)
      have href := href_eval (m l) Q hQ_deg u⁻¹ (inv_ne_zero hu0); rw [inv_inv] at href
      intro h0; rw [h0, zero_mul] at href
      exact (hermiteM_mahlerN_diag_ne_zero_exterior m hm l hr1 hr1_lb hw_ge).1 href.symm
  have hR_dc : DiffContOnCl ℂ R (ball 0 ρ1⁻¹) :=
    ⟨fun u hu => (P1.differentiableAt.div Q1.differentiableAt
        (hQ1_ne u (ball_subset_closedBall hu))).differentiableWithinAt,
      by rw [closure_ball 0 (inv_pos.mpr hρ1).ne']
         exact P1.continuous.continuousOn.div Q1.continuous.continuousOn hQ1_ne⟩
  have hR_rel : ∀ z0 : ℂ, z0 ≠ 0 → R z0⁻¹ = z0 * (A.eval z0 / Q.eval z0) := fun z0 hz0 => by
    have hrefA : P1.eval z0⁻¹ * z0 ^ (m l - 1) = A.eval z0 := href_eval (m l - 1) A hA_deg z0 hz0
    have hrefQ : Q1.eval z0⁻¹ * z0 ^ (m l) = Q.eval z0 := href_eval (m l) Q hQ_deg z0 hz0
    by_cases hQz : Q.eval z0 = 0
    · rw [hQz] at hrefQ
      simp [R, hQz, (mul_eq_zero.mp hrefQ).resolve_right (pow_ne_zero _ hz0)]
    · have hQ1z : Q1.eval z0⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hrefQ; exact hQz hrefQ.symm
      rw [← hrefA, ← hrefQ, show z0 ^ (m l) = z0 ^ (m l - 1) * z0 by
        rw [← pow_succ, show m l - 1 + 1 = m l by omega]]
      dsimp only [R]; field_simp [hQ1z, pow_ne_zero (m l - 1) hz0, hz0]
  have hzpos : 0 < ‖z‖ := hρ1.trans hz
  have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hR_dc
    (fun u hu => by
      rw [frontier_ball 0 (inv_pos.mpr hρ1).ne', mem_sphere_zero_iff_norm] at hu
      have hu0 : u ≠ 0 := norm_pos_iff.mp (hu ▸ inv_pos.mpr hρ1)
      have hwnorm : ‖u⁻¹‖ = ρ1 := by rw [norm_inv, hu, inv_inv]
      have heq := hR_rel u⁻¹ (inv_ne_zero hu0); rw [inv_inv] at heq
      rw [heq, norm_mul, hwnorm]
      exact mul_le_mul_of_nonneg_left (hM u⁻¹ (mem_sphere_zero_iff_norm.mpr hwnorm)) hρ1.le)
    (by rw [closure_ball 0 (inv_pos.mpr hρ1).ne', mem_closedBall_zero_iff, norm_inv]
        exact ((inv_lt_inv₀ hzpos hρ1).mpr hz).le)
  rw [hR_rel z (norm_pos_iff.mp hzpos), norm_mul] at hmmp
  rw [show ρ1 / ‖z‖ * M = (ρ1 * M) / ‖z‖ by ring, le_div_iff₀' hzpos]; exact hmmp

private lemma multiset_prod_sub_one_norm_le (s : Multiset ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hs : ∀ ν ∈ s, ‖ν - 1‖ ≤ η) : ‖s.prod - 1‖ ≤ (1 + η) ^ s.card - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons ν t ih =>
    have hν := hs ν (Multiset.mem_cons_self ν t)
    have ht := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ,
      show ν * t.prod - 1 = (ν - 1) * (t.prod - 1) + (ν - 1) + (t.prod - 1) by ring]
    have h1 := norm_add_le ((ν - 1) * (t.prod - 1) + (ν - 1)) (t.prod - 1)
    have h2 := norm_add_le ((ν - 1) * (t.prod - 1)) (ν - 1)
    rw [norm_mul] at h2; nlinarith [norm_nonneg (t.prod - 1)]

private lemma norm_det_one_add_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) {η : ℝ} (hη : 0 ≤ η)
    (heig : ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → P *ᵥ v = μ • v → ‖μ‖ ≤ η) :
    ‖(1 + P).det - 1‖ ≤ (1 + η) ^ Fintype.card ι - 1 := by
  rw [Matrix.det_eq_prod_roots_charpoly (1 + P),
    ← Matrix.charpoly_natDegree_eq_dim (1 + P),
    (IsAlgClosed.splits (1 + P).charpoly).natDegree_eq_card_roots]
  refine multiset_prod_sub_one_norm_le _ hη fun ν hν => ?_
  have hroot : (1 + P).charpoly.IsRoot ν :=
    (Polynomial.mem_roots (Matrix.charpoly_monic (1 + P)).ne_zero).mp hν
  have hdet0 : (Matrix.scalar ι (ν - 1) - P).det = 0 := by
    have hev := Matrix.eval_charpoly (1 + P) ν; rw [hroot.eq_zero] at hev
    have hmat : Matrix.scalar ι ν - (1 + P) = Matrix.scalar ι (ν - 1) - P := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]; ring
    exact hmat ▸ hev.symm
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine heig (ν - 1) v hv0 (sub_eq_zero.mp ?_).symm
  rw [Matrix.sub_mulVec] at hmul
  convert hmul using 2; ext i; simp [Matrix.mulVec, Matrix.scalar_apply]

private noncomputable def hpF1BoundGen (r0 : ℝ) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (j a : Fin (d + 1)) : ℝ :=
  if j = a then hpDiagUb r0
  else hpOffdiagC r0 * ((m a : ℝ) / (|(j : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private noncomputable def hpF2BoundGen (r1 : ℝ) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (l a : Fin (d + 1)) : ℝ :=
  if a = l then (1 : ℝ)
  else hpRatioC r1 * ((m l : ℝ) / (|(l : ℝ) - (a : ℝ)| * ((∑ c, m c : ℕ) : ℝ)))

private lemma hp_consts_nonneg {r1 r0 : ℝ} (hr1 : 2 < r1)
    (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0) :
    0 ≤ hpDiagUb r0 ∧ 0 ≤ hpOffdiagC r0 ∧ 0 ≤ hpRatioC r1 ∧ 0 < r1 / (r0 - r1) := by
  have : 0 < r0 := by linarith
  have : 0 < r1 := by linarith
  have : 0 < r0 - 2 := by linarith
  have : 0 < r1 - 2 := by linarith
  have : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by nlinarith)]; exact hr1_lb
  exact ⟨by dsimp [hpDiagUb]; positivity, by dsimp [hpOffdiagC]; positivity,
    by dsimp [hpRatioC]; positivity, div_pos (by linarith) (sub_pos.mpr hr10)⟩

private lemma hpF1BoundGen_nonneg {r0 : ℝ} (hr0 : 2 < r0) {d : ℕ} (m : Fin (d + 1) → ℕ)
    (j a : Fin (d + 1)) : 0 ≤ hpF1BoundGen r0 m j a := by
  have : 0 < r0 - 2 := sub_pos.mpr hr0; have : 0 < r0 := by linarith
  dsimp only [hpF1BoundGen, hpDiagUb, hpOffdiagC]; split_ifs <;> positivity

private lemma hpF2BoundGen_nonneg {r1 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2))
    {d : ℕ} (m : Fin (d + 1) → ℕ) (l a : Fin (d + 1)) : 0 ≤ hpF2BoundGen r1 m l a := by
  have : 0 < r1 - 2 := sub_pos.mpr hr1; have : 0 < r1 := by linarith
  have : 0 < 1 - (3 / 8 : ℝ) / (r1 * (r1 - 2)) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hr1_lb
  dsimp only [hpF2BoundGen, hpRatioC]; split_ifs <;> positivity

private lemma master_contour_weighted_bound_gen {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    {r1 r0 : ℝ} (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (A B : Fin (d + 1) → ℂ[X]) (hA : ∀ j, (A j).natDegree < m j) (hB : ∀ j, (B j).natDegree < m j)
    (hA0 : A 0 = 0) (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 (r0 * ((∑ c, m c : ℕ) : ℝ))))
    (hΦ_bd : ∀ j, j ≠ 0 → ∀ z ∈ sphere (0 : ℂ) (r0 * ((∑ c, m c : ℕ) : ℝ)), ‖Φ j z‖ ≤ δ)
    (hcong : ∀ k < ∑ c, m c,
      iteratedDeriv k (fun z : ℂ =>
        ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
          ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0)
    (M : Fin (d + 1) → ℝ) (hM0 : ∀ j, j ≠ 0 → 0 ≤ M j)
    (hM_bd : ∀ j, j ≠ 0 → ∀ w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ)),
      ‖(A j).eval w / (hermiteM m j j).eval w‖ ≤ M j)
    {l : Fin (d + 1)} (hl : l ≠ 0) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) (r1 * ((∑ c, m c : ℕ) : ℝ))) :
    ‖(B l).eval w / (hermiteM m l l).eval w‖ ≤
      δ * (M l + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, M j *
        ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by
  set Mtot : ℕ := ∑ c, m c
  have hMtot : 1 ≤ Mtot := fin_sum_pos hm
  have hr0 : 2 < r0 := hr1.trans hr10; have hr1p : 0 < r1 := by linarith
  have hr0p : 0 < r0 := by linarith
  set ρ1 : ℝ := r1 * (Mtot : ℝ); set ρ0 : ℝ := r0 * (Mtot : ℝ)
  have hρ1 : 0 < ρ1 := by positivity
  have hρ0 : 0 < ρ0 := by positivity
  have hρ10 : ρ1 < ρ0 := mul_lt_mul_of_pos_right hr10 (by positivity)
  have hw_norm : ‖w‖ = ρ1 := mem_sphere_zero_iff_norm.mp hw
  have hQl0 : (hermiteM m l l).eval w ≠ 0 :=
    (hermiteM_mahlerN_diag_ne_zero_exterior m hm l hr1 hr1_lb hw_norm.ge).1
  have hΦ_cl : ∀ j : Fin (d + 1), ∀ z ∈ closedBall (0 : ℂ) ρ0, ‖Φ j z‖ ≤ δ := fun j z hz => by
    by_cases hj0 : j = 0
    · subst hj0; simpa [hΦ0] using hδ
    · rw [← closure_ball 0 hρ0.ne'] at hz
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hΦ_dc j hj0)
        (fun z' hz' => by rw [frontier_ball (0 : ℂ) hρ0.ne'] at hz'; exact hΦ_bd j hj0 z' hz') hz
  let F : Fin (d + 1) → ℂ → ℂ := fun j z => (A j).eval z * Φ j z
  have hF_dc : ∀ j, DiffContOnCl ℂ (F j) (ball 0 ρ0) := fun j => by
    by_cases hj0 : j = 0
    · subst hj0; simpa [F, hA0] using diffContOnCl_const (c := (0 : ℂ)) (s := ball (0 : ℂ) ρ0)
    · exact ⟨(A j).differentiable.differentiableOn.mul (hΦ_dc j hj0).differentiableOn,
        (A j).continuous.continuousOn.mul (hΦ_dc j hj0).continuousOn⟩
  have hid := master_contour_identity m hm hρ0 B hB F hF_dc hcong l
    (mem_ball_zero_iff.mpr (hw_norm ▸ hρ10)) (norm_pos_iff.mp (hw_norm ▸ hρ1))
  let g : ℂ → ℂ := fun z =>
    (∑ a, ∑ j, F j z * (mahlerN m j a).eval z *
      ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) /
      (z ^ Mtot * (z - w))
  have hdiv_id : (B l).eval w / (hermiteM m l l).eval w =
      F l w / (hermiteM m l l).eval w - (2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z := by
    have hconst : (∮ z in C(0, ρ0),
        (∑ a, ∑ j, F j z * (mahlerN m j a).eval z * (hermiteM m a l).eval w) /
          (z ^ Mtot * (z - w))) / (hermiteM m l l).eval w = ∮ z in C(0, ρ0), g z := by
      rw [div_eq_mul_inv, mul_comm, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ0.le fun z _ => ?_
      dsimp only [g]; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hid, sub_div, mul_div_assoc (2 * π * I : ℂ)⁻¹, show ∑ c, m c = Mtot from rfl, hconst]
  have hg_bd : ∀ z ∈ sphere (0 : ℂ) ρ0,
      ‖g z‖ ≤ (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := fun z hz => by
    have hz_norm : ‖z‖ = ρ0 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hρ0)
    have hzw_norm : ρ0 - ρ1 ≤ ‖z - w‖ := by
      have : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
      linarith
    have hg_rew : g z =
        (∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
        ∑ a, ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
          ((hermiteM m a l).eval w / (hermiteM m l l).eval w)) / (z - w) := by
      dsimp only [g]; rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
        Finset.sum_eq_zero fun _ _ => by simp [F, hA0],
        zero_add, div_mul_eq_div_div, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hQj0 := (hermiteM_mahlerN_diag_ne_zero_exterior m hm j hr1 hr1_lb
        (hρ10.le.trans hz_norm.ge)).1
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        dsimp only [F]; field_simp [hQj0, pow_ne_zero Mtot hz0]
    rw [hg_rew, norm_div]
    have hnum_bd : ‖∑ j ∈ Finset.univ.erase 0, Φ j z * ((A j).eval z / (hermiteM m j j).eval z) *
          ∑ a, ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
        δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
          M j * ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hAj : ‖(A j).eval z / (hermiteM m j j).eval z‖ ≤ (ρ1 / ρ0) * M j := by
        simpa [Mtot, ρ1, ρ0, hz_norm] using exterior_mmp_ratio_le m hm j (A j) (hA j) hr1 hr1_lb
          (hM_bd j hj0) (by rw [hz_norm]; exact hρ10 : r1 * ((∑ c, m c : ℕ) : ℝ) < ‖z‖)
      have hF12 : ‖∑ a, ((hermiteM m j j).eval z * (mahlerN m j a).eval z / z ^ Mtot) *
            ((hermiteM m a l).eval w / (hermiteM m l l).eval w)‖ ≤
          ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_); rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (hpF1BoundGen_nonneg hr0 m j a)
        · dsimp only [hpF1BoundGen]; split_ifs with hja
          · subst hja; exact hermiteM_diag_mul_mahlerN_circle_upper m hm j hr0 hz_norm
          · exact hermiteM_offdiag_mul_mahlerN_circle_upper m hm hja hr0 hz_norm
        · dsimp only [hpF2BoundGen]; split_ifs with hal
          · subst hal; rw [div_self hQl0, norm_one]
          · exact hermiteM_ratio_circle_upper m hm hal hr1 hr1_lb hw_norm
      rw [norm_mul, norm_mul, show δ * (ρ1 / ρ0) *
        (M j * ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) =
        (δ * ((ρ1 / ρ0) * M j)) * ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a by ring]
      exact mul_le_mul (mul_le_mul (hΦ_cl j z (mem_closedBall_zero_iff.mpr hz_norm.le)) hAj
        (norm_nonneg _) hδ) hF12 (norm_nonneg _)
        (mul_nonneg hδ (mul_nonneg (by positivity) (hM0 j hj0)))
    have hsum_nn : 0 ≤ δ * (ρ1 / ρ0) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a :=
      mul_nonneg (mul_nonneg hδ (by positivity)) (Finset.sum_nonneg fun j hj =>
        mul_nonneg (hM0 j (Finset.ne_of_mem_erase hj)) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hpF1BoundGen_nonneg hr0 _ _ _) (hpF2BoundGen_nonneg hr1 hr1_lb _ _ _)))
    exact (div_le_div₀ hsum_nn hnum_bd (sub_pos.mpr hρ10) hzw_norm).trans_eq (by ring)
  have hint_bd : ‖(2 * π * I : ℂ)⁻¹ * ∮ z in C(0, ρ0), g z‖ ≤
      δ * ((r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0,
        M j * ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) := by
    have hsm := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ0.le hg_bd
    rw [smul_eq_mul] at hsm; refine hsm.trans_eq ?_
    have hpref : ρ0 * (δ * (ρ1 / ρ0) / (ρ0 - ρ1)) = δ * (r1 / (r0 - r1)) := by
      dsimp only [ρ1, ρ0]
      field_simp [show (Mtot : ℝ) ≠ 0 by positivity, hr0p.ne', sub_ne_zero.mpr hr10.ne']
    rw [← mul_assoc, hpref, mul_assoc]
  have hfirst_bd : ‖F l w / (hermiteM m l l).eval w‖ ≤ δ * M l := by
    rw [show F l w / (hermiteM m l l).eval w =
      Φ l w * ((A l).eval w / (hermiteM m l l).eval w) by dsimp only [F]; ring, norm_mul]
    exact mul_le_mul (hΦ_cl l w (mem_closedBall_zero_iff.mpr (hw_norm ▸ hρ10.le)))
      (hM_bd l hl w hw) (norm_nonneg _) hδ
  rw [hdiv_id]; exact ((norm_sub_le _ _).trans (add_le_add hfirst_bd hint_bd)).trans_eq (by ring)

private noncomputable def wronskianMat (n : ℕ) (f : Fin n → ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r s => iteratedDeriv (r : ℕ) (f s) 0

private noncomputable def polysOfVec {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) : ℂ[X] :=
  ∑ i : Fin (m j), C (v (e ⟨j, i⟩)) * X ^ (i : ℕ)

private lemma polysOfVec_natDegree_lt {d : ℕ} (m : Fin (d + 1) → ℕ) (hm : ∀ c, 1 ≤ m c)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) : (polysOfVec m e v j).natDegree < m j := by
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨hm j, fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt⟩

private lemma polysOfVec_coeff {d : ℕ} (m : Fin (d + 1) → ℕ)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin (∑ c, m c))
    (v : Fin (∑ c, m c) → ℂ) (j : Fin (d + 1)) (i : Fin (m j)) :
    (polysOfVec m e v j).coeff (i : ℕ) = v (e ⟨j, i⟩) := by
  simp only [polysOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun _ _ hne => if_neg fun h => hne (Fin.ext h.symm)) (by simp)]; simp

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
      ContDiffAt ℂ (r : ℕ) (fun z : ℂ => (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z) 0 := fun j i =>
    (contDiffAt_const.mul (contDiffAt_id.pow _)).mul ((hG_cd j).of_le (by exact_mod_cast r.isLt.le))
  have hsum_j : ∀ j, (fun z : ℂ => (polysOfVec m e v j).eval z * G j z) =
      fun z : ℂ => ∑ i : Fin (m j), (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z := fun j => by
    ext z; simp [polysOfVec, Polynomial.eval_finsetSum, Finset.sum_mul]
  calc (wronskianMat (∑ c, m c) f *ᵥ v) r
      = ∑ s : Fin (∑ c, m c), iteratedDeriv (r : ℕ) (f s) 0 * v s := rfl
    _ = ∑ j, ∑ i : Fin (m j), iteratedDeriv (r : ℕ) (f (e ⟨j, i⟩)) 0 * v (e ⟨j, i⟩) := by
        rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    _ = ∑ j, ∑ i : Fin (m j),
          iteratedDeriv (r : ℕ) (fun z : ℂ => (v (e ⟨j, i⟩) * z ^ (i : ℕ)) * G j z) 0 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
          rw [show f (e ⟨j, i⟩) = fun z => z ^ (i : ℕ) * G j z from funext (hf j i),
            mul_comm _ (v (e ⟨j, i⟩)), ← iteratedDeriv_const_mul_field]; congr 1; ext z; ring
    _ = ∑ j, iteratedDeriv (r : ℕ) (fun z : ℂ => (polysOfVec m e v j).eval z * G j z) 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [hsum_j j, ← iteratedDeriv_fun_sum fun i _ => hterm_cd j i]
    _ = iteratedDeriv (r : ℕ)
          (fun z : ℂ => ∑ j : Fin (d + 1), (polysOfVec m e v j).eval z * G j z) 0 :=
        (iteratedDeriv_fun_sum fun j _ => by
          rw [hsum_j j]; exact ContDiffAt.sum fun i _ => hterm_cd j i).symm

private lemma wronskian_stability_of_row_bound {d Mtot : ℕ} (m : Fin (d + 1) → ℕ)
    (hm : ∀ c, 1 ≤ m c) (hM : Mtot = ∑ c, m c)
    (e : (Σ j : Fin (d + 1), Fin (m j)) ≃ Fin Mtot)
    (f_pert f_exp : Fin Mtot → ℂ → ℂ) (Φ : Fin (d + 1) → ℂ → ℂ) (hΦ0 : Φ 0 = 0)
    (r1 r0 K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (hK_nn : 0 ≤ K_op) (wt : Fin (d + 1) → ℝ) (hwt : ∀ j, j ≠ 0 → 0 < wt j)
    (hrow : ∀ l, l ≠ 0 →
      wt l + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, wt j *
        ∑ a : Fin (d + 1), hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a ≤ wt l * K_op)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hf_exp : ∀ j i w, f_exp (e ⟨j, i⟩) w = w ^ (i : ℕ) * Complex.exp ((j : ℂ) * w))
    (hf_pert : ∀ j i w,
      f_pert (e ⟨j, i⟩) w = w ^ (i : ℕ) * (Complex.exp ((j : ℂ) * w) * (1 + Φ j w)))
    (hΦ_dc : ∀ j, j ≠ 0 → DiffContOnCl ℂ (Φ j) (ball 0 (r0 * (Mtot : ℝ))))
    (hΦ_bd : ∀ j, j ≠ 0 → ∀ z ∈ sphere (0 : ℂ) (r0 * (Mtot : ℝ)), ‖Φ j z‖ ≤ δ) :
    complexWronskian Mtot f_exp 0 ≠ 0 ∧
      ‖complexWronskian Mtot f_pert 0 / complexWronskian Mtot f_exp 0 - 1‖ ≤
        (1 + K_op * δ) ^ (∑ j ∈ Finset.univ.erase 0, m j) - 1 := by
  subst hM
  have hr0 : 2 < r0 := hr1.trans hr10
  have hMtot := fin_sum_pos hm
  set ρ0 : ℝ := r0 * ((∑ c, m c : ℕ) : ℝ)
  have hρ0 : 0 < ρ0 := by have : 0 < r0 := lt_trans zero_lt_two hr0; positivity
  have hΦ_cd : ∀ j : Fin (d + 1), ContDiffAt ℂ (∑ c, m c) (Φ j) 0 := fun j => by
    by_cases hj0 : j = 0
    · subst hj0; rw [hΦ0]; exact contDiffAt_const
    · exact (((hΦ_dc j hj0).differentiableOn.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ0))).of_le le_top
  have hG_exp_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w)) 0 :=
    fun j => contDiffAt_cexp_const_mul (j : ℂ) (∑ c, m c) 0
  have hG_pert_cd : ∀ j : Fin (d + 1),
      ContDiffAt ℂ (∑ c, m c) (fun w => Complex.exp ((j : ℂ) * w) * (1 + Φ j w)) 0 :=
    fun j => (hG_exp_cd j).mul (contDiffAt_const.add (hΦ_cd j))
  let Te := wronskianMat (∑ c, m c) f_exp; let TG := wronskianMat (∑ c, m c) f_pert
  have hTe_det : Te.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hall0 : ∀ l, polysOfVec m e v l = 0 := fun l => by
      have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
          ∑ j : Fin (d + 1), (polysOfVec m e v j).eval z * Complex.exp ((j : ℂ) * z) -
            ∑ j : Fin (d + 1), (0 : ℂ) * Complex.exp ((j : ℂ) * z)) 0 = 0 := fun k hk => by
        have hrw := congrFun hmul ⟨k, hk⟩
        rw [Pi.zero_apply, wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd
          hf_exp v ⟨k, hk⟩] at hrw
        simpa using hrw
      by_contra hl0
      obtain ⟨w, hw, hne⟩ := poly_nonzero_on_sphere_exists hl0 (by norm_num : (0 : ℝ) < 1 / 2)
      have hwn : ‖w‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hw
      have hid := master_contour_identity m hm one_pos (polysOfVec m e v)
        (polysOfVec_natDegree_lt m hm e v) (fun _ _ => 0) (fun _ => diffContOnCl_const) hcong l
        (mem_ball_zero_iff.mpr (by linarith)) (norm_pos_iff.mp (by linarith))
      simp only [zero_mul, Finset.sum_const_zero, zero_div] at hid
      have hint0 : (∮ _ in C(0, (1 : ℝ)), (0 : ℂ)) = 0 := by
        simpa using circleIntegral.integral_const_mul (0 : ℂ) (fun _ => (1 : ℂ)) 0 1
      rw [hint0, mul_zero, sub_self] at hid; exact hne hid
    refine hv0 (funext fun s => ?_)
    have hc := congrArg (fun p => Polynomial.coeff p (e.symm s).2) (hall0 (e.symm s).1)
    rw [polysOfVec_coeff, Polynomial.coeff_zero] at hc; simpa [Sigma.eta] using hc
  refine ⟨hTe_det, ?_⟩; change ‖TG.det / Te.det - 1‖ ≤ _
  have hTe_unit : IsUnit Te.det := isUnit_iff_ne_zero.mpr hTe_det
  let P : Matrix (Fin (∑ c, m c)) (Fin (∑ c, m c)) ℂ := Te⁻¹ * (TG - Te)
  let p : Fin (∑ c, m c) → Prop := fun s => (e.symm s).1 = 0
  have hP_col0 : ∀ r s : Fin (∑ c, m c), p s → P r s = 0 := fun r s hs => by
    have h0 : f_pert s = f_exp s := by
      ext w; rcases hxy : e.symm s with ⟨j0, i0⟩; have hj0 : j0 = 0 := by simpa [p, hxy] using hs
      subst hj0
      rw [show s = e ⟨0, i0⟩ by rw [← hxy]; exact (e.apply_symm_apply s).symm,
        hf_pert, hf_exp, hΦ0]; simp
    dsimp only [P, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun _ _ => by simp [TG, Te, wronskianMat, h0]
  let P_sub := Matrix.toSquareBlockProp P (fun i => ¬ p i)
  rw [show TG.det / Te.det = (1 + P).det by
        rw [show 1 + P = Te⁻¹ * TG by
            dsimp only [P]; rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hTe_unit]; abel,
          Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; field_simp [hTe_det],
      Matrix.twoBlockTriangular_det (1 + P) p fun i hi j hj => by
        have hij : i ≠ j := fun h => hi (h ▸ hj); simp [Matrix.one_apply_ne hij, hP_col0 i j hj],
      show Matrix.toSquareBlockProp (1 + P) p = 1 by
        ext i j
        simp [Matrix.toSquareBlockProp_def, hP_col0 i.1 j.1 j.2, Matrix.one_apply, Subtype.ext_iff],
      Matrix.det_one, one_mul,
      show Matrix.toSquareBlockProp (1 + P) (fun i => ¬ p i) = 1 + P_sub by
        ext i j; simp [P_sub, Matrix.toSquareBlockProp_def, Matrix.one_apply, Subtype.coe_inj],
      ← show Fintype.card {s : Fin (∑ c, m c) // ¬ p s} = ∑ j ∈ Finset.univ.erase 0, m j by
        rw [Fintype.card_congr (Equiv.subtypeEquiv e.symm (p := fun s => ¬ p s)
            (q := fun x => x.1 ≠ 0) fun _ => Iff.rfl), Fintype.card_subtype,
          show (Finset.univ.filter fun x : Σ j, Fin (m j) => x.1 ≠ 0) =
            (Finset.univ.erase 0).sigma (fun j => Finset.univ) by ext ⟨j, i⟩; simp,
          Finset.card_sigma]; simp]
  refine norm_det_one_add_sub_one_le P_sub (mul_nonneg hK_nn hδ) fun μ v_sub hv0 hmul => ?_
  let v : Fin (∑ c, m c) → ℂ := fun s => if h : ¬ p s then v_sub ⟨s, h⟩ else 0
  let w : Fin (∑ c, m c) → ℂ := P *ᵥ v
  let A := polysOfVec m e v; let B := polysOfVec m e w
  have hA0 : A 0 = 0 := Finset.sum_eq_zero fun i _ => by simp [v, p]
  have hA_ne : ∃ l, l ≠ 0 ∧ A l ≠ 0 := by
    obtain ⟨⟨s, hs⟩, hsv⟩ := Function.ne_iff.mp hv0
    refine ⟨(e.symm s).1, hs, fun h0 => hsv ?_⟩
    have hc := congrArg (fun q => Polynomial.coeff q (e.symm s).2) h0
    rw [Polynomial.coeff_zero, polysOfVec_coeff,
      show e ⟨(e.symm s).1, (e.symm s).2⟩ = s from e.apply_symm_apply s] at hc
    dsimp only [v] at hc; rw [dif_pos hs] at hc
    exact hc
  have hBw_eq : ∀ l, l ≠ 0 → B l = μ • A l := fun l hl => by
    dsimp only [A, B, polysOfVec]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp_e : ¬ p (e ⟨l, i⟩) := by simp [p, hl]
    have hw_sub : w (e ⟨l, i⟩) = (P_sub *ᵥ v_sub) ⟨e ⟨l, i⟩, hp_e⟩ := by
      dsimp only [w, P_sub, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.filter_subset (fun s => ¬ p s) Finset.univ) fun x _ hx => by
          simp [v, show p x by simpa using hx],
        Finset.sum_subtype (p := fun s => ¬ p s) (Finset.univ.filter (fun s => ¬ p s)) (by simp)]
      exact Finset.sum_congr rfl fun s _ => by simp [Matrix.toSquareBlockProp_def, v, s.2]
    have hmu := congrFun hmul ⟨e ⟨l, i⟩, hp_e⟩
    rw [← hw_sub, Pi.smul_apply, smul_eq_mul, ← show v (e ⟨l, i⟩) = v_sub ⟨e ⟨l, i⟩, hp_e⟩ from
      dif_pos hp_e] at hmu
    rw [hmu, ← smul_eq_mul μ, ← Polynomial.smul_C, smul_mul_assoc]
  have hcong : ∀ k < ∑ c, m c, iteratedDeriv k (fun z : ℂ =>
      ∑ j : Fin (d + 1), (B j).eval z * Complex.exp ((j : ℂ) * z) -
        ∑ j : Fin (d + 1), ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z)) 0 = 0 :=
      fun k hk => by
    have hTe_w : Te *ᵥ w = (TG - Te) *ᵥ v := by
      dsimp only [w, P]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hTe_unit, Matrix.one_mul]
    have hr := congrFun hTe_w ⟨k, hk⟩
    rw [Matrix.sub_mulVec, Pi.sub_apply,
      wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp w ⟨k, hk⟩,
      wronskianMat_mulVec_eq_iteratedDeriv m e f_pert _ hG_pert_cd hf_pert v ⟨k, hk⟩,
      wronskianMat_mulVec_eq_iteratedDeriv m e f_exp _ hG_exp_cd hf_exp v ⟨k, hk⟩] at hr
    have hs_exp : ∀ Q : Fin (d + 1) → ℂ[X], ContDiffAt ℂ k
        (fun z : ℂ => ∑ j, (Q j).eval z * Complex.exp ((j : ℂ) * z)) 0 := fun Q =>
      ContDiffAt.sum fun j _ =>
        (contDiffAt_poly_eval _ k 0).mul ((hG_exp_cd j).of_le (by exact_mod_cast hk.le))
    have hs_pert : ContDiffAt ℂ k (fun z : ℂ => ∑ j, (A j).eval z *
        (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) 0 :=
      ContDiffAt.sum fun j _ =>
        (contDiffAt_poly_eval _ k 0).mul ((hG_pert_cd j).of_le (by exact_mod_cast hk.le))
    have hfun_eq : (fun z : ℂ => ∑ j, (A j).eval z * (Complex.exp ((j : ℂ) * z) * (1 + Φ j z))) -
        (fun z : ℂ => ∑ j, (A j).eval z * Complex.exp ((j : ℂ) * z)) =
        fun z : ℂ => ∑ j, ((A j).eval z * Φ j z) * Complex.exp ((j : ℂ) * z) := by
      ext z; simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [iteratedDeriv_fun_sub (hs_exp B) (hfun_eq ▸ hs_pert.sub (hs_exp A))]
    rw [← iteratedDeriv_fun_sub hs_pert (hs_exp A)] at hr
    exact sub_eq_zero.mpr (hfun_eq ▸ hr)
  choose w_pt hw_sph hM_bd hM_pos using fun j =>
    poly_exists_isMaxOn_sphere_ratio m hm j (A j) hr1 hr1_lb
  let M : Fin (d + 1) → ℝ := fun j => ‖(A j).eval (w_pt j) / (hermiteM m j j).eval (w_pt j)‖
  obtain ⟨l₀, hl₀0, hAl₀⟩ := hA_ne
  obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_max_image (Finset.univ.erase 0)
    (fun j => M j / wt j) ⟨l₀, Finset.mem_erase.mpr ⟨hl₀0, Finset.mem_univ _⟩⟩
  have hl : l ≠ 0 := Finset.ne_of_mem_erase hl_mem; set S : ℝ := M l / wt l
  have hSp : 0 < S := lt_of_lt_of_le (div_pos (hM_pos l₀ hAl₀) (hwt l₀ hl₀0))
    (hl_max l₀ (Finset.mem_erase.mpr ⟨hl₀0, Finset.mem_univ _⟩))
  have hMl_eq : M l = wt l * S := by dsimp only [S]; field_simp [(hwt l hl).ne']
  have hmcb := master_contour_weighted_bound_gen m hm hr1 hr1_lb hr10 A B
    (polysOfVec_natDegree_lt m hm e v) (polysOfVec_natDegree_lt m hm e w) hA0 Φ hΦ0 hδ
    hΦ_dc hΦ_bd hcong M (fun _ _ => norm_nonneg _) (fun j _ w' hw' => hM_bd j w' hw') hl (hw_sph l)
  rw [show ‖(B l).eval (w_pt l) / (hermiteM m l l).eval (w_pt l)‖ = ‖μ‖ * (wt l * S) by
    rw [hBw_eq l hl, Polynomial.eval_smul, smul_eq_mul, mul_div_assoc, norm_mul, ← hMl_eq],
    hMl_eq] at hmcb
  have hr_nn : 0 ≤ r1 / (r0 - r1) := (hp_consts_nonneg hr1 hr1_lb hr10).2.2.2.le
  have hbr : wt l * S + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, M j *
      ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a ≤ (wt l * K_op) * S := by
    calc wt l * S + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, M j *
          ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a
        ≤ wt l * S + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, (wt j * S) *
            ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right
              ((div_le_iff₀' (hwt j (Finset.ne_of_mem_erase hj))).mp (hl_max j hj))
              (Finset.sum_nonneg fun _ _ =>
                mul_nonneg (hpF1BoundGen_nonneg hr0 _ _ _) (hpF2BoundGen_nonneg hr1 hr1_lb _ _ _)))
            hr_nn)
      _ = (wt l + (r1 / (r0 - r1)) * ∑ j ∈ Finset.univ.erase 0, wt j *
            ∑ a, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a) * S := by
          rw [add_mul, mul_assoc, Finset.sum_mul]; congr 2
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (wt l * K_op) * S := mul_le_mul_of_nonneg_right (hrow l hl) hSp.le
  exact le_of_mul_le_mul_right (hmcb.trans ((mul_le_mul_of_nonneg_left hbr hδ).trans_eq (by ring)))
    (mul_pos (hwt l hl) hSp)

/-! ## Section 7: `d_n = 1` and `d_n = 2` Stability Cores and Public Theorems -/

private def hpIndexEquiv1 (m0 m1 : ℕ) : (Σ j : Fin 2, Fin (![m0, m1] j)) ≃ Fin (m0 + m1) :=
  Equiv.trans
    { toFun := fun | ⟨0, i⟩ => .inl i | ⟨1, i⟩ => .inr i
      invFun := fun | .inl i => ⟨0, i⟩ | .inr i => ⟨1, i⟩
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      right_inv := fun | .inl _ | .inr _ => rfl }
    finSumFinEquiv

private def hpIndexEquiv2 (m0 m1 m2 : ℕ) :
    (Σ j : Fin 3, Fin (![m0, m1, m2] j)) ≃ Fin (m0 + m1 + m2) :=
  Equiv.trans
    { toFun := fun | ⟨0, i⟩ => .inl (.inl i) | ⟨1, i⟩ => .inl (.inr i) | ⟨2, i⟩ => .inr i
      invFun := fun | .inl (.inl i) => ⟨0, i⟩ | .inl (.inr i) => ⟨1, i⟩ | .inr i => ⟨2, i⟩
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      right_inv := fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl }
    ((finSumFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv)

private lemma hpSystem1_equiv_apply {m0 m1 : ℕ} (G1 : ℂ → ℂ) :
    ∀ (j : Fin 2) (i : Fin (![m0, m1] j)) (w : ℂ),
      hpSystem1 m0 m1 G1 (hpIndexEquiv1 m0 m1 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (![fun _ => (1 : ℂ), G1] j w)
  | 0, i, w => by
    change Fin m0 at i; change hpSystem1 m0 m1 G1 (finSumFinEquiv (.inl i)) w = w ^ (i : ℕ) * 1
    rw [finSumFinEquiv_apply_left, hpSystem1, Fin.addCases_left]; simp
  | 1, i, w => by
    change Fin m1 at i; change hpSystem1 m0 m1 G1 (finSumFinEquiv (.inr i)) w = w ^ (i : ℕ) * G1 w
    rw [finSumFinEquiv_apply_right, hpSystem1, Fin.addCases_right]

private lemma hpSystem2_equiv_apply {m0 m1 m2 : ℕ} (G1 G2 : ℂ → ℂ) :
    ∀ (j : Fin 3) (i : Fin (![m0, m1, m2] j)) (w : ℂ),
      hpSystem2 m0 m1 m2 G1 G2 (hpIndexEquiv2 m0 m1 m2 ⟨j, i⟩) w =
        w ^ (i : ℕ) * (![fun _ => (1 : ℂ), G1, G2] j w)
  | 0, i, w => by
    change Fin m0 at i
    change hpSystem2 m0 m1 m2 G1 G2 (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) w =
      w ^ (i : ℕ) * 1
    rw [finSumFinEquiv_apply_left, hpSystem2, Fin.addCases_left, finSumFinEquiv_apply_left,
      hpSystem1, Fin.addCases_left]; simp
  | 1, i, w => by
    change Fin m1 at i
    change hpSystem2 m0 m1 m2 G1 G2 (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))) w =
      w ^ (i : ℕ) * G1 w
    rw [finSumFinEquiv_apply_left, hpSystem2, Fin.addCases_left, finSumFinEquiv_apply_right,
      hpSystem1, Fin.addCases_right]
  | 2, i, w => by
    change Fin m2 at i
    change hpSystem2 m0 m1 m2 G1 G2 (finSumFinEquiv (.inr i)) w = w ^ (i : ℕ) * G2 w
    rw [finSumFinEquiv_apply_right, hpSystem2, Fin.addCases_right]

private lemma diffContOnCl_of_differentiableOn_closedBall {f : ℂ → ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hf : DifferentiableOn ℂ f (closedBall 0 ρ)) : DiffContOnCl ℂ f (ball 0 ρ) :=
  ⟨hf.mono ball_subset_closedBall, (closure_ball (0 : ℂ) hρ).symm ▸ hf.continuousOn⟩

private lemma hp_stability_core_dn1_gen {m0 m1 : ℕ} (hm0 : 1 ≤ m0) (hm1 : 1 ≤ m1)
    (r1 r0 K_op : ℝ) (hr1 : 2 < r1) (hr1_lb : (3 / 8 : ℝ) < r1 * (r1 - 2)) (hr10 : r1 < r0)
    (hK1 : 1 + (r1 / (r0 - r1)) * (hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (1 / 4 : ℝ)) ≤ K_op)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1_dc : DiffContOnCl ℂ Φ1 (ball 0 (r0 * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ sphere (0 : ℂ) (r0 * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 ≠ 0 ∧
      ‖complexWronskian (m0 + m1)
          (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
        complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
        (1 + K_op * δ) ^ m1 - 1 := by
  obtain ⟨hU_nn, hc1_nn, hc2_nn, hr_pos⟩ := hp_consts_nonneg hr1 hr1_lb hr10
  have hK_nn : 0 ≤ K_op := le_trans (by positivity) hK1
  let m : Fin 2 → ℕ := ![m0, m1]
  have hM : m0 + m1 = ∑ c : Fin 2, m c := by simp [m, Fin.sum_univ_two]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase_sum : ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, m j = m1 := by
    rw [herase, Finset.sum_singleton]; rfl
  let Φ : Fin 2 → ℂ → ℂ := ![0, Φ1]
  have hrow : ∀ l : Fin 2, l ≠ 0 →
      (1 : ℝ) + (r1 / (r0 - r1)) * ∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, (1 : ℝ) *
        ∑ a : Fin 2, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a ≤ (1 : ℝ) * K_op :=
      fun l hl => by
    have hl1 : l = 1 := by fin_cases l <;> simp_all
    subst hl1; set Mtot : ℕ := ∑ c, m c
    have hMp : (0 : ℝ) < (Mtot : ℝ) := Nat.cast_pos.mpr (by omega)
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ); set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    have hx_sum : x0 + x1 = 1 := by
      dsimp only [x0, x1]; rw [← add_div, ← Nat.cast_add, show m 0 + m 1 = Mtot by
        simp [Mtot, Fin.sum_univ_two]]; exact div_self hMp.ne'
    have hx01 : x0 * x1 ≤ 1 / 4 := by nlinarith [sq_nonneg (x0 - x1)]
    have hFsum : ∑ a : Fin 2, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a =
        hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x0 * x1) := by
      rw [Fin.sum_univ_two]; simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
        if_neg (by decide : (1 : Fin 2) ≠ 0), if_neg (by decide : (0 : Fin 2) ≠ 1)]
      rw [show |((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ)| = 1 by norm_num, one_mul]
      dsimp only [x0, x1]; ring
    rw [herase, Finset.sum_singleton, one_mul, one_mul, hFsum]
    refine le_trans ?_ hK1; gcongr
  simpa only [herase_sum] using wronskian_stability_of_row_bound m
    (fun c => by fin_cases c <;> simp [m, hm0, hm1]) hM (hpIndexEquiv1 m0 m1)
    (hpSystem1 m0 m1 (fun z => Complex.exp z * (1 + Φ1 z))) (hpSystem1 m0 m1 Complex.exp)
    Φ rfl r1 r0 K_op hr1 hr1_lb hr10 hK_nn (fun _ => 1) (fun _ _ => one_pos) hrow δ hδ
    (fun j i w => by rw [hpSystem1_equiv_apply]; fin_cases j <;> simp)
    (fun j i w => by rw [hpSystem1_equiv_apply]; fin_cases j <;> simp [Φ])
    (fun | 0, hj => absurd rfl hj | 1, _ => hΦ1_dc)
    (fun | 0, hj, _, _ => absurd rfl hj | 1, _, z, hz => hΦ1_bd z hz)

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
  obtain ⟨hU_nn, hc1_nn, hc2_nn, hr_pos⟩ := hp_consts_nonneg hr1 hr1_lb hr10
  have hK_nn : 0 ≤ K_op := le_trans (by positivity) hK1
  have hm1 : 1 ≤ m1 := hm2.trans hm21; have hm0 : 1 ≤ m0 := hm1.trans hm10
  let m : Fin 3 → ℕ := ![m0, m1, m2]
  have hM : m0 + m1 + m2 = ∑ c : Fin 3, m c := by simp [m, Fin.sum_univ_three, add_assoc]
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have herase_sum : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, m j = m1 + m2 := by
    rw [herase, Finset.sum_pair (by decide)]; rfl
  let Φ : Fin 3 → ℂ → ℂ := ![0, Φ1, Φ2]; let wt : Fin 3 → ℝ := ![0, 1, w_opt]
  have hrow : ∀ l : Fin 3, l ≠ 0 →
      wt l + (r1 / (r0 - r1)) * ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, wt j *
        ∑ a : Fin 3, hpF1BoundGen r0 m j a * hpF2BoundGen r1 m l a ≤ wt l * K_op := by
    set Mtot : ℕ := ∑ c, m c; have hMp : (0 : ℝ) < (Mtot : ℝ) := Nat.cast_pos.mpr (by omega)
    set x0 : ℝ := (m 0 : ℝ) / (Mtot : ℝ); set x1 : ℝ := (m 1 : ℝ) / (Mtot : ℝ)
    set x2 : ℝ := (m 2 : ℝ) / (Mtot : ℝ)
    have hx_nn : 0 ≤ x0 ∧ 0 ≤ x1 ∧ 0 ≤ x2 := ⟨by positivity, by positivity, by positivity⟩
    have hx_ord : x2 ≤ x1 ∧ x1 ≤ x0 :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast hm21) hMp.le,
       div_le_div_of_nonneg_right (by exact_mod_cast hm10) hMp.le⟩
    have hx_sum : x0 + x1 + x2 = 1 := by
      dsimp only [x0, x1, x2]; rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
        show m 0 + m 1 + m 2 = Mtot by simp [Mtot, Fin.sum_univ_three, add_assoc]]
      exact div_self hMp.ne'
    have hx_bds : x1 ≤ 1 / 2 ∧ x2 ≤ 1 / 3 ∧ x1 * (x0 + x2) ≤ 1 / 4 ∧ x1 * x0 ≤ 1 / 4 ∧
        x2 * x0 ≤ 1 / 4 ∧ x2 * (x0 / 4 + x1) ≤ 1 / 4 :=
      ⟨by linarith, by linarith, by nlinarith [sq_nonneg (x1 - (x0 + x2))],
       by nlinarith [sq_nonneg (x1 - x0)], by nlinarith [sq_nonneg (x2 - x0)],
       by nlinarith [sq_nonneg (x2 - (x0 + x1))]⟩
    have h10 : |((1 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 1 := by norm_num
    have h12 : |((1 : Fin 3) : ℝ) - ((2 : Fin 3) : ℝ)| = 1 := by norm_num
    have h20 : |((2 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ)| = 2 := by norm_num
    have h21 : |((2 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ)| = 1 := by norm_num
    rintro ⟨_ | _ | _ | k, hk⟩ hl
    · exact absurd rfl hl
    · rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      change 1 + (r1 / (r0 - r1)) *
        (1 * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a +
          w_opt * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a) ≤ 1 * K_op
      have hF11 : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 1 a =
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x1 * (x0 + x2)) := by
        rw [Fin.sum_univ_three]; simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 1)]
        rw [h10, h12]; dsimp only [x0, x1, x2]; ring
      have hF21 : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 1 a =
          (hpOffdiagC r0 + hpDiagUb r0 * hpRatioC r1) * x1 +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (x1 * x0) := by
        rw [Fin.sum_univ_three]; simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 1)]
        rw [h20, h21, h10, h12]; dsimp only [x0, x1]; ring
      rcases hx_bds with ⟨hx1_le, _, hx1_02, hx10_p, _, _⟩
      rw [one_mul, one_mul, hF11, hF21]; refine le_trans ?_ hK1; gcongr
    · rw [herase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      change w_opt + (r1 / (r0 - r1)) *
        (1 * ∑ a, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a +
          w_opt * ∑ a, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a) ≤ w_opt * K_op
      have hF12 : ∑ a : Fin 3, hpF1BoundGen r0 m 1 a * hpF2BoundGen r1 m 2 a =
          (hpDiagUb r0 * hpRatioC r1 + hpOffdiagC r0) * x2 +
            (hpOffdiagC r0 * hpRatioC r1 / 2) * (x2 * x0) := by
        rw [Fin.sum_univ_three]; simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (1 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_neg (by decide : (0 : Fin 3) ≠ 2)]
        rw [h10, h12, h20, h21]; dsimp only [x0, x2]; ring
      have hF22 : ∑ a : Fin 3, hpF1BoundGen r0 m 2 a * hpF2BoundGen r1 m 2 a =
          hpDiagUb r0 + hpOffdiagC r0 * hpRatioC r1 * (x2 * (x0 / 4 + x1)) := by
        rw [Fin.sum_univ_three]; simp only [hpF1BoundGen, hpF2BoundGen, ↓reduceIte,
          if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1),
          if_neg (by decide : (0 : Fin 3) ≠ 2), if_neg (by decide : (1 : Fin 3) ≠ 2)]
        rw [h20, h21]; dsimp only [x0, x1, x2]; ring
      rcases hx_bds with ⟨_, hx2_le, _, _, hx20_p, hx2_01⟩
      rw [one_mul, hF12, hF22]; refine le_trans ?_ hK2; gcongr
    · omega
  simpa only [herase_sum] using wronskian_stability_of_row_bound m
    (fun c => by fin_cases c <;> simp [m, hm0, hm1, hm2]) hM (hpIndexEquiv2 m0 m1 m2)
    (hpSystem2 m0 m1 m2 (fun z => Complex.exp z * (1 + Φ1 z))
      (fun z => Complex.exp (2 * z) * (1 + Φ2 z)))
    (hpSystem2 m0 m1 m2 Complex.exp (fun z => Complex.exp (2 * z)))
    Φ rfl r1 r0 K_op hr1 hr1_lb hr10 hK_nn wt
    (fun | 0, hj => absurd rfl hj | 1, _ => one_pos | 2, _ => hw_pos) hrow δ hδ
    (fun j i w => by rw [hpSystem2_equiv_apply]; fin_cases j <;> simp)
    (fun j i w => by rw [hpSystem2_equiv_apply]; fin_cases j <;> simp [Φ])
    (fun | 0, hj => absurd rfl hj | 1, _ => hΦ1_dc | 2, _ => hΦ2_dc)
    (fun | 0, hj, _, _ => absurd rfl hj | 1, _, z, hz => hΦ1_bd z hz | 2, _, z, hz => hΦ2_bd z hz)

/-- Nonvanishing of the unperturbed `d_n = 1` confluent Hermite–Padé exponential Wronskian
at `0`. -/
theorem complexWronskian_hpSystem1_exp_ne_zero {m0 m1 : ℕ} (hm0 : 1 ≤ m0) (hm1 : 1 ≤ m1) :
    complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 ≠ 0 :=
  (hp_stability_core_dn1_gen hm0 hm1 (14 / 5) (9 / 2) (7 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (0 : ℂ → ℂ) le_rfl diffContOnCl_const (fun _ _ => by simp)).1

/-- Nonvanishing of the unperturbed `d_n = 2` confluent Hermite–Padé exponential Wronskian
at `0`. -/
theorem complexWronskian_hpSystem2_exp_ne_zero {m0 m1 m2 : ℕ} (hm2 : 1 ≤ m2) (hm21 : m2 ≤ m1)
    (hm10 : m1 ≤ m0) :
    complexWronskian (m0 + m1 + m2)
      (hpSystem2 m0 m1 m2 Complex.exp (fun w => Complex.exp (2 * w))) 0 ≠ 0 :=
  (hp_stability_core_dn2_gen hm2 hm21 hm10 (14 / 5) (9 / 2) (4 / 5) (9 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (0 : ℂ → ℂ) (0 : ℂ → ℂ) le_rfl diffContOnCl_const diffContOnCl_const
    (fun _ _ => by simp) (fun _ _ => by simp)).1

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
  exact (hp_stability_core_dn1_gen (hm1.trans hm10) hm1 r1 r0 K_op hr1 hr1_lb hr10 hK1 Φ1 hδ
    (diffContOnCl_of_differentiableOn_closedBall (by positivity) hΦ1)
    (fun z hz => hΦ1_bd z (sphere_subset_closedBall hz))).2

/-- All-order Exterior-MMP Hermite–Padé Wronskian stability for `d_n = 1` (`DifferentiableOn`
version on `closedBall 0 ((9 / 2) * (m0 + m1))`). -/
theorem wronskian_stability_dn1 {m0 m1 : ℕ} (hm1 : 1 ≤ m1) (hm10 : m1 ≤ m0)
    (Φ1 : ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hΦ1 : DifferentiableOn ℂ Φ1 (closedBall 0 ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ))))
    (hΦ1_bd : ∀ z ∈ closedBall (0 : ℂ) ((9 / 2 : ℝ) * ((m0 + m1 : ℕ) : ℝ)), ‖Φ1 z‖ ≤ δ) :
    ‖complexWronskian (m0 + m1)
        (hpSystem1 m0 m1 (fun w => Complex.exp w * (1 + Φ1 w))) 0 /
      complexWronskian (m0 + m1) (hpSystem1 m0 m1 Complex.exp) 0 - 1‖ ≤
      (1 + (7 / 2 : ℝ) * δ) ^ m1 - 1 :=
  wronskian_stability_dn1_gen hm1 hm10 (14 / 5) (9 / 2) (7 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num) Φ1 hδ hΦ1 hΦ1_bd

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
  exact (hp_stability_core_dn2_gen hm2 hm21 hm10 r1 r0 w_opt K_op hr1 hr1_lb hr10 hw_pos hK1 hK2
    Φ1 Φ2 hδ (diffContOnCl_of_differentiableOn_closedBall hρ0 hΦ1)
    (diffContOnCl_of_differentiableOn_closedBall hρ0 hΦ2)
    (fun z hz => hΦ1_bd z (sphere_subset_closedBall hz))
    (fun z hz => hΦ2_bd z (sphere_subset_closedBall hz))).2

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
      (1 + (9 / 2 : ℝ) * δ) ^ (m1 + m2) - 1 :=
  wronskian_stability_dn2_gen hm2 hm21 hm10 (14 / 5) (9 / 2) (4 / 5) (9 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num)
    (by dsimp only [hpDiagUb, hpOffdiagC, hpRatioC]; norm_num) Φ1 Φ2 hδ hΦ1 hΦ2 hΦ1_bd hΦ2_bd

end SingmastersConjecture.Outer.SqrtLogBound
