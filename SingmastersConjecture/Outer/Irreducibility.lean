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

public import SingmastersConjecture.Outer.FallingFactorial
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Superelliptic rigidity, functional indecomposability and coprime irreducibility

This module formalizes the polynomial-rigidity inputs of the Singmaster campaign
(`curvezero_c2_report.md` Theorem B.1, `closegap_c2_report.md` Proposition I Steps 1 and 4 and the
coprime case of Lemma G1, `arakelov_c2_report.md` Theorem C.1).

0. `descFactorialPoly R m = ∏_{j < m} (X - j)` and `binomPoly K m = (m!)⁻¹ (X)_m`, with bridges
   to `descPochhammer`, `Nat.descFactorial` and `Nat.choose`.
1. Critical points of `f = (x)_m` (Rolle's theorem): `m - 1` strictly increasing real critical
   points `critPt m j ∈ (j, j + 1)`, all simple (`f'' ≠ 0`) and accounting for ALL complex
   critical points; the reflection symmetry `f(m - 1 - x) = (-1)^m f(x)`; `|f|` on `[j, j + 1]` is
   maximal at `critPt m j`; strict inward decrease `|f(ξ_0)| > ⋯ > |f(ξ_{m/2 - 1})|`;
   critical-value fibres have size `≤ 2`; and **Proposition I, Step 1**
   (`odd_descFactorial_critical_values_injective`): for odd `o` all `o - 1` critical values of
   `(x)_o` are pairwise distinct.
2. **Theorem B.1** (`descFactorial_add_const_eq_pow_iff` over `ℂ`, `..._real` over `ℝ`): for
   `m, r ≥ 2`, `(x)_m + c = Q^r` is solvable iff `r = 2` and `m ∈ {2, 4}`, with the explicit
   identities `(x)_2 + 1/4 = (x - 1/2)^2` and `(x)_4 + 1 = (x^2 - 3x + 1)^2`.
3. **Proposition I, Step 4** (`no_poly_comp_binom_eq_binom`): for `2 ≤ m < e` there is no
   `H ∈ ℂ[X]` with `binom(H, m) = binom(x, e)`; the arithmetic core
   `factorial_ne_factorial_mul_pow` (`(mk)! ≠ m! D^m` for `m, k ≥ 2`) uses Bertrand's postulate.
4. **Ehrenfeucht's criterion** (`sepDiffMv_irreducible_of_coprime`,
   `sepDiff_irreducible_of_coprime`, `binom_sub_binom_irreducible_of_coprime`): over any field,
   `A(x) - B(y)` is irreducible when `deg A, deg B ≥ 1` are coprime (weighted-degree argument with
   weights `(deg B, deg A)`); in particular `binom(x, a) - binom(y, b)` is absolutely irreducible
   for coprime `a, b ≥ 1` over every field of characteristic zero.
5. **Theorem C.1** (`zero_sum_height_floor`, `zero_sum_height_floor_int`): the universal zero-sum
   height floor `S₊ / G ≥ 2 / m_{i_max}`, with equality iff the support has exactly two indices
   `{i₀, i_max}` and `m_{i_max} = 2 m_{i₀}`.
-/

@[expose] public section

namespace SingmastersConjecture.Outer

open Polynomial

/-! ## Section 0: Falling-factorial and binomial polynomials -/

/-- The falling-factorial polynomial `(X)_m = ∏_{j < m} (X - j)` over a commutative ring. -/
noncomputable def descFactorialPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∏ j ∈ Finset.range m, (X - C (j : R))

/-- The binomial polynomial `binom(X, m) = (m!)⁻¹ (X)_m` over a field. -/
noncomputable def binomPoly (K : Type*) [Field K] (m : ℕ) : K[X] :=
  C ((m.factorial : K)⁻¹) * descFactorialPoly K m

section Basic

variable (R : Type*) [CommRing R]

@[simp] theorem descFactorialPoly_zero : descFactorialPoly R 0 = 1 := by
  simp [descFactorialPoly]

theorem descFactorialPoly_succ (m : ℕ) :
    descFactorialPoly R (m + 1) = descFactorialPoly R m * (X - C (m : R)) := by
  simp [descFactorialPoly, Finset.prod_range_succ]

theorem eval_descFactorialPoly (m : ℕ) (x : R) :
    (descFactorialPoly R m).eval x = ∏ j ∈ Finset.range m, (x - (j : R)) := by
  simp [descFactorialPoly, eval_prod]

theorem map_descFactorialPoly {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ) :
    (descFactorialPoly R m).map f = descFactorialPoly S m := by
  simp [descFactorialPoly, Polynomial.map_prod]

theorem monic_descFactorialPoly (m : ℕ) : (descFactorialPoly R m).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (j : R)

theorem natDegree_descFactorialPoly [Nontrivial R] (m : ℕ) :
    (descFactorialPoly R m).natDegree = m := by
  rw [descFactorialPoly, natDegree_prod_of_monic (Finset.range m) (fun j : ℕ => X - C (j : R))
    fun j _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem descFactorialPoly_eq_descPochhammer (m : ℕ) :
    descFactorialPoly R m = descPochhammer R m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descFactorialPoly_succ, descPochhammer_succ_right, ih]
    simp

/-- Bridge to `Nat.descFactorial`: `(n)_m` evaluated at a natural number. -/
theorem eval_natCast_descFactorialPoly (n m : ℕ) :
    (descFactorialPoly R m).eval (n : R) = (n.descFactorial m : R) := by
  rw [descFactorialPoly_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

end Basic

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

theorem roots_descFactorialPoly (m : ℕ) :
    (descFactorialPoly R m).roots = (Multiset.range m).map (fun j : ℕ => (j : R)) := by
  rw [← roots_multiset_prod_X_sub_C ((Multiset.range m).map (fun j : ℕ => (j : R)))]
  congr 1
  simp [descFactorialPoly, Finset.prod_eq_multiset_prod, Multiset.map_map, Finset.range_val]

theorem eval_descFactorialPoly_eq_zero_iff (m : ℕ) (x : R) :
    (descFactorialPoly R m).eval x = 0 ↔ ∃ j < m, x = (j : R) := by
  rw [eval_descFactorialPoly, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end Domain

section BinomBasic

variable (K : Type*) [Field K] [CharZero K]

theorem natDegree_binomPoly (m : ℕ) : (binomPoly K m).natDegree = m := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)),
    natDegree_descFactorialPoly]

theorem leadingCoeff_binomPoly (m : ℕ) :
    (binomPoly K m).leadingCoeff = ((m.factorial : K))⁻¹ := by
  rw [binomPoly, leadingCoeff_C_mul_of_isUnit
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero))),
    (monic_descFactorialPoly K m).leadingCoeff, mul_one]

/-- Bridge to `Nat.choose`: `binom(X, m)` evaluated at a natural number. -/
theorem eval_natCast_binomPoly (n m : ℕ) :
    (binomPoly K m).eval (n : K) = (n.choose m : K) := by
  rw [binomPoly, eval_mul, eval_C, eval_natCast_descFactorialPoly,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), one_mul]

end BinomBasic

/-! ## Section 1: Critical points and inward-decreasing critical values of `(x)_m` -/

section Symmetry

variable {R : Type*} [CommRing R]

/-- Shift identity: `(x - (m - 1)) · (x + 1)_m = (x + 1) · (x)_m`. -/
theorem descFactorialPoly_eval_add_one (m : ℕ) (x : R) :
    (x - ((m : R) - 1)) * (descFactorialPoly R m).eval (x + 1) =
      (x + 1) * (descFactorialPoly R m).eval x := by
  rcases m with _ | n
  · simp
  · rw [eval_descFactorialPoly, eval_descFactorialPoly, Finset.prod_range_succ',
      Finset.prod_range_succ]
    have h : ∀ j ∈ Finset.range n, (x + 1 - ((j + 1 : ℕ) : R)) = x - (j : R) := by
      intro j _
      push_cast
      ring
    rw [Finset.prod_congr rfl h]
    push_cast
    ring

/-- Reflection symmetry of `(X)_m` as a polynomial identity:
`(m - 1 - X)_m = (-1)^m (X)_m`. -/
theorem descFactorialPoly_comp_reflect (m : ℕ) :
    (descFactorialPoly R m).comp (C ((m : R) - 1) - X) =
      C ((-1 : R) ^ m) * descFactorialPoly R m := by
  have key : ∀ j ∈ Finset.range m, (X - C (j : R)).comp (C ((m : R) - 1) - X) =
      C (-1 : R) * (X - C ((m - 1 - j : ℕ) : R)) := by
    intro j hj
    have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
    have hcast : ((m - 1 - j : ℕ) : R) = (m : R) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [hcast, sub_comp, X_comp, C_comp]
    simp only [map_sub, map_neg, map_one, map_natCast]
    ring
  have hrefl := Finset.prod_range_reflect (fun j => (X - C (j : R) : R[X])) m
  rw [descFactorialPoly, prod_comp, Finset.prod_congr rfl key, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← map_pow, hrefl]

/-- Reflection symmetry: `f(m - 1 - x) = (-1)^m f(x)` for `f = (x)_m`. -/
theorem eval_descFactorialPoly_reflect (m : ℕ) (x : R) :
    (descFactorialPoly R m).eval ((m : R) - 1 - x) =
      (-1) ^ m * (descFactorialPoly R m).eval x := by
  have h := congrArg (eval x) (descFactorialPoly_comp_reflect (R := R) m)
  rwa [eval_comp, eval_sub, eval_C, eval_X, eval_mul, eval_C] at h

/-- Reflection symmetry of the derivative: `f'(m - 1 - x) = -(-1)^m f'(x)`. -/
theorem eval_derivative_descFactorialPoly_reflect (m : ℕ) (x : R) :
    (derivative (descFactorialPoly R m)).eval ((m : R) - 1 - x) =
      -((-1) ^ m * (derivative (descFactorialPoly R m)).eval x) := by
  have h := congrArg (fun p => eval x (derivative p)) (descFactorialPoly_comp_reflect (R := R) m)
  simp only [derivative_comp, derivative_sub, derivative_C, derivative_X, derivative_C_mul,
    eval_mul, eval_sub, eval_comp, eval_C, eval_X, zero_sub, eval_neg, eval_one] at h
  linear_combination -h

end Symmetry

section RealCritical

/-- **Rolle**: `(x)_m` has a critical point in `(j, j + 1)` whenever `j + 1 < m`. -/
theorem exists_critPt {m j : ℕ} (h : j + 1 < m) :
    ∃ x ∈ Set.Ioo (j : ℝ) (j + 1), (derivative (descFactorialPoly ℝ m)).eval x = 0 := by
  have hj : (descFactorialPoly ℝ m).eval (j : ℝ) = 0 :=
    (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j, by omega, rfl⟩
  have hj1 : (descFactorialPoly ℝ m).eval ((j : ℝ) + 1) = 0 :=
    (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j + 1, h, by push_cast; ring⟩
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero (f := fun x => (descFactorialPoly ℝ m).eval x)
    (by linarith : (j : ℝ) < j + 1) (descFactorialPoly ℝ m).continuous.continuousOn
    (hj.trans hj1.symm)
  exact ⟨c, hc, by rw [← Polynomial.deriv]; exact hd⟩

/-- The `j`-th real critical point of `(x)_m`: the (unique, see `critPt_unique`) zero of the
derivative in `(j, j + 1)` for `j + 1 < m` (junk value `0` otherwise). -/
noncomputable def critPt (m j : ℕ) : ℝ :=
  if h : j + 1 < m then Classical.choose (exists_critPt h) else 0

/-- The `m - 1` real critical points of `(x)_m`, indexed by `Fin (m - 1)`. -/
noncomputable def critPtFin (m : ℕ) (j : Fin (m - 1)) : ℝ :=
  critPt m j

theorem critPt_mem {m j : ℕ} (h : j + 1 < m) : critPt m j ∈ Set.Ioo (j : ℝ) (j + 1) := by
  rw [critPt, dif_pos h]
  exact (Classical.choose_spec (exists_critPt h)).1

theorem eval_derivative_critPt {m j : ℕ} (h : j + 1 < m) :
    (derivative (descFactorialPoly ℝ m)).eval (critPt m j) = 0 := by
  rw [critPt, dif_pos h]
  exact (Classical.choose_spec (exists_critPt h)).2

theorem critPt_lt_critPt {m i j : ℕ} (hij : i < j) (hj : j + 1 < m) :
    critPt m i < critPt m j := by
  have hi := critPt_mem (m := m) (j := i) (by omega)
  have hj' := critPt_mem hj
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith [hi.2, hj'.1]

/-- `(x)_m` does not vanish strictly between two consecutive integers. -/
theorem eval_descFactorialPoly_ne_zero_of_mem_Ioo {m j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (j : ℝ) (j + 1)) : (descFactorialPoly ℝ m).eval x ≠ 0 := by
  rw [Ne, eval_descFactorialPoly_eq_zero_iff]
  rintro ⟨i, -, rfl⟩
  have h1 : j < i := by exact_mod_cast hx.1
  have h2 : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; exact hx.2
  have h3 : i < j + 1 := by exact_mod_cast h2
  omega

theorem derivative_descFactorialPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    derivative (descFactorialPoly ℝ m) ≠ 0 := by
  rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]
  omega

theorem nodup_map_critPt (m : ℕ) : ((Multiset.range (m - 1)).map (critPt m)).Nodup := by
  apply Multiset.Nodup.map_on _ (Multiset.nodup_range _)
  intro i hi j hj hij
  rw [Multiset.mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (critPt_lt_critPt h (by omega)).ne
  · exact h
  · exact absurd hij (critPt_lt_critPt h (by omega)).ne'

/-- The real critical points `critPt m 0 < ⋯ < critPt m (m - 2)` are ALL the roots of `f'`. -/
theorem roots_derivative_descFactorialPoly {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℝ m)).roots = (Multiset.range (m - 1)).map (critPt m) := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (nodup_map_critPt m)]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    rw [Multiset.mem_range] at hj
    rw [mem_roots (derivative_descFactorialPoly_ne_zero hm)]
    exact eval_derivative_critPt (by omega)
  · rw [Multiset.card_map, Multiset.card_range]
    calc _ ≤ (derivative (descFactorialPoly ℝ m)).natDegree := card_roots' _
      _ ≤ (descFactorialPoly ℝ m).natDegree - 1 := natDegree_derivative_le _
      _ = m - 1 := by rw [natDegree_descFactorialPoly]

theorem natDegree_derivative_descFactorialPoly {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℝ m)).natDegree = m - 1 := by
  apply le_antisymm
  · calc _ ≤ (descFactorialPoly ℝ m).natDegree - 1 := natDegree_derivative_le _
      _ = m - 1 := by rw [natDegree_descFactorialPoly]
  · calc m - 1 = Multiset.card (derivative (descFactorialPoly ℝ m)).roots := by
          rw [roots_derivative_descFactorialPoly hm, Multiset.card_map, Multiset.card_range]
      _ ≤ _ := card_roots' _

theorem eval_derivative_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (derivative (descFactorialPoly ℝ m)).eval x = 0 ↔ ∃ j < m - 1, x = critPt m j := by
  have h := mem_roots (p := derivative (descFactorialPoly ℝ m)) (a := x)
    (derivative_descFactorialPoly_ne_zero hm)
  rw [roots_derivative_descFactorialPoly hm, Multiset.mem_map] at h
  simp only [Multiset.mem_range, IsRoot.def] at h
  rw [← h]
  constructor <;> rintro ⟨j, hj, h'⟩ <;> exact ⟨j, hj, h'.symm⟩

/-- Uniqueness: `critPt m j` is the only critical point of `(x)_m` in `(j, j + 1)`. -/
theorem critPt_unique {m j : ℕ} (h : j + 1 < m) {x : ℝ} (hx : x ∈ Set.Ioo (j : ℝ) (j + 1))
    (hd : (derivative (descFactorialPoly ℝ m)).eval x = 0) : x = critPt m j := by
  obtain ⟨i, hi, rfl⟩ := (eval_derivative_eq_zero_iff (by omega) x).mp hd
  have hmem := critPt_mem (m := m) (j := i) (by omega)
  have h1 : (j : ℝ) < i + 1 := lt_trans hx.1 hmem.2
  have h2 : (i : ℝ) < j + 1 := lt_trans hmem.1 hx.2
  have h1' : j < i + 1 := by exact_mod_cast h1
  have h2' : i < j + 1 := by exact_mod_cast h2
  have : i = j := by omega
  rw [this]

/-- Simplicity of the real critical points: `f''(critPt m j) ≠ 0`. -/
theorem eval_derivative_derivative_critPt_ne_zero {m j : ℕ} (h : j + 1 < m) :
    (derivative (derivative (descFactorialPoly ℝ m))).eval (critPt m j) ≠ 0 := by
  intro h0
  have hne := derivative_descFactorialPoly_ne_zero (m := m) (by omega)
  have h1 : 1 < rootMultiplicity (critPt m j) (derivative (descFactorialPoly ℝ m)) :=
    (one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨eval_derivative_critPt h, h0⟩
  classical
  rw [← count_roots, roots_derivative_descFactorialPoly (by omega)] at h1
  have := Multiset.nodup_iff_count_le_one.mp (nodup_map_critPt m) (critPt m j)
  omega

end RealCritical

section ComplexCritical

theorem eval_ofReal_descFactorialPoly (m : ℕ) (x : ℝ) :
    (descFactorialPoly ℂ m).eval (x : ℂ) = (((descFactorialPoly ℝ m).eval x : ℝ) : ℂ) := by
  rw [← map_descFactorialPoly ℝ Complex.ofRealHom]
  exact eval_map_apply (p := descFactorialPoly ℝ m) (f := Complex.ofRealHom) x

theorem derivative_descFactorialPoly_complex (m : ℕ) :
    derivative (descFactorialPoly ℂ m) =
      (derivative (descFactorialPoly ℝ m)).map Complex.ofRealHom := by
  rw [← map_descFactorialPoly ℝ Complex.ofRealHom, derivative_map]

/-- All complex critical points of `(x)_m` are the real points `critPt m j`. -/
theorem roots_derivative_descFactorialPoly_complex {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℂ m)).roots =
      (Multiset.range (m - 1)).map (fun j => (critPt m j : ℂ)) := by
  rw [derivative_descFactorialPoly_complex,
    ← roots_map_of_injective_of_card_eq_natDegree Complex.ofReal_injective
      (by rw [roots_derivative_descFactorialPoly hm, natDegree_derivative_descFactorialPoly hm,
        Multiset.card_map, Multiset.card_range]),
    roots_derivative_descFactorialPoly hm, Multiset.map_map]
  rfl

theorem nodup_roots_derivative_descFactorialPoly_complex {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℂ m)).roots.Nodup := by
  rw [roots_derivative_descFactorialPoly_complex hm]
  have h : (Multiset.range (m - 1)).map (fun j => (critPt m j : ℂ)) =
      ((Multiset.range (m - 1)).map (critPt m)).map (fun x : ℝ => (x : ℂ)) := by
    rw [Multiset.map_map]
    rfl
  rw [h]
  exact (nodup_map_critPt m).map Complex.ofReal_injective

theorem eval_derivative_complex_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    (derivative (descFactorialPoly ℂ m)).eval z = 0 ↔ ∃ j < m - 1, z = (critPt m j : ℂ) := by
  have hne : derivative (descFactorialPoly ℂ m) ≠ 0 := by
    rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]
    omega
  have h := mem_roots (p := derivative (descFactorialPoly ℂ m)) (a := z) hne
  rw [roots_derivative_descFactorialPoly_complex hm, Multiset.mem_map] at h
  simp only [Multiset.mem_range, IsRoot.def] at h
  rw [← h]
  constructor <;> rintro ⟨j, hj, h'⟩ <;> exact ⟨j, hj, h'.symm⟩

/-- Every complex critical point of `(x)_m` is simple (multiplicity `≤ 1` in `f'`). -/
theorem rootMultiplicity_derivative_descFactorialPoly_complex_le_one {m : ℕ} (hm : 1 ≤ m)
    (z : ℂ) : rootMultiplicity z (derivative (descFactorialPoly ℂ m)) ≤ 1 := by
  classical
  rw [← count_roots]
  exact Multiset.nodup_iff_count_le_one.mp (nodup_roots_derivative_descFactorialPoly_complex hm) z

/-- Every complex critical point `z` of `(x)_m` is simple: `f''(z) ≠ 0`. -/
theorem eval_derivative_derivative_complex_ne_zero {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : (derivative (descFactorialPoly ℂ m)).eval z = 0) :
    (derivative (derivative (descFactorialPoly ℂ m))).eval z ≠ 0 := by
  obtain ⟨j, hj, rfl⟩ := (eval_derivative_complex_eq_zero_iff hm z).mp hz
  rw [derivative_descFactorialPoly_complex, derivative_map]
  change ((derivative (derivative (descFactorialPoly ℝ m))).map Complex.ofRealHom).eval
    (Complex.ofRealHom (critPt m j)) ≠ 0
  rw [eval_map_apply, _root_.map_ne_zero]
  exact eval_derivative_derivative_critPt_ne_zero (by omega)

end ComplexCritical

section CriticalValues

/-- `|f|` on `[j, j + 1]` is maximized exactly at the critical point `critPt m j`. -/
theorem abs_eval_le_abs_eval_critPt {m j : ℕ} (h : j + 1 < m) {s : ℝ}
    (hs : s ∈ Set.Icc (j : ℝ) (j + 1)) :
    |(descFactorialPoly ℝ m).eval s| ≤ |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  set f := descFactorialPoly ℝ m with hf
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (j : ℝ) ≤ j + 1)) (f * f).continuous.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  have hcrit := critPt_mem h
  have hpos : 0 < (f * f).eval (critPt m j) := by
    rw [eval_mul]
    exact mul_self_pos.mpr (eval_descFactorialPoly_ne_zero_of_mem_Ioo hcrit)
  have hle : (f * f).eval (critPt m j) ≤ (f * f).eval c :=
    hmax' _ (Set.Ioo_subset_Icc_self hcrit)
  have hj0 : f.eval (j : ℝ) = 0 :=
    (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j, by omega, rfl⟩
  have hj1 : f.eval ((j : ℝ) + 1) = 0 :=
    (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j + 1, h, by push_cast; ring⟩
  have hcIoo : c ∈ Set.Ioo (j : ℝ) (j + 1) := by
    refine ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
    · rintro rfl
      simp only [eval_mul, hj0, zero_mul] at hle hpos
      linarith
    · rintro rfl
      simp only [eval_mul, hj1, zero_mul] at hle hpos
      linarith
  have hlm : IsLocalMax (fun x => (f * f).eval x) c :=
    hmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)
  have hd := hlm.hasDerivAt_eq_zero ((f * f).hasDerivAt c)
  rw [derivative_mul, eval_add, eval_mul, eval_mul] at hd
  have hfc : f.eval c ≠ 0 := eval_descFactorialPoly_ne_zero_of_mem_Ioo hcIoo
  have hd' : (derivative f).eval c = 0 := by
    have h2 : f.eval c * (2 * (derivative f).eval c) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hfc
    · linarith
  have hceq := critPt_unique h hcIoo hd'
  have hs' : (f * f).eval s ≤ (f * f).eval (critPt m j) := hceq ▸ hmax' s hs
  rw [eval_mul, eval_mul] at hs'
  exact sq_le_sq.mp (by nlinarith)

/-- One inward step: `|f(ξ_{j+1})| < |f(ξ_j)|` whenever `j + 2 ≤ m / 2`. -/
theorem abs_eval_critPt_succ_lt {m j : ℕ} (hj : j + 2 ≤ m / 2) :
    |(descFactorialPoly ℝ m).eval (critPt m (j + 1))| <
      |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  have hm2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hjm : j + 1 + 1 < m := by omega
  set t := critPt m (j + 1) with ht
  have htmem := critPt_mem hjm
  push_cast at htmem
  have hsh := descFactorialPoly_eval_add_one (R := ℝ) m (t - 1)
  rw [sub_add_cancel] at hsh
  have hmR : 2 * t < m := by
    have : ((2 * (j + 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * (j + 2) ≤ m)
    push_cast at this
    linarith [htmem.2]
  have ht0 : 0 < t := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith [htmem.1]
  have hmem' : t - 1 ∈ Set.Ioo (j : ℝ) (j + 1) :=
    ⟨by linarith [htmem.1], by linarith [htmem.2]⟩
  have hf1 := eval_descFactorialPoly_ne_zero_of_mem_Ioo (m := m) hmem'
  have hle := abs_eval_le_abs_eval_critPt (m := m) (j := j) (by omega)
    (Set.Ioo_subset_Icc_self hmem')
  set f := descFactorialPoly ℝ m with hf
  have habs : |f.eval t| * ((m : ℝ) - t) = t * |f.eval (t - 1)| := by
    have h1 := congrArg abs hsh
    rw [abs_mul, abs_mul, show t - 1 - ((m : ℝ) - 1) = t - m by ring,
      abs_of_neg (by linarith : t - (m : ℝ) < 0), abs_of_pos ht0] at h1
    linarith
  have hpos : 0 < |f.eval (t - 1)| := abs_pos.mpr hf1
  have hlt : |f.eval t| < |f.eval (t - 1)| := by
    by_contra hcon
    have hcon' := not_lt.mp hcon
    nlinarith
  linarith

/-- **Strict inward decrease** of critical magnitudes:
`|f(ξ_0)| > |f(ξ_1)| > ⋯ > |f(ξ_{m/2 - 1})|`. -/
theorem abs_eval_critPt_lt_of_lt {m i j : ℕ} (hij : i < j) (hj : j + 1 ≤ m / 2) :
    |(descFactorialPoly ℝ m).eval (critPt m j)| <
      |(descFactorialPoly ℝ m).eval (critPt m i)| := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (abs_eval_critPt_succ_lt (by omega)) (ih h (by omega))
    · subst h
      exact abs_eval_critPt_succ_lt (by omega)

/-- Strict inward decrease as `StrictAntiOn` on the first half `{j | j < m / 2}`. -/
theorem strictAntiOn_abs_eval_critPt (m : ℕ) :
    StrictAntiOn (fun j => |(descFactorialPoly ℝ m).eval (critPt m j)|) (Set.Iio (m / 2)) :=
  fun _ _ _ hj hij => abs_eval_critPt_lt_of_lt hij (Set.mem_Iio.mp hj)

/-- Reflection of critical points: `ξ_{m-2-j} = m - 1 - ξ_j`. -/
theorem critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    critPt m (m - 2 - j) = (m : ℝ) - 1 - critPt m j := by
  have hmem := critPt_mem h
  have hj' : m - 2 - j + 1 < m := by omega
  symm
  apply critPt_unique hj'
  · have hc : ((m - 2 - j : ℕ) : ℝ) = (m : ℝ) - 2 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hc]
    constructor <;> linarith [hmem.1, hmem.2]
  · rw [eval_derivative_descFactorialPoly_reflect, eval_derivative_critPt h]
    simp

/-- Reflection of critical values: `f(ξ_{m-2-j}) = (-1)^m f(ξ_j)`. -/
theorem eval_critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    (descFactorialPoly ℝ m).eval (critPt m (m - 2 - j)) =
      (-1) ^ m * (descFactorialPoly ℝ m).eval (critPt m j) := by
  rw [critPt_reflect h, eval_descFactorialPoly_reflect]

theorem abs_eval_critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    |(descFactorialPoly ℝ m).eval (critPt m (m - 2 - j))| =
      |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  rw [eval_critPt_reflect h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Two critical points share a critical magnitude iff they coincide or are mirror images. -/
theorem abs_eval_critPt_eq_iff {m i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) :
    |(descFactorialPoly ℝ m).eval (critPt m i)| = |(descFactorialPoly ℝ m).eval (critPt m j)| ↔
      (i = j ∨ i + j = m - 2) := by
  constructor
  · intro heq
    have hinj : ∀ a b : ℕ, a + 1 ≤ m / 2 → b + 1 ≤ m / 2 →
        |(descFactorialPoly ℝ m).eval (critPt m a)| =
          |(descFactorialPoly ℝ m).eval (critPt m b)| → a = b := by
      intro a b ha hb hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (abs_eval_critPt_lt_of_lt h hb).ne'
      · exact h
      · exact absurd hab (abs_eval_critPt_lt_of_lt h ha).ne
    rcases le_total i (m - 2 - i) with hi' | hi' <;> rcases le_total j (m - 2 - j) with hj' | hj'
    · exact Or.inl (hinj i j (by omega) (by omega) heq)
    · have := hinj i (m - 2 - j) (by omega) (by omega)
        (by rw [abs_eval_critPt_reflect hj]; exact heq)
      omega
    · have := hinj (m - 2 - i) j (by omega) (by omega)
        (by rw [abs_eval_critPt_reflect hi]; exact heq)
      omega
    · have := hinj (m - 2 - i) (m - 2 - j) (by omega) (by omega)
        (by rw [abs_eval_critPt_reflect hi, abs_eval_critPt_reflect hj]; exact heq)
      omega
  · rintro (rfl | hij)
    · rfl
    · have : i = m - 2 - j := by omega
      subst this
      exact abs_eval_critPt_reflect hj

/-- **Critical-value fibres have size `≤ 2`**: any set of critical points of `(x)_m` sharing one
critical value has at most two elements. -/
theorem card_le_two_of_eval_critPt_eq {m : ℕ} (S : Finset ℕ) (hS : ∀ j ∈ S, j + 1 < m)
    (heq : ∀ i ∈ S, ∀ j ∈ S,
      (descFactorialPoly ℝ m).eval (critPt m i) = (descFactorialPoly ℝ m).eval (critPt m j)) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  · have hsub : S ⊆ {i0, m - 2 - i0} := by
      intro j hj
      have := (abs_eval_critPt_eq_iff (hS j hj) (hS i0 hi0)).mp (by rw [heq j hj i0 hi0])
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- For odd `o`, two critical points with equal critical values coincide. -/
theorem eq_of_eval_critPt_eq_of_odd {o : ℕ} (ho : Odd o) {i j : ℕ} (hi : i + 1 < o)
    (hj : j + 1 < o)
    (heq : (descFactorialPoly ℝ o).eval (critPt o i) = (descFactorialPoly ℝ o).eval (critPt o j)) :
    i = j := by
  rcases (abs_eval_critPt_eq_iff hi hj).mp (by rw [heq]) with h | h
  · exact h
  · exfalso
    have hi' : i = o - 2 - j := by omega
    rw [hi', eval_critPt_reflect hj, ho.neg_one_pow, neg_one_mul] at heq
    have h0 : (descFactorialPoly ℝ o).eval (critPt o j) = 0 := by linarith
    exact eval_descFactorialPoly_ne_zero_of_mem_Ioo (critPt_mem hj) h0

/-- **Proposition I, Step 1**: for odd `o`, all `o - 1` critical values of `(x)_o` are pairwise
distinct. -/
theorem odd_descFactorial_critical_values_injective {o : ℕ} (ho : Odd o) :
    Function.Injective (fun j : Fin (o - 1) => (descFactorialPoly ℝ o).eval (critPtFin o j)) := by
  intro i j h
  exact Fin.ext (eq_of_eval_critPt_eq_of_odd ho (by omega) (by omega) h)

/-- Packaged critical-point structure of `(x)_m` (`m ≥ 2`): `m - 1` strictly increasing real
critical points `ξ_j ∈ (j, j + 1)`, all simple, accounting for ALL complex critical points. -/
theorem descFactorialPoly_critical_points {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (critPtFin m) ∧
    (∀ j : Fin (m - 1), critPtFin m j ∈ Set.Ioo ((j : ℕ) : ℝ) ((j : ℕ) + 1)) ∧
    (∀ j, (derivative (descFactorialPoly ℝ m)).eval (critPtFin m j) = 0) ∧
    (∀ j, (derivative (derivative (descFactorialPoly ℝ m))).eval (critPtFin m j) ≠ 0) ∧
    (∀ z : ℂ, (derivative (descFactorialPoly ℂ m)).eval z = 0 ↔ ∃ j, z = (critPtFin m j : ℂ)) ∧
    (∀ z : ℂ, (derivative (descFactorialPoly ℂ m)).eval z = 0 →
      (derivative (derivative (descFactorialPoly ℂ m))).eval z ≠ 0) := by
  refine ⟨fun i j hij => critPt_lt_critPt hij (by have := j.isLt; omega),
    fun j => critPt_mem (by have := j.isLt; omega),
    fun j => eval_derivative_critPt (by have := j.isLt; omega),
    fun j => eval_derivative_derivative_critPt_ne_zero (by have := j.isLt; omega), fun z => ?_,
    fun z hz => eval_derivative_derivative_complex_ne_zero (by omega) hz⟩
  rw [eval_derivative_complex_eq_zero_iff (by omega)]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.isLt, rfl⟩

end CriticalValues

/-! ## Section 2: Theorem B.1 — the only shifted perfect powers are `m = 2, 4` -/

section ShiftedPower

/-- Explicit identity for `m = 2`: `(x)_2 + 1/4 = (x - 1/2)^2`. -/
theorem descFactorialPoly_two_add_quarter (K : Type*) [Field K] [CharZero K] :
    descFactorialPoly K 2 + C (1 / 4 : K) = (X - C (1 / 2 : K)) ^ 2 := by
  have hq : C (1 / 4 : K) = C (1 / 2 : K) ^ 2 := by
    rw [← C_pow]
    norm_num
  have hh : C (1 / 2 : K) + C (1 / 2 : K) = 1 := by
    rw [← C_add]
    norm_num
  simp only [descFactorialPoly, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, map_zero, map_one, sub_zero]
  rw [hq]
  linear_combination X * hh

/-- Explicit identity for `m = 4`: `(x)_4 + 1 = (x^2 - 3x + 1)^2`. -/
theorem descFactorialPoly_four_add_one (R : Type*) [CommRing R] :
    descFactorialPoly R 4 + C 1 = (X ^ 2 - 3 * X + 1) ^ 2 := by
  simp only [descFactorialPoly, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    map_natCast, map_one]
  push_cast
  ring

/-- Core of Theorem B.1 over `ℂ`: if `(x)_m + c = Q^r` with `m, r ≥ 2`, then `r = 2` (critical
points are simple) and `m ∈ {2, 4}` (critical-value fibres have size `≤ 2`). -/
theorem descFactorial_add_const_eq_pow_imp {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) {c : ℂ}
    {Q : ℂ[X]} (h : descFactorialPoly ℂ m + C c = Q ^ r) : r = 2 ∧ (m = 2 ∨ m = 4) := by
  classical
  have hdeg : m = r * Q.natDegree := by
    have h1 := congrArg natDegree h
    rwa [natDegree_add_C, natDegree_descFactorialPoly, natDegree_pow] at h1
  have hQdeg : 1 ≤ Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with h0 | h0
    · rw [h0, mul_zero] at hdeg
      omega
    · exact h0
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQdeg
  have hder : derivative (descFactorialPoly ℂ m + C c) = derivative (descFactorialPoly ℂ m) := by
    rw [derivative_add, derivative_C, add_zero]
  have hne : derivative (descFactorialPoly ℂ m) ≠ 0 := by
    rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]
    omega
  have hmult : ∀ z, rootMultiplicity z (descFactorialPoly ℂ m + C c) =
      r * rootMultiplicity z Q := by
    intro z
    rw [h, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
  have hle : ∀ z, rootMultiplicity z (descFactorialPoly ℂ m + C c) ≤ 2 := by
    intro z
    have h1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity
      (descFactorialPoly ℂ m + C c) z
    rw [hder] at h1
    have h2 := rootMultiplicity_derivative_descFactorialPoly_complex_le_one (m := m) (by omega) z
    omega
  obtain ⟨z0, hz0⟩ := Complex.exists_root (f := Q) (by
    rw [degree_eq_natDegree hQ0]
    exact_mod_cast hQdeg)
  have hz0m : 0 < rootMultiplicity z0 Q := (rootMultiplicity_pos hQ0).mpr hz0
  have hr2 : r = 2 := by
    have h1 := hle z0
    rw [hmult z0] at h1
    have h2 : r ≤ 2 := by nlinarith
    omega
  refine ⟨hr2, ?_⟩
  subst hr2
  have hnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    have h1 := hle z
    rw [hmult z] at h1
    omega
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  -- every root of `Q` is a critical point of `(x)_m`
  have hcrit : ∀ z ∈ Q.roots, ∃ j < m - 1, z = (critPt m j : ℂ) := by
    intro z hz
    have hzQ : Q.IsRoot z := (mem_roots hQ0).mp hz
    have h1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity
      (descFactorialPoly ℂ m + C c) z
    rw [hder] at h1
    have h2 : 2 ≤ rootMultiplicity z (descFactorialPoly ℂ m + C c) := by
      rw [hmult z]
      have := (rootMultiplicity_pos hQ0).mpr hzQ
      omega
    have hpos : 0 < rootMultiplicity z (derivative (descFactorialPoly ℂ m)) := by omega
    exact (eval_derivative_complex_eq_zero_iff (by omega) z).mp
      ((rootMultiplicity_pos hne).mp hpos)
  -- with common critical value `-c`
  have hval : ∀ j, ((critPt m j : ℝ) : ℂ) ∈ Q.roots →
      (((descFactorialPoly ℝ m).eval (critPt m j) : ℝ) : ℂ) = -c := by
    intro j hj
    have hzQ : Q.IsRoot ((critPt m j : ℝ) : ℂ) := (mem_roots hQ0).mp hj
    have h1 := congrArg (eval ((critPt m j : ℝ) : ℂ)) h
    rw [eval_add, eval_C, eval_pow, hzQ.eq_zero, eval_ofReal_descFactorialPoly] at h1
    linear_combination h1
  set S := (Finset.range (m - 1)).filter (fun j => ((critPt m j : ℝ) : ℂ) ∈ Q.roots) with hS
  have hsub : Q.roots.toFinset ⊆ S.image (fun j => ((critPt m j : ℝ) : ℂ)) := by
    intro z hz
    rw [Multiset.mem_toFinset] at hz
    obtain ⟨j, hj, rfl⟩ := hcrit z hz
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hz⟩, rfl⟩
  have hScard : S.card ≤ 2 := by
    apply card_le_two_of_eval_critPt_eq (m := m) S
    · intro j hj
      have := (Finset.mem_filter.mp hj).1
      rw [Finset.mem_range] at this
      omega
    · intro i hi j hj
      have h1 := hval i (Finset.mem_filter.mp hi).2
      have h2 := hval j (Finset.mem_filter.mp hj).2
      exact_mod_cast h1.trans h2.symm
  have hQle : Q.natDegree ≤ 2 := by
    calc Q.natDegree = Q.roots.toFinset.card := by
          rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
      _ ≤ (S.image (fun j => ((critPt m j : ℝ) : ℂ))).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ ≤ 2 := hScard
  omega

/-- **Theorem B.1** (over `ℂ`, fixed exponent): for `m, r ≥ 2`, `(x)_m + c = Q^r` is solvable
iff `r = 2` and `m ∈ {2, 4}` (`(x)_2 + 1/4 = (x - 1/2)^2`, `(x)_4 + 1 = (x^2 - 3x + 1)^2`). -/
theorem descFactorial_add_const_eq_pow_iff {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∃ (c : ℂ) (Q : ℂ[X]), descFactorialPoly ℂ m + C c = Q ^ r) ↔ (r = 2 ∧ (m = 2 ∨ m = 4)) := by
  constructor
  · rintro ⟨c, Q, h⟩
    exact descFactorial_add_const_eq_pow_imp hm hr h
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1 / 4, X - C (1 / 2), descFactorialPoly_two_add_quarter ℂ⟩
    · exact ⟨1, X ^ 2 - 3 * X + 1, descFactorialPoly_four_add_one ℂ⟩

/-- **Theorem B.1** (over `ℝ`, fixed exponent). -/
theorem descFactorial_add_const_eq_pow_iff_real {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∃ (c : ℝ) (Q : ℝ[X]), descFactorialPoly ℝ m + C c = Q ^ r) ↔ (r = 2 ∧ (m = 2 ∨ m = 4)) := by
  constructor
  · rintro ⟨c, Q, h⟩
    refine descFactorial_add_const_eq_pow_imp hm hr (c := (c : ℂ))
      (Q := Q.map Complex.ofRealHom) ?_
    have h' := congrArg (Polynomial.map Complex.ofRealHom) h
    rwa [Polynomial.map_add, map_descFactorialPoly, Polynomial.map_C, Polynomial.map_pow] at h'
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1 / 4, X - C (1 / 2), descFactorialPoly_two_add_quarter ℝ⟩
    · exact ⟨1, X ^ 2 - 3 * X + 1, descFactorialPoly_four_add_one ℝ⟩

/-- **Theorem B.1** (over `ℂ`, as in the report): `(x)_m + c = Q(x)^r` for some `r ≥ 2`, `c`, `Q`
iff `m ∈ {2, 4}`. -/
theorem exists_descFactorial_add_const_eq_pow_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ r, 2 ≤ r ∧ ∃ (c : ℂ) (Q : ℂ[X]), descFactorialPoly ℂ m + C c = Q ^ r) ↔
      (m = 2 ∨ m = 4) := by
  constructor
  · rintro ⟨r, hr, hex⟩
    exact ((descFactorial_add_const_eq_pow_iff hm hr).mp hex).2
  · intro h
    exact ⟨2, le_rfl, (descFactorial_add_const_eq_pow_iff hm le_rfl).mpr ⟨rfl, h⟩⟩

/-- **Theorem B.1** (over `ℝ`, as in the report). -/
theorem exists_descFactorial_add_const_eq_pow_iff_real {m : ℕ} (hm : 2 ≤ m) :
    (∃ r, 2 ≤ r ∧ ∃ (c : ℝ) (Q : ℝ[X]), descFactorialPoly ℝ m + C c = Q ^ r) ↔
      (m = 2 ∨ m = 4) := by
  constructor
  · rintro ⟨r, hr, hex⟩
    exact ((descFactorial_add_const_eq_pow_iff_real hm hr).mp hex).2
  · intro h
    exact ⟨2, le_rfl, (descFactorial_add_const_eq_pow_iff_real hm le_rfl).mpr ⟨rfl, h⟩⟩

end ShiftedPower

/-! ## Section 3: Proposition I, Step 4 — no composition `binom(H, m) = binom(x, e)`

### A Bertrand-type factorial obstruction -/

/-- **Bertrand core.** For `m, k ≥ 2`, `(m k)!` is never of the form `m! · D ^ m`: a Bertrand
prime `m k / 2 < p ≤ m k` divides `(m k)!` exactly once but does not divide `m!`. -/
theorem factorial_ne_factorial_mul_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (D : ℕ) :
    (m * k).factorial ≠ m.factorial * D ^ m := by
  intro h
  have hmk : 2 * m ≤ m * k := by nlinarith
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m * k / 2) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp2 : m * k < 2 * p := by omega
  have hpmk : p ≤ m * k := by omega
  have hmp : m < p := by omega
  have hpp : m * k < p ^ 2 := by nlinarith [hp.two_le]
  have hval : padicValNat p (m * k).factorial = 1 := by
    rw [padicValNat_factorial (b := 2) (Nat.log_lt_of_lt_pow (by omega) hpp)]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hD : D ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at h
    exact Nat.factorial_ne_zero _ h
  have hval2 : padicValNat p (m.factorial * D ^ m) = m * padicValNat p D := by
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ hD), padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (fun hd => absurd (hp.dvd_factorial.mp hd) (by omega)),
      zero_add]
  rw [h, hval2] at hval
  rcases Nat.eq_zero_or_pos (padicValNat p D) with h0 | h0
  · rw [h0, mul_zero] at hval
    exact absurd hval (by norm_num)
  · nlinarith

/-! ### `binom(X, e)` does not factor through `binom(X, m)` for `2 ≤ m < e` -/

private lemma nocomp_X_dvd_binomPoly {m : ℕ} (hm : 1 ≤ m) : (X : ℂ[X]) ∣ binomPoly ℂ m := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  have h := eval_natCast_binomPoly ℂ 0 m
  rw [Nat.choose_eq_zero_of_lt hm] at h
  simpa using h

/-- **Prop I, Step 4.** For `2 ≤ m < e` there is no complex polynomial `H` with
`binom(H, m) = binom(X, e)`. -/
theorem no_poly_comp_binom_eq_binom {m e : ℕ} (hm : 2 ≤ m) (hme : m < e) :
    ¬ ∃ H : ℂ[X], (binomPoly ℂ m).comp H = binomPoly ℂ e := by
  rintro ⟨H, hH⟩
  have hdeg : m * H.natDegree = e := by
    have := congrArg natDegree hH
    rwa [natDegree_comp, natDegree_binomPoly, natDegree_binomPoly] at this
  have hk2 : 2 ≤ H.natDegree := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hk0 : H.natDegree ≠ 0 := by omega
  -- leading coefficient
  have hlc : ((m.factorial : ℂ))⁻¹ * H.leadingCoeff ^ m = ((e.factorial : ℂ))⁻¹ := by
    have := congrArg leadingCoeff hH
    rwa [leadingCoeff_comp hk0, leadingCoeff_binomPoly, natDegree_binomPoly,
      leadingCoeff_binomPoly] at this
  -- roots of `H` are naturals `< e`
  have hc : ((e.factorial : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr e.factorial_ne_zero)
  have hbe0 : binomPoly ℂ e ≠ 0 := by
    intro h0
    have := natDegree_binomPoly ℂ e
    rw [h0, natDegree_zero] at this
    omega
  have hdvd : H ∣ binomPoly ℂ e := by
    obtain ⟨Q, hQ⟩ := nocomp_X_dvd_binomPoly (m := m) (by omega)
    exact ⟨Q.comp H, by rw [← hH, hQ, mul_comp, X_comp]⟩
  have hroots : ∀ z ∈ H.roots, ∃ j : ℕ, j < e ∧ z = (j : ℂ) := by
    intro z hz
    have h1 := Multiset.mem_of_le (roots.le_of_dvd hbe0 hdvd) hz
    rw [binomPoly, roots_C_mul _ hc, roots_descFactorialPoly, Multiset.mem_map] at h1
    obtain ⟨j, hj, rfl⟩ := h1
    exact ⟨j, Multiset.mem_range.mp hj, rfl⟩
  -- factorization
  have hfac : C H.leadingCoeff * (H.roots.map fun a => X - C a).prod = H :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  -- a point where `H = 1`
  obtain ⟨z₁, hz₁⟩ : ∃ z, IsRoot (H - 1) z := by
    apply Complex.exists_root
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega)]
    omega
  have hHz₁ : H.eval z₁ = 1 := by
    rw [IsRoot.def, eval_sub, eval_one, sub_eq_zero] at hz₁
    exact hz₁
  have hz₁nat : ∃ i : ℕ, z₁ = (i : ℂ) := by
    have h1 : (binomPoly ℂ e).eval z₁ = 0 := by
      rw [← hH, eval_comp, hHz₁, ← Nat.cast_one, eval_natCast_binomPoly,
        Nat.choose_eq_zero_of_lt (by omega : 1 < m), Nat.cast_zero]
    rw [binomPoly, eval_mul, eval_C, mul_eq_zero, or_iff_right hc,
      eval_descFactorialPoly_eq_zero_iff] at h1
    obtain ⟨j, -, hj⟩ := h1
    exact ⟨j, hj⟩
  obtain ⟨i₁, rfl⟩ := hz₁nat
  -- the product `∏ (i₁ - a)` over the roots is an integer
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (D : ℂ) = (H.roots.map fun a => (i₁ : ℂ) - a).prod := by
    apply Multiset.prod_induction (fun w : ℂ => ∃ D : ℤ, (D : ℂ) = w)
    · rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x * y, by push_cast; ring⟩
    · exact ⟨1, by simp⟩
    · intro w hw
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hw
      obtain ⟨j, -, rfl⟩ := hroots a ha
      exact ⟨(i₁ : ℤ) - j, by push_cast; ring⟩
  have hone : H.leadingCoeff * D = 1 := by
    have := congrArg (eval (i₁ : ℂ)) hfac
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hHz₁] at this
    rw [hD]
    simpa [Function.comp_def] using this
  -- `e! = m! D ^ m`
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have he0 : (e.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.factorial_ne_zero
  have hlam : H.leadingCoeff ^ m = (m.factorial : ℂ) * ((e.factorial : ℂ))⁻¹ := by
    rw [← hlc, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
  have hC : ((e.factorial : ℤ) : ℂ) = ((m.factorial * D ^ m : ℤ) : ℂ) := by
    push_cast
    calc (e.factorial : ℂ) = e.factorial * (H.leadingCoeff * D) ^ m := by
          rw [hone, one_pow, mul_one]
      _ = e.factorial * H.leadingCoeff ^ m * (D : ℂ) ^ m := by ring
      _ = m.factorial * (D : ℂ) ^ m := by
          rw [hlam]; field_simp
  have hZ := congrArg Int.natAbs (Int.cast_injective hC)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, ← hdeg] at hZ
  exact factorial_ne_factorial_mul_pow hm hk2 D.natAbs hZ

/-! ## Section 4: Ehrenfeucht — irreducibility of `A(x) - B(y)` for coprime degrees

We show that `A(X₀) - B(X₁)` is irreducible in `K[X₀, X₁]` whenever `deg A` and `deg B` are
coprime and positive. Writing `a = deg A`, `b = deg B`, give `X₀` weight `b` and `X₁` weight `a`.
The top weighted component of `A(X₀) - B(X₁)` is `lc(A) X₀ ^ a - lc(B) X₁ ^ b`, of weight `a * b`.
Since `gcd a b = 1`, every monomial of weight `< a * b` is the only monomial of its weight, so a
non-trivial factorisation would make that top component a monomial, which it is not. The weighted
degree is realised as the `T`-degree under the substitution `X₀ ↦ X₀ T ^ b`, `X₁ ↦ X₁ T ^ a`.
-/

section Ehrenfeucht

/-- `A(X₀) - B(X₁)` in `MvPolynomial (Fin 2) K`. -/
noncomputable def sepDiffMv {K : Type*} [Field K] (A B : K[X]) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X 0) A - Polynomial.aeval (MvPolynomial.X 1) B

variable {K : Type*} [Field K]

/-- The weight substitution `X₀ ↦ X₀ T ^ b`, `X₁ ↦ X₁ T ^ a` into `(MvPolynomial (Fin 2) K)[T]`;
the `T`-degree of the image of a polynomial is its weighted degree. -/
private noncomputable def ehren_sigma (K : Type*) [Field K] (a b : ℕ) :
    MvPolynomial (Fin 2) K →ₐ[K] (MvPolynomial (Fin 2) K)[X] :=
  MvPolynomial.aeval fun i => C (MvPolynomial.X i) * X ^ (if i = 0 then b else a)

private theorem ehren_sigma_X_zero (a b : ℕ) :
    ehren_sigma K a b (MvPolynomial.X 0) = C (MvPolynomial.X 0) * X ^ b := by
  simp [ehren_sigma]

private theorem ehren_sigma_X_one (a b : ℕ) :
    ehren_sigma K a b (MvPolynomial.X 1) = C (MvPolynomial.X 1) * X ^ a := by
  simp [ehren_sigma]

private theorem ehren_sigma_monomial (a b : ℕ) (d : Fin 2 →₀ ℕ) (c : K) :
    ehren_sigma K a b (MvPolynomial.monomial d c) =
      C (MvPolynomial.monomial d c) * X ^ (d 0 * b + d 1 * a) := by
  rw [ehren_sigma, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_pow, ← pow_mul, pow_add, map_mul, map_pow,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem ehren_coeff_sigma (a b : ℕ) (P : MvPolynomial (Fin 2) K) (n : ℕ)
    (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d ((ehren_sigma K a b P).coeff n) =
      if d 0 * b + d 1 * a = n then MvPolynomial.coeff d P else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [ehren_sigma_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases hed : e = d
    · subst hed
      by_cases hn : e 0 * b + e 1 * a = n
      · simp [hn]
      · simp [hn, Ne.symm hn]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hed]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp

private theorem ehren_coeff_eq (a b : ℕ) (P : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d P =
      MvPolynomial.coeff d ((ehren_sigma K a b P).coeff (d 0 * b + d 1 * a)) := by
  rw [ehren_coeff_sigma, if_pos rfl]

private theorem ehren_sigma_ne_zero (a b : ℕ) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    ehren_sigma K a b P ≠ 0 := by
  intro h
  apply hP
  ext d
  rw [ehren_coeff_eq a b, h, Polynomial.coeff_zero, MvPolynomial.coeff_zero]

private theorem ehren_isUnit_of_natDegree_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (h : (ehren_sigma K a b P).natDegree = 0) :
    IsUnit P := by
  have hC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
    ext d
    rw [MvPolynomial.coeff_C]
    split_ifs with hd
    · rw [hd]
    · have hpos : 0 < d 0 * b + d 1 * a := by
        by_contra hcon
        apply hd
        have h0 : d 0 = 0 := by nlinarith
        have h1 : d 1 = 0 := by nlinarith
        exact (Finsupp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)).symm
      rw [ehren_coeff_eq a b, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        MvPolynomial.coeff_zero]
  have hc : MvPolynomial.coeff 0 P ≠ 0 := fun h0 => hP (by rw [hC, h0, map_zero])
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem ehren_key {a b N : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hN : N < a * b)
    {d e : Fin 2 →₀ ℕ} (hd : d 0 * b + d 1 * a = N) (he : e 0 * b + e 1 * a = N) : d = e := by
  have hd0 : d 0 < a := by nlinarith
  have he0 : e 0 < a := by nlinarith
  have hcast : ((d 0 : ℤ) * b + d 1 * a) = e 0 * b + e 1 * a := by
    exact_mod_cast hd.trans he.symm
  have hdvd : (a : ℤ) ∣ ((d 0 : ℤ) - e 0) * b := ⟨(e 1 : ℤ) - d 1, by linear_combination hcast⟩
  have h1 : (a : ℤ) ∣ (d 0 : ℤ) - e 0 := hab.isCoprime.dvd_of_dvd_mul_right hdvd
  have h2 : (d 0 : ℤ) - e 0 = 0 :=
    Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  have h3 : d 0 = e 0 := by omega
  have h4 : d 1 = e 1 := by
    have : d 1 * a = e 1 * a := by rw [h3] at hd; linarith
    exact Nat.eq_of_mul_eq_mul_right ha this
  exact Finsupp.ext (Fin.forall_fin_two.mpr ⟨h3, h4⟩)

private theorem ehren_exists_monomial {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) K) {N : ℕ} (hN : N < a * b) :
    ∃ d c, (ehren_sigma K a b P).coeff N = MvPolynomial.monomial d c := by
  by_cases h0 : (ehren_sigma K a b P).coeff N = 0
  · exact ⟨0, 0, by rw [h0, map_zero]⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hdN : d 0 * b + d 1 * a = N := by
    by_contra hne
    rw [ehren_coeff_sigma, if_neg hne] at hd
    exact hd rfl
  refine ⟨d, MvPolynomial.coeff d ((ehren_sigma K a b P).coeff N), ?_⟩
  ext e
  rw [MvPolynomial.coeff_monomial]
  split_ifs with hde
  · rw [hde]
  · rw [ehren_coeff_sigma, if_neg fun he => hde (ehren_key hab ha hN hdN he)]

private theorem ehren_aeval_C_mul_X_pow (A : K[X]) {r : MvPolynomial (Fin 2) K} (hr : r ≠ 0)
    {k : ℕ} (hk : k ≠ 0) :
    (Polynomial.aeval (C r * X ^ k) A).natDegree = A.natDegree * k ∧
      (Polynomial.aeval (C r * X ^ k) A).leadingCoeff =
        MvPolynomial.C A.leadingCoeff * r ^ A.natDegree := by
  have hinj : Function.Injective (algebraMap K (MvPolynomial (Fin 2) K)) :=
    (algebraMap K _).injective
  have hdeg : (C r * X ^ k : (MvPolynomial (Fin 2) K)[X]).natDegree = k :=
    natDegree_C_mul_X_pow k r hr
  rw [← Polynomial.aeval_map_algebraMap (MvPolynomial (Fin 2) K), ← Polynomial.comp_eq_aeval,
    natDegree_comp, leadingCoeff_comp (by rw [hdeg]; exact hk),
    natDegree_map_eq_of_injective hinj, leadingCoeff_map_of_injective hinj, hdeg,
    leadingCoeff_C_mul_X_pow]
  exact ⟨rfl, rfl⟩

private theorem ehren_single_ne {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (Finsupp.single (1 : Fin 2) b) ≠ Finsupp.single 0 a := by
  intro h
  have := DFunLike.congr_fun h 0
  simp at this
  omega

private theorem ehren_coeff_lead {a b : ℕ} (ha : 1 ≤ a) (u v : K) :
    MvPolynomial.coeff (Finsupp.single 0 a) (MvPolynomial.C u * MvPolynomial.X 0 ^ a -
        MvPolynomial.C v * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) = u ∧
      MvPolynomial.coeff (Finsupp.single 1 b) (MvPolynomial.C u * MvPolynomial.X 0 ^ a -
        MvPolynomial.C v * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) = -v := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    if_pos rfl, if_pos rfl, if_neg (ehren_single_ne ha b), if_neg (ehren_single_ne ha b).symm]
  exact ⟨sub_zero u, zero_sub v⟩

private theorem ehren_sigma_sepDiffMv {A B : K[X]} (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) :
    (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).natDegree =
        A.natDegree * B.natDegree ∧
      (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).leadingCoeff =
        MvPolynomial.C A.leadingCoeff * MvPolynomial.X 0 ^ A.natDegree -
          MvPolynomial.C B.leadingCoeff * MvPolynomial.X 1 ^ B.natDegree := by
  have hF : ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B) =
      Polynomial.aeval (C (MvPolynomial.X 0) * X ^ B.natDegree) A -
        Polynomial.aeval (C (MvPolynomial.X 1) * X ^ A.natDegree) B := by
    rw [sepDiffMv, map_sub, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      ehren_sigma_X_zero, ehren_sigma_X_one]
  obtain ⟨hd1, hl1⟩ := ehren_aeval_C_mul_X_pow A (MvPolynomial.X_ne_zero 0)
    (k := B.natDegree) (by omega)
  obtain ⟨hd2, hl2⟩ := ehren_aeval_C_mul_X_pow B (MvPolynomial.X_ne_zero 1)
    (k := A.natDegree) (by omega)
  have hcoeff : (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).coeff
      (A.natDegree * B.natDegree) =
        MvPolynomial.C A.leadingCoeff * MvPolynomial.X 0 ^ A.natDegree -
          MvPolynomial.C B.leadingCoeff * MvPolynomial.X 1 ^ B.natDegree := by
    rw [hF, coeff_sub, ← hl1, ← hl2, leadingCoeff, leadingCoeff, hd1, hd2,
      mul_comm B.natDegree A.natDegree]
  have hne : (MvPolynomial.C A.leadingCoeff * MvPolynomial.X 0 ^ A.natDegree -
      MvPolynomial.C B.leadingCoeff * MvPolynomial.X 1 ^ B.natDegree : MvPolynomial (Fin 2) K) ≠
        0 := by
    intro h
    have h1 := (ehren_coeff_lead hA A.leadingCoeff B.leadingCoeff (b := B.natDegree)).1
    rw [h, MvPolynomial.coeff_zero] at h1
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hA) h1.symm
  have hle : (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).natDegree ≤
      A.natDegree * B.natDegree := by
    rw [hF]
    refine (natDegree_sub_le _ _).trans ?_
    rw [hd1, hd2, mul_comm B.natDegree A.natDegree, max_self]
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ hne)
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcoeff]

/-- If `deg A` and `deg B` are positive and coprime, then `A(X₀) - B(X₁)` is irreducible. -/
theorem sepDiffMv_irreducible_of_coprime {A B : K[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree) (hAB : Nat.Coprime A.natDegree B.natDegree) :
    Irreducible (sepDiffMv A B) := by
  obtain ⟨hdeg, hlc⟩ := ehren_sigma_sepDiffMv hA hB
  have hab : 1 ≤ A.natDegree * B.natDegree := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
  · have := natDegree_eq_zero_of_isUnit (hu.map (ehren_sigma K A.natDegree B.natDegree))
    omega
  have hF0 : sepDiffMv A B ≠ 0 := by
    intro h
    rw [h, map_zero, natDegree_zero] at hdeg
    omega
  have hG0 : G ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [hGH, zero_mul])
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [hGH, mul_zero])
  have hσG := ehren_sigma_ne_zero A.natDegree B.natDegree hG0
  have hσH := ehren_sigma_ne_zero A.natDegree B.natDegree hH0
  have hmul : ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B) =
      ehren_sigma K A.natDegree B.natDegree G * ehren_sigma K A.natDegree B.natDegree H := by
    rw [hGH, map_mul]
  have hsum : (ehren_sigma K A.natDegree B.natDegree G).natDegree +
      (ehren_sigma K A.natDegree B.natDegree H).natDegree = A.natDegree * B.natDegree := by
    rw [← natDegree_mul hσG hσH, ← hmul, hdeg]
  by_cases hG : (ehren_sigma K A.natDegree B.natDegree G).natDegree = 0
  · exact Or.inl (ehren_isUnit_of_natDegree_eq_zero hA hB hG0 hG)
  by_cases hH : (ehren_sigma K A.natDegree B.natDegree H).natDegree = 0
  · exact Or.inr (ehren_isUnit_of_natDegree_eq_zero hA hB hH0 hH)
  exfalso
  obtain ⟨dG, cG, hG'⟩ := ehren_exists_monomial hAB hA G
    (N := (ehren_sigma K A.natDegree B.natDegree G).natDegree) (by omega)
  obtain ⟨dH, cH, hH'⟩ := ehren_exists_monomial hAB hA H
    (N := (ehren_sigma K A.natDegree B.natDegree H).natDegree) (by omega)
  have hlcmul : (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).leadingCoeff =
      MvPolynomial.monomial (dG + dH) (cG * cH) := by
    rw [hmul, leadingCoeff_mul, leadingCoeff, leadingCoeff, hG', hH', MvPolynomial.monomial_mul]
  rw [hlc] at hlcmul
  obtain ⟨h1, h2⟩ := ehren_coeff_lead hA A.leadingCoeff B.leadingCoeff (b := B.natDegree)
  rw [hlcmul, MvPolynomial.coeff_monomial] at h1 h2
  have hlcA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hA)
  have hlcB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hB)
  split_ifs at h1 h2 with e1 e2 e2
  · exact ehren_single_ne hA B.natDegree (e2.symm.trans e1)
  · exact hlcB (neg_eq_zero.mp h2.symm)
  · exact hlcA h1.symm
  · exact hlcA h1.symm

/-- `MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X]`, sending `X₀ ↦ X` and `X₁ ↦ C X`. -/
private noncomputable def ehren_equiv (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

private theorem ehren_equiv_sepDiffMv (A B : K[X]) :
    ehren_equiv K (sepDiffMv A B) = A.map (C : K →+* K[X]) - C B := by
  have h0 : ehren_equiv K (MvPolynomial.X 0) = X := by
    simp [ehren_equiv, MvPolynomial.finSuccEquiv_X_zero]
  have h1 : ehren_equiv K (MvPolynomial.X 1) = C X := by
    have : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = MvPolynomial.X (Fin.succ 0) := rfl
    simp [ehren_equiv, this, MvPolynomial.finSuccEquiv_X_succ]
  rw [sepDiffMv, map_sub, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, h0, h1,
    Polynomial.aeval_X_left_eq_map, ← Polynomial.CAlgHom_apply (R := K),
    Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply, Polynomial.CAlgHom_apply,
    Polynomial.algebraMap_eq]

/-- `sepDiffMv_irreducible_of_coprime` in `K[X][X]`: `A(Y) - B(X)`, with `Y` the outer variable. -/
theorem sepDiff_irreducible_of_coprime {A B : K[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree) (hAB : Nat.Coprime A.natDegree B.natDegree) :
    Irreducible (A.map (C : K →+* K[X]) - C B) := by
  rw [← ehren_equiv_sepDiffMv]
  exact (sepDiffMv_irreducible_of_coprime hA hB hAB).map (ehren_equiv K)

/-- `binom(Y, a) - binom(X, b)` is irreducible in `K[X][X]` for coprime `a, b ≥ 1`. -/
theorem binom_sub_binom_irreducible_of_coprime [CharZero K] {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    Irreducible ((binomPoly K a).map (C : K →+* K[X]) - C (binomPoly K b)) :=
  sepDiff_irreducible_of_coprime (by rwa [natDegree_binomPoly]) (by rwa [natDegree_binomPoly])
    (by rwa [natDegree_binomPoly, natDegree_binomPoly])

/-- `binom(X₀, a) - binom(X₁, b)` is irreducible in `K[X₀, X₁]` for coprime `a, b ≥ 1`. -/
theorem binom_sub_binom_irreducible_of_coprime_mv [CharZero K] {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    Irreducible (sepDiffMv (binomPoly K a) (binomPoly K b)) :=
  sepDiffMv_irreducible_of_coprime (by rwa [natDegree_binomPoly]) (by rwa [natDegree_binomPoly])
    (by rwa [natDegree_binomPoly, natDegree_binomPoly])

end Ehrenfeucht

/-! ## Section 5: Theorem C.1 — the universal zero-sum height floor -/

/-- `G = gcd_i (u_i m_i)`. -/
def zeroSumGcd {r : ℕ} (m : Fin r → ℕ) (u : Fin r → ℤ) : ℤ :=
  Finset.univ.gcd (fun i => u i * (m i : ℤ))

/-- `S₊ = ∑_{u_i > 0} u_i`. -/
def zeroSumSplus {r : ℕ} (u : Fin r → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < u i), u i

section ZeroSum

variable {r : ℕ}

private lemma zs_dvd (m : Fin r → ℕ) (u : Fin r → ℤ) (i : Fin r) :
    zeroSumGcd m u ∣ u i * (m i : ℤ) :=
  Finset.gcd_dvd (Finset.mem_univ i)

private lemma zs_nonneg (m : Fin r → ℕ) (u : Fin r → ℤ) : 0 ≤ zeroSumGcd m u :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

private lemma zs_abs_mul (u : Fin r → ℤ) (n : ℕ) (i : Fin r) :
    |u i| * (n : ℤ) = |u i * (n : ℤ)| := by
  rw [abs_mul, Nat.abs_cast]

private lemma zs_dvd_abs (m : Fin r → ℕ) (u : Fin r → ℤ) (i : Fin r) :
    zeroSumGcd m u ∣ |u i| * (m i : ℤ) := by
  rw [zs_abs_mul]
  exact (dvd_abs _ _).mpr (zs_dvd m u i)

private lemma zs_le (m : Fin r → ℕ) (u : Fin r → ℤ) (hm1 : ∀ i, 1 ≤ m i) (i : Fin r)
    (hi : u i ≠ 0) : zeroSumGcd m u ≤ |u i| * (m i : ℤ) :=
  Int.le_of_dvd (mul_pos (abs_pos.mpr hi) (by exact_mod_cast hm1 i)) (zs_dvd_abs m u i)

private lemma zs_pos (m : Fin r → ℕ) (u : Fin r → ℤ) (hm1 : ∀ i, 1 ≤ m i) (i : Fin r)
    (hi : u i ≠ 0) : 0 < zeroSumGcd m u := by
  refine lt_of_le_of_ne (zs_nonneg m u) (Ne.symm fun h => ?_)
  rw [zeroSumGcd, Finset.gcd_eq_zero_iff] at h
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h1
  · exact hi h1
  · have := hm1 i
    omega

private lemma zs_le_max (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hm1 : ∀ i, 1 ≤ m i) (imax : Fin r) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) (i : Fin r)
    (hi : u i ≠ 0) : zeroSumGcd m u ≤ |u i| * (m imax : ℤ) := by
  have h1 := zs_le m u hm1 i hi
  have h2 : (m i : ℤ) ≤ m imax := by exact_mod_cast hm.monotone (hmax i hi)
  have h3 : 0 ≤ |u i| := abs_nonneg _
  nlinarith

private lemma zs_lt_max (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hm1 : ∀ i, 1 ≤ m i) (imax : Fin r) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) (i : Fin r)
    (hi : u i ≠ 0) (hne : i ≠ imax) : zeroSumGcd m u < |u i| * (m imax : ℤ) := by
  have h1 := zs_le m u hm1 i hi
  have h2 : (m i : ℤ) < m imax := by exact_mod_cast hm (lt_of_le_of_ne (hmax i hi) hne)
  have h3 : 0 < |u i| := abs_pos.mpr hi
  nlinarith

/-- Two distinct support indices on the same side force a strict inequality. -/
private lemma zs_two_lt (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hm1 : ∀ i, 1 ≤ m i) (imax : Fin r) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) {j k : Fin r}
    (hjk : j ≠ k) (hj : u j ≠ 0) (hk : u k ≠ 0) {S : ℤ} (hS : |u j| + |u k| ≤ S) :
    2 * zeroSumGcd m u < S * m imax := by
  have hM : (0 : ℤ) ≤ m imax := by positivity
  have h1 := mul_le_mul_of_nonneg_right hS hM
  have hj1 := zs_le_max m hm u hm1 imax hmax j hj
  have hk1 := zs_le_max m hm u hm1 imax hmax k hk
  rcases ne_or_eq j imax with hji | rfl
  · have := zs_lt_max m hm u hm1 imax hmax j hj hji
    linarith
  · have := zs_lt_max m hm u hm1 j hmax k hk hjk.symm
    linarith

/-- `S₊ = S₋` for a zero-sum vector. -/
private lemma zs_splus_eq (u : Fin r → ℤ) (hsum : ∑ i, u i = 0) :
    zeroSumSplus u = ∑ i ∈ Finset.univ.filter (fun i => u i < 0), -u i := by
  rw [zeroSumSplus, Finset.sum_filter, Finset.sum_filter]
  have h : ∑ i, ((if 0 < u i then u i else 0) - (if u i < 0 then -u i else 0)) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  rwa [Finset.sum_sub_distrib, sub_eq_zero] at h

/-- Multiples of `G` in `(0, y)` when `G ∣ y`. -/
private lemma zs_mult_aux {G x y : ℤ} (hG : 0 < G) (hx : G ∣ x) (hy : G ∣ y) (hx0 : 0 < x)
    (hxy : x < y) : 2 * G ≤ y ∧ (2 * G = y → 2 * x = y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  have hp : 0 < p := pos_of_mul_pos_right hx0 hG.le
  have hpq : p < q := lt_of_mul_lt_mul_left hxy hG.le
  refine ⟨by nlinarith, fun h => ?_⟩
  have hq : q = 2 := mul_left_cancel₀ hG.ne' (by linarith)
  have hp1 : p = 1 := by omega
  subst hq hp1
  ring

/-- Structure of a zero-sum vector supported on two indices `{i0, imax}`. -/
private lemma zs_two_support (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hsum : ∑ i, u i = 0) (imax : Fin r) (himax : u imax ≠ 0)
    (hmax : ∀ i, u i ≠ 0 → i ≤ imax) (i0 : Fin r) (hi0 : i0 ≠ imax)
    (hsupp : ∀ i, u i ≠ 0 → i = i0 ∨ i = imax) :
    zeroSumSplus u = |u imax| ∧ zeroSumGcd m u ∣ |u imax| * m i0 ∧
      zeroSumGcd m u ∣ |u imax| * m imax ∧ (m i0 : ℤ) < m imax ∧
      (m imax = 2 * m i0 → |u imax| * m i0 ∣ zeroSumGcd m u) := by
  have hzero : ∀ x, x ≠ i0 ∧ x ≠ imax → u x = 0 := fun x hx => by
    by_contra h
    rcases hsupp x h with h1 | h1
    exacts [hx.1 h1, hx.2 h1]
  have h2 : u i0 + u imax = 0 := by rw [← hsum, Fintype.sum_eq_add i0 imax hi0 hzero]
  have hu0 : u i0 = -u imax := by omega
  have habs : |u i0| = |u imax| := by rw [hu0, abs_neg]
  have hdvd0 : |u imax| * (m i0 : ℤ) ∣ u i0 * m i0 := by
    rw [← habs, zs_abs_mul]
    exact abs_dvd_self _
  refine ⟨?_, ?_, zs_dvd_abs m u imax, ?_, fun h2m => ?_⟩
  · rw [zeroSumSplus, Finset.sum_filter,
      Fintype.sum_eq_add i0 imax hi0 (fun x hx => by simp [hzero x hx])]
    rcases lt_or_gt_of_ne himax with h | h
    · rw [abs_of_neg h, if_pos (by omega : 0 < u i0), if_neg (by omega)]
      omega
    · rw [abs_of_pos h, if_neg (by omega : ¬ 0 < u i0), if_pos h]
      omega
  · rw [← habs]
    exact zs_dvd_abs m u i0
  · exact_mod_cast hm (lt_of_le_of_ne (hmax i0 (by omega)) hi0)
  · refine Finset.dvd_gcd fun i _ => ?_
    by_cases hi : u i = 0
    · rw [hi, zero_mul]
      exact dvd_zero _
    rcases hsupp i hi with rfl | rfl
    · exact hdvd0
    · have h3 : |u i| * (m i0 : ℤ) ∣ u i * m i0 := by
        rw [zs_abs_mul]
        exact abs_dvd_self _
      rw [h2m, Nat.cast_mul, Nat.cast_ofNat]
      exact h3.trans ⟨2, by ring⟩

end ZeroSum

/-- **Theorem C.1 (universal zero-sum height floor), integer form.** For `1 ≤ m_1 < ⋯ < m_r`
and a nonzero zero-sum `u ∈ ℤ^r` with largest support index `imax`,
`G = gcd_i (u_i m_i)` and `S₊ = ∑_{u_i > 0} u_i` satisfy `0 < G` and `2 G ≤ S₊ m_imax`, with
equality iff `u` is supported on two indices `{i0, imax}` with `m_imax = 2 m_i0`. -/
theorem zero_sum_height_floor_int {r : ℕ} (m : Fin r → ℕ) (hm : StrictMono m)
    (hm1 : ∀ i, 1 ≤ m i) (u : Fin r → ℤ) (hsum : ∑ i, u i = 0) (imax : Fin r)
    (himax : u imax ≠ 0) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) :
    0 < zeroSumGcd m u ∧ 2 * zeroSumGcd m u ≤ zeroSumSplus u * m imax ∧
      (2 * zeroSumGcd m u = zeroSumSplus u * m imax ↔
        ∃ i0, i0 ≠ imax ∧ (∀ i, u i ≠ 0 → i = i0 ∨ i = imax) ∧ m imax = 2 * m i0) := by
  have hGpos : 0 < zeroSumGcd m u := zs_pos m u hm1 imax himax
  have key : 2 * zeroSumGcd m u < zeroSumSplus u * m imax ∨
      ∃ i0, i0 ≠ imax ∧ ∀ i, u i ≠ 0 → i = i0 ∨ i = imax := by
    by_cases hP : ∃ j k, j ≠ k ∧ 0 < u j ∧ 0 < u k
    · obtain ⟨j, k, hjk, hj, hk⟩ := hP
      refine Or.inl (zs_two_lt m hm u hm1 imax hmax hjk hj.ne' hk.ne' ?_)
      rw [abs_of_pos hj, abs_of_pos hk]
      exact Finset.add_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) hjk
    by_cases hN : ∃ j k, j ≠ k ∧ u j < 0 ∧ u k < 0
    · obtain ⟨j, k, hjk, hj, hk⟩ := hN
      refine Or.inl (zs_two_lt m hm u hm1 imax hmax hjk hj.ne hk.ne ?_)
      rw [abs_of_neg hj, abs_of_neg hk, zs_splus_eq u hsum]
      exact Finset.add_le_sum (f := fun i => -u i)
        (fun i hi => neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) hjk
    right
    push Not at hP hN
    rcases lt_or_gt_of_ne himax with hneg | hpos
    · obtain ⟨p, hp⟩ : ∃ p, 0 < u p := by
        by_contra! hcon
        exact himax ((Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hcon i)).mp hsum imax
          (Finset.mem_univ _))
      refine ⟨p, fun h => by subst h; omega, fun i hi => ?_⟩
      rcases lt_or_gt_of_ne hi with h1 | h1
      · right
        by_contra h2
        have := hN i imax h2 h1
        omega
      · left
        by_contra h2
        have := hP i p h2 h1
        omega
    · obtain ⟨n, hn⟩ : ∃ n, u n < 0 := by
        by_contra! hcon
        exact himax ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcon i)).mp hsum imax
          (Finset.mem_univ _))
      refine ⟨n, fun h => by subst h; omega, fun i hi => ?_⟩
      rcases lt_or_gt_of_ne hi with h1 | h1
      · left
        by_contra h2
        have := hN i n h2 h1
        omega
      · right
        by_contra h2
        have := hP i imax h2 h1
        omega
  -- the two-support case
  have hpair : ∀ i0, i0 ≠ imax → (∀ i, u i ≠ 0 → i = i0 ∨ i = imax) →
      2 * zeroSumGcd m u ≤ zeroSumSplus u * m imax ∧
        (2 * zeroSumGcd m u = zeroSumSplus u * m imax → m imax = 2 * m i0) := by
    intro i0 hi0 hsupp
    obtain ⟨hS, hx, hy, hlt, -⟩ := zs_two_support m hm u hsum imax himax hmax i0 hi0 hsupp
    have ha : 0 < |u imax| := abs_pos.mpr himax
    have hm0 : (0 : ℤ) < m i0 := by exact_mod_cast hm1 i0
    obtain ⟨h1, h2⟩ := zs_mult_aux hGpos hx hy (mul_pos ha hm0)
      (mul_lt_mul_of_pos_left hlt ha)
    rw [hS]
    refine ⟨h1, fun h => ?_⟩
    have h3 := h2 h
    have h4 : (m imax : ℤ) = 2 * m i0 := by nlinarith
    exact_mod_cast h4
  refine ⟨hGpos, ?_, ⟨fun heq => ?_, ?_⟩⟩
  · rcases key with h | ⟨i0, hi0, hsupp⟩
    · exact h.le
    · exact (hpair i0 hi0 hsupp).1
  · rcases key with h | ⟨i0, hi0, hsupp⟩
    · exact absurd heq h.ne
    · exact ⟨i0, hi0, hsupp, (hpair i0 hi0 hsupp).2 heq⟩
  · rintro ⟨i0, hi0, hsupp, h2m⟩
    obtain ⟨hS, hx, -, -, hdvd⟩ := zs_two_support m hm u hsum imax himax hmax i0 hi0 hsupp
    have hG : zeroSumGcd m u = |u imax| * m i0 :=
      Int.dvd_antisymm (zs_nonneg m u) (by positivity) hx (hdvd h2m)
    rw [hS, hG, h2m]
    push_cast
    ring

/-- **Theorem C.1 (universal zero-sum height floor), real form:**
`S₊ / G ≥ 2 / m_imax`, with equality iff `u` is supported on two indices `{i0, imax}` with
`m_imax = 2 m_i0`. -/
theorem zero_sum_height_floor {r : ℕ} (m : Fin r → ℕ) (hm : StrictMono m)
    (hm1 : ∀ i, 1 ≤ m i) (u : Fin r → ℤ) (hsum : ∑ i, u i = 0) (imax : Fin r)
    (himax : u imax ≠ 0) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) :
    (2 : ℝ) / m imax ≤ (zeroSumSplus u : ℝ) / zeroSumGcd m u ∧
      ((zeroSumSplus u : ℝ) / zeroSumGcd m u = 2 / m imax ↔
        ∃ i0, i0 ≠ imax ∧ (∀ i, u i ≠ 0 → i = i0 ∨ i = imax) ∧ m imax = 2 * m i0) := by
  obtain ⟨hG, hle, hiff⟩ := zero_sum_height_floor_int m hm hm1 u hsum imax himax hmax
  have hGR : (0 : ℝ) < zeroSumGcd m u := by exact_mod_cast hG
  have hMR : (0 : ℝ) < m imax := by exact_mod_cast hm1 imax
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hMR hGR]
    exact_mod_cast hle
  · rw [← hiff, div_eq_div_iff hGR.ne' hMR.ne']
    constructor <;> intro h
    · exact_mod_cast h.symm
    · exact_mod_cast h.symm

end SingmastersConjecture.Outer
