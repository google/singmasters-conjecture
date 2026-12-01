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
@[expose] public section
namespace SingmastersConjecture.Outer
open Polynomial
noncomputable def descFactorialPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] :=
  ∏ j ∈ Finset.range m, (X - C (j : R))
noncomputable def binomPoly (K : Type*) [Field K] (m : ℕ) : K[X] :=
  C ((m.factorial : K)⁻¹) * descFactorialPoly K m
section Basic
variable (R : Type*) [CommRing R]
@[simp] theorem descFactorialPoly_zero : descFactorialPoly R 0 = 1 := by simp [descFactorialPoly]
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
  | succ m ih => simp [descFactorialPoly_succ, descPochhammer_succ_right, ih]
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
  simp [eval_descFactorialPoly, Finset.prod_eq_zero_iff, sub_eq_zero]
end Domain
section BinomBasic
variable (K : Type*) [Field K] [CharZero K]
theorem natDegree_binomPoly (m : ℕ) : (binomPoly K m).natDegree = m := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)),
    natDegree_descFactorialPoly]
theorem leadingCoeff_binomPoly (m : ℕ) : (binomPoly K m).leadingCoeff = ((m.factorial : K))⁻¹ := by
  rw [binomPoly, leadingCoeff_C_mul_of_isUnit
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero))),
    (monic_descFactorialPoly K m).leadingCoeff, mul_one]
theorem eval_natCast_binomPoly (n m : ℕ) : (binomPoly K m).eval (n : K) = (n.choose m : K) := by
  rw [binomPoly, eval_mul, eval_C, eval_natCast_descFactorialPoly,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero), one_mul]
end BinomBasic
section Symmetry
variable {R : Type*} [CommRing R]
theorem descFactorialPoly_eval_add_one (m : ℕ) (x : R) :
    (x - ((m : R) - 1)) * (descFactorialPoly R m).eval (x + 1) =
      (x + 1) * (descFactorialPoly R m).eval x := by
  rcases m with _ | n
  · simp
  · rw [eval_descFactorialPoly, eval_descFactorialPoly, Finset.prod_range_succ',
      Finset.prod_range_succ]
    have h : ∀ j ∈ Finset.range n, (x + 1 - ((j + 1 : ℕ) : R)) = x - (j : R) := fun _ _ => by
      push_cast; ring
    rw [Finset.prod_congr rfl h]; push_cast; ring
theorem descFactorialPoly_comp_reflect (m : ℕ) :
    (descFactorialPoly R m).comp (C ((m : R) - 1) - X) =
      C ((-1 : R) ^ m) * descFactorialPoly R m := by
  have key : ∀ j ∈ Finset.range m, (X - C (j : R)).comp (C ((m : R) - 1) - X) =
      C (-1 : R) * (X - C ((m - 1 - j : ℕ) : R)) := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    have hcast : ((m - 1 - j : ℕ) : R) = (m : R) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hcast, sub_comp, X_comp, C_comp]; simp only [map_sub, map_neg, map_one, map_natCast]; ring
  rw [descFactorialPoly, prod_comp, Finset.prod_congr rfl key, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, ← map_pow,
    Finset.prod_range_reflect (fun j => (X - C (j : R) : R[X])) m]
theorem eval_descFactorialPoly_reflect (m : ℕ) (x : R) :
    (descFactorialPoly R m).eval ((m : R) - 1 - x) =
      (-1) ^ m * (descFactorialPoly R m).eval x := by
  have h := congrArg (eval x) (descFactorialPoly_comp_reflect (R := R) m)
  rwa [eval_comp, eval_sub, eval_C, eval_X, eval_mul, eval_C] at h
theorem eval_derivative_descFactorialPoly_reflect (m : ℕ) (x : R) :
    (derivative (descFactorialPoly R m)).eval ((m : R) - 1 - x) =
      -((-1) ^ m * (derivative (descFactorialPoly R m)).eval x) := by
  have h := congrArg (fun p => eval x (derivative p)) (descFactorialPoly_comp_reflect (R := R) m)
  simp only [derivative_comp, derivative_sub, derivative_C, derivative_X, derivative_C_mul,
    eval_mul, eval_sub, eval_comp, eval_C, eval_X, zero_sub, eval_neg, eval_one] at h
  linear_combination -h
end Symmetry
section RealCritical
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
noncomputable def critPt (m j : ℕ) : ℝ :=
  if h : j + 1 < m then Classical.choose (exists_critPt h) else 0
noncomputable def critPtFin (m : ℕ) (j : Fin (m - 1)) : ℝ := critPt m j
theorem critPt_mem {m j : ℕ} (h : j + 1 < m) : critPt m j ∈ Set.Ioo (j : ℝ) (j + 1) := by
  rw [critPt, dif_pos h]; exact (Classical.choose_spec (exists_critPt h)).1
theorem eval_derivative_critPt {m j : ℕ} (h : j + 1 < m) :
    (derivative (descFactorialPoly ℝ m)).eval (critPt m j) = 0 := by
  rw [critPt, dif_pos h]; exact (Classical.choose_spec (exists_critPt h)).2
theorem critPt_lt_critPt {m i j : ℕ} (hij : i < j) (hj : j + 1 < m) : critPt m i < critPt m j := by
  have hi := critPt_mem (m := m) (j := i) (by omega)
  have hj' := critPt_mem hj
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  linarith [hi.2, hj'.1]
theorem eval_descFactorialPoly_ne_zero_of_mem_Ioo {m j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo (j : ℝ) (j + 1)) : (descFactorialPoly ℝ m).eval x ≠ 0 := by
  rw [Ne, eval_descFactorialPoly_eq_zero_iff]; rintro ⟨i, -, rfl⟩
  have : j < i := by exact_mod_cast hx.1
  have : i < j + 1 := by exact_mod_cast (show (i : ℝ) < ((j + 1 : ℕ) : ℝ) by push_cast; exact hx.2)
  omega
theorem derivative_descFactorialPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    derivative (descFactorialPoly ℝ m) ≠ 0 := by
  rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]; omega
theorem nodup_map_critPt (m : ℕ) : ((Multiset.range (m - 1)).map (critPt m)).Nodup := by
  refine Multiset.Nodup.map_on (fun i hi j hj hij => ?_) (Multiset.nodup_range _)
  rw [Multiset.mem_range] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (critPt_lt_critPt h (by omega)).ne
  · exact h
  · exact absurd hij (critPt_lt_critPt h (by omega)).ne'
theorem roots_derivative_descFactorialPoly {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℝ m)).roots = (Multiset.range (m - 1)).map (critPt m) := by
  symm; apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (nodup_map_critPt m)]
    rintro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    rw [Multiset.mem_range] at hj
    exact (mem_roots (derivative_descFactorialPoly_ne_zero hm)).mpr
      (eval_derivative_critPt (by omega))
  · rw [Multiset.card_map, Multiset.card_range]
    exact (card_roots' _).trans ((natDegree_derivative_le _).trans_eq
      (by rw [natDegree_descFactorialPoly]))
theorem natDegree_derivative_descFactorialPoly {m : ℕ} (hm : 1 ≤ m) :
    (derivative (descFactorialPoly ℝ m)).natDegree = m - 1 := by
  refine le_antisymm ((natDegree_derivative_le _).trans_eq (by rw [natDegree_descFactorialPoly])) ?_
  calc m - 1 = Multiset.card (derivative (descFactorialPoly ℝ m)).roots := by
        rw [roots_derivative_descFactorialPoly hm, Multiset.card_map, Multiset.card_range]
    _ ≤ _ := card_roots' _
theorem eval_derivative_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (derivative (descFactorialPoly ℝ m)).eval x = 0 ↔ ∃ j < m - 1, x = critPt m j := by
  rw [← IsRoot.def, ← mem_roots (derivative_descFactorialPoly_ne_zero hm),
    roots_derivative_descFactorialPoly hm, Multiset.mem_map]
  simp only [Multiset.mem_range]; constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, h.symm⟩
theorem critPt_unique {m j : ℕ} (h : j + 1 < m) {x : ℝ} (hx : x ∈ Set.Ioo (j : ℝ) (j + 1))
    (hd : (derivative (descFactorialPoly ℝ m)).eval x = 0) : x = critPt m j := by
  obtain ⟨i, hi, rfl⟩ := (eval_derivative_eq_zero_iff (by omega) x).mp hd
  have hmem := critPt_mem (m := m) (j := i) (by omega)
  have h1 : (j : ℝ) < i + 1 := lt_trans hx.1 hmem.2
  have h2 : (i : ℝ) < j + 1 := lt_trans hmem.1 hx.2
  have : j < i + 1 := by exact_mod_cast h1
  have : i < j + 1 := by exact_mod_cast h2
  rw [show i = j by omega]
theorem eval_derivative_derivative_critPt_ne_zero {m j : ℕ} (h : j + 1 < m) :
    (derivative (derivative (descFactorialPoly ℝ m))).eval (critPt m j) ≠ 0 := fun h0 => by
  have h1 : 1 < rootMultiplicity (critPt m j) (derivative (descFactorialPoly ℝ m)) :=
    (one_lt_rootMultiplicity_iff_isRoot (derivative_descFactorialPoly_ne_zero (by omega))).mpr
      ⟨eval_derivative_critPt h, h0⟩
  classical
  rw [← count_roots, roots_derivative_descFactorialPoly (by omega)] at h1
  have := Multiset.nodup_iff_count_le_one.mp (nodup_map_critPt m) (critPt m j); omega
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
  simpa only [roots_derivative_descFactorialPoly_complex hm, Multiset.map_map, Function.comp_def]
    using (nodup_map_critPt m).map Complex.ofReal_injective
theorem eval_derivative_complex_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    (derivative (descFactorialPoly ℂ m)).eval z = 0 ↔ ∃ j < m - 1, z = (critPt m j : ℂ) := by
  have hne : derivative (descFactorialPoly ℂ m) ≠ 0 := by
    rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]; omega
  rw [← IsRoot.def, ← mem_roots hne, roots_derivative_descFactorialPoly_complex hm,
    Multiset.mem_map]
  simp only [Multiset.mem_range]; constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, h.symm⟩
theorem rootMultiplicity_derivative_descFactorialPoly_complex_le_one {m : ℕ} (hm : 1 ≤ m)
    (z : ℂ) : rootMultiplicity z (derivative (descFactorialPoly ℂ m)) ≤ 1 := by
  classical
  rw [← count_roots]
  exact Multiset.nodup_iff_count_le_one.mp (nodup_roots_derivative_descFactorialPoly_complex hm) z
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
theorem abs_eval_le_abs_eval_critPt {m j : ℕ} (h : j + 1 < m) {s : ℝ}
    (hs : s ∈ Set.Icc (j : ℝ) (j + 1)) :
    |(descFactorialPoly ℝ m).eval s| ≤ |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  set f := descFactorialPoly ℝ m
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : (j : ℝ) ≤ j + 1)) (f * f).continuous.continuousOn
  have hmax' := isMaxOn_iff.mp hmax; have hcrit := critPt_mem h
  have hpos : 0 < (f * f).eval (critPt m j) := by
    rw [eval_mul]; exact mul_self_pos.mpr (eval_descFactorialPoly_ne_zero_of_mem_Ioo hcrit)
  have hle : (f * f).eval (critPt m j) ≤ (f * f).eval c := hmax' _ (Set.Ioo_subset_Icc_self hcrit)
  have hj0 : f.eval (j : ℝ) = 0 := (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j, by omega, rfl⟩
  have hj1 : f.eval ((j : ℝ) + 1) = 0 :=
    (eval_descFactorialPoly_eq_zero_iff m _).mpr ⟨j + 1, h, by push_cast; ring⟩
  have hcIoo : c ∈ Set.Ioo (j : ℝ) (j + 1) :=
    ⟨lt_of_le_of_ne hc.1 (by rintro rfl; simp only [eval_mul, hj0, zero_mul] at hle hpos; linarith),
      lt_of_le_of_ne hc.2 (by
        rintro rfl; simp only [eval_mul, hj1, zero_mul] at hle hpos; linarith)⟩
  have hd := (hmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero
    ((f * f).hasDerivAt c)
  rw [derivative_mul, eval_add, eval_mul, eval_mul] at hd
  have hfc : f.eval c ≠ 0 := eval_descFactorialPoly_ne_zero_of_mem_Ioo hcIoo
  have hd' : (derivative f).eval c = 0 := by
    rcases mul_eq_zero.mp (show f.eval c * (2 * (derivative f).eval c) = 0 by linarith) with h3 | h3
    · exact absurd h3 hfc
    · linarith
  have hs' : (f * f).eval s ≤ (f * f).eval (critPt m j) := critPt_unique h hcIoo hd' ▸ hmax' s hs
  rw [eval_mul, eval_mul] at hs'
  exact sq_le_sq.mp (by nlinarith)
theorem abs_eval_critPt_succ_lt {m j : ℕ} (hj : j + 2 ≤ m / 2) :
    |(descFactorialPoly ℝ m).eval (critPt m (j + 1))| <
      |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  have hm2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2; set t := critPt m (j + 1)
  have htmem := critPt_mem (m := m) (j := j + 1) (by omega)
  push_cast at htmem
  have hsh := descFactorialPoly_eval_add_one (R := ℝ) m (t - 1); rw [sub_add_cancel] at hsh
  have hmR : 2 * t < m := by
    have : ((2 * (j + 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : 2 * (j + 2) ≤ m)
    push_cast at this; linarith [htmem.2]
  have ht0 : 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) j, htmem.1]
  have hmem' : t - 1 ∈ Set.Ioo (j : ℝ) (j + 1) := ⟨by linarith [htmem.1], by linarith [htmem.2]⟩
  have hle := abs_eval_le_abs_eval_critPt (m := m) (j := j) (by omega)
    (Set.Ioo_subset_Icc_self hmem')
  set f := descFactorialPoly ℝ m
  have habs : |f.eval t| * ((m : ℝ) - t) = t * |f.eval (t - 1)| := by
    have h1 := congrArg abs hsh
    rw [abs_mul, abs_mul, show t - 1 - ((m : ℝ) - 1) = t - m by ring,
      abs_of_neg (by linarith : t - (m : ℝ) < 0), abs_of_pos ht0] at h1
    linarith
  have hpos : 0 < |f.eval (t - 1)| := abs_pos.mpr (eval_descFactorialPoly_ne_zero_of_mem_Ioo hmem')
  have hlt : |f.eval t| < |f.eval (t - 1)| := by by_contra hcon; nlinarith
  linarith
theorem abs_eval_critPt_lt_of_lt {m i j : ℕ} (hij : i < j) (hj : j + 1 ≤ m / 2) :
    |(descFactorialPoly ℝ m).eval (critPt m j)| <
      |(descFactorialPoly ℝ m).eval (critPt m i)| := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact lt_trans (abs_eval_critPt_succ_lt (by omega)) (ih h (by omega))
    · exact abs_eval_critPt_succ_lt (by omega)
theorem strictAntiOn_abs_eval_critPt (m : ℕ) :
    StrictAntiOn (fun j => |(descFactorialPoly ℝ m).eval (critPt m j)|) (Set.Iio (m / 2)) :=
  fun _ _ _ hj hij => abs_eval_critPt_lt_of_lt hij (Set.mem_Iio.mp hj)
theorem critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    critPt m (m - 2 - j) = (m : ℝ) - 1 - critPt m j := by
  have hmem := critPt_mem h
  symm; apply critPt_unique (by omega : m - 2 - j + 1 < m)
  · have hc : ((m - 2 - j : ℕ) : ℝ) = (m : ℝ) - 2 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc]; constructor <;> linarith [hmem.1, hmem.2]
  · rw [eval_derivative_descFactorialPoly_reflect, eval_derivative_critPt h]; simp
theorem eval_critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    (descFactorialPoly ℝ m).eval (critPt m (m - 2 - j)) =
      (-1) ^ m * (descFactorialPoly ℝ m).eval (critPt m j) := by
  rw [critPt_reflect h, eval_descFactorialPoly_reflect]
theorem abs_eval_critPt_reflect {m j : ℕ} (h : j + 1 < m) :
    |(descFactorialPoly ℝ m).eval (critPt m (m - 2 - j))| =
      |(descFactorialPoly ℝ m).eval (critPt m j)| := by
  rw [eval_critPt_reflect h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
theorem abs_eval_critPt_eq_iff {m i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) :
    |(descFactorialPoly ℝ m).eval (critPt m i)| = |(descFactorialPoly ℝ m).eval (critPt m j)| ↔
      (i = j ∨ i + j = m - 2) := by
  refine ⟨fun heq => ?_, ?_⟩
  · have hinj : ∀ a b : ℕ, a + 1 ≤ m / 2 → b + 1 ≤ m / 2 →
        |(descFactorialPoly ℝ m).eval (critPt m a)| =
          |(descFactorialPoly ℝ m).eval (critPt m b)| → a = b := fun a b ha hb hab => by
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (abs_eval_critPt_lt_of_lt h hb).ne'
      · exact h
      · exact absurd hab (abs_eval_critPt_lt_of_lt h ha).ne
    rcases le_total i (m - 2 - i) with hi' | hi' <;> rcases le_total j (m - 2 - j) with hj' | hj'
    · exact Or.inl (hinj i j (by omega) (by omega) heq)
    · have := hinj i (m - 2 - j) (by omega) (by omega) (by rwa [abs_eval_critPt_reflect hj]); omega
    · have := hinj (m - 2 - i) j (by omega) (by omega) (by rwa [abs_eval_critPt_reflect hi]); omega
    · have := hinj (m - 2 - i) (m - 2 - j) (by omega) (by omega)
        (by rwa [abs_eval_critPt_reflect hi, abs_eval_critPt_reflect hj]); omega
  · rintro (rfl | hij)
    · rfl
    · rw [show i = m - 2 - j by omega]; exact abs_eval_critPt_reflect hj
theorem card_le_two_of_eval_critPt_eq {m : ℕ} (S : Finset ℕ) (hS : ∀ j ∈ S, j + 1 < m)
    (heq : ∀ i ∈ S, ∀ j ∈ S,
      (descFactorialPoly ℝ m).eval (critPt m i) = (descFactorialPoly ℝ m).eval (critPt m j)) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  · refine (Finset.card_le_card (t := {i0, m - 2 - i0}) fun j hj => ?_).trans Finset.card_le_two
    have := (abs_eval_critPt_eq_iff (hS j hj) (hS i0 hi0)).mp (by rw [heq j hj i0 hi0])
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
theorem eq_of_eval_critPt_eq_of_odd {o : ℕ} (ho : Odd o) {i j : ℕ} (hi : i + 1 < o)
    (hj : j + 1 < o)
    (heq : (descFactorialPoly ℝ o).eval (critPt o i) = (descFactorialPoly ℝ o).eval (critPt o j)) :
    i = j := by
  rcases (abs_eval_critPt_eq_iff hi hj).mp (by rw [heq]) with h | h
  · exact h
  · rw [show i = o - 2 - j by omega, eval_critPt_reflect hj, ho.neg_one_pow, neg_one_mul] at heq
    exact absurd (by linarith : (descFactorialPoly ℝ o).eval (critPt o j) = 0)
      (eval_descFactorialPoly_ne_zero_of_mem_Ioo (critPt_mem hj))
theorem odd_descFactorial_critical_values_injective {o : ℕ} (ho : Odd o) :
    Function.Injective (fun j : Fin (o - 1) => (descFactorialPoly ℝ o).eval (critPtFin o j)) :=
  fun _ _ h => Fin.ext (eq_of_eval_critPt_eq_of_odd ho (by omega) (by omega) h)
theorem descFactorialPoly_critical_points {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (critPtFin m) ∧
    (∀ j : Fin (m - 1), critPtFin m j ∈ Set.Ioo ((j : ℕ) : ℝ) ((j : ℕ) + 1)) ∧
    (∀ j, (derivative (descFactorialPoly ℝ m)).eval (critPtFin m j) = 0) ∧
    (∀ j, (derivative (derivative (descFactorialPoly ℝ m))).eval (critPtFin m j) ≠ 0) ∧
    (∀ z : ℂ, (derivative (descFactorialPoly ℂ m)).eval z = 0 ↔ ∃ j, z = (critPtFin m j : ℂ)) ∧
    (∀ z : ℂ, (derivative (descFactorialPoly ℂ m)).eval z = 0 →
      (derivative (derivative (descFactorialPoly ℂ m))).eval z ≠ 0) := by
  refine ⟨fun i j hij => critPt_lt_critPt hij (by omega),
    fun j => critPt_mem (by omega), fun j => eval_derivative_critPt (by omega),
    fun j => eval_derivative_derivative_critPt_ne_zero (by omega), fun z => ?_,
    fun z hz => eval_derivative_derivative_complex_ne_zero (by omega) hz⟩
  rw [eval_derivative_complex_eq_zero_iff (by omega)]
  exact ⟨fun ⟨j, hj, hz⟩ => ⟨⟨j, hj⟩, hz⟩, fun ⟨j, hz⟩ => ⟨j, j.isLt, hz⟩⟩
end CriticalValues
section ShiftedPower
theorem descFactorialPoly_two_add_quarter (K : Type*) [Field K] [CharZero K] :
    descFactorialPoly K 2 + C (1 / 4 : K) = (X - C (1 / 2 : K)) ^ 2 := by
  have hq : C (1 / 4 : K) = C (1 / 2 : K) ^ 2 := by rw [← C_pow]; norm_num
  have hh : C (1 / 2 : K) + C (1 / 2 : K) = 1 := by rw [← C_add]; norm_num
  simp only [descFactorialPoly, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    Nat.cast_zero, Nat.cast_one, map_zero, map_one, sub_zero, hq]
  linear_combination X * hh
theorem descFactorialPoly_four_add_one (R : Type*) [CommRing R] :
    descFactorialPoly R 4 + C 1 = (X ^ 2 - 3 * X + 1) ^ 2 := by
  simp only [descFactorialPoly, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    map_natCast, map_one]
  push_cast; ring
theorem descFactorial_add_const_eq_pow_imp {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) {c : ℂ}
    {Q : ℂ[X]} (h : descFactorialPoly ℂ m + C c = Q ^ r) : r = 2 ∧ (m = 2 ∨ m = 4) := by
  classical
  have hdeg : m = r * Q.natDegree := by
    have h1 := congrArg natDegree h
    rwa [natDegree_add_C, natDegree_descFactorialPoly, natDegree_pow] at h1
  have hQdeg : 1 ≤ Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with h0 | h0
    · rw [h0, mul_zero] at hdeg; omega
    · exact h0
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQdeg
  have hder : derivative (descFactorialPoly ℂ m + C c) = derivative (descFactorialPoly ℂ m) := by
    rw [derivative_add, derivative_C, add_zero]
  have hne : derivative (descFactorialPoly ℂ m) ≠ 0 := by
    rw [Ne, derivative_eq_zero, natDegree_descFactorialPoly]; omega
  have hmult : ∀ z, rootMultiplicity z (descFactorialPoly ℂ m + C c) =
      r * rootMultiplicity z Q := fun z => by
    rw [h, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
  have hle : ∀ z, rootMultiplicity z (descFactorialPoly ℂ m + C c) ≤ 2 := fun z => by
    have h1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity
      (descFactorialPoly ℂ m + C c) z
    have h2 := rootMultiplicity_derivative_descFactorialPoly_complex_le_one (m := m) (by omega) z
    rw [hder] at h1; omega
  obtain ⟨z0, hz0⟩ := Complex.exists_root (f := Q) (by
    rw [degree_eq_natDegree hQ0]; exact_mod_cast hQdeg)
  have hz0m : 0 < rootMultiplicity z0 Q := (rootMultiplicity_pos hQ0).mpr hz0
  have hr2 : r = 2 := by have h1 := hle z0; rw [hmult z0] at h1; nlinarith
  refine ⟨hr2, ?_⟩
  subst hr2
  have hnodup : Q.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun z => by
    rw [count_roots]; have h1 := hle z; rw [hmult z] at h1; omega
  have hcrit : ∀ z ∈ Q.roots, ∃ j < m - 1, z = (critPt m j : ℂ) := fun z hz => by
    have h1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity
      (descFactorialPoly ℂ m + C c) z
    rw [hder] at h1
    have h2 : 2 ≤ rootMultiplicity z (descFactorialPoly ℂ m + C c) := by
      rw [hmult z]; have := (rootMultiplicity_pos hQ0).mpr ((mem_roots hQ0).mp hz); omega
    exact (eval_derivative_complex_eq_zero_iff (by omega) z).mp
      ((rootMultiplicity_pos hne).mp (by omega))
  have hval : ∀ j, ((critPt m j : ℝ) : ℂ) ∈ Q.roots →
      (((descFactorialPoly ℝ m).eval (critPt m j) : ℝ) : ℂ) = -c := fun j hj => by
    have h1 := congrArg (eval ((critPt m j : ℝ) : ℂ)) h
    rw [eval_add, eval_C, eval_pow, ((mem_roots hQ0).mp hj).eq_zero,
      eval_ofReal_descFactorialPoly] at h1
    linear_combination h1
  set S := (Finset.range (m - 1)).filter (fun j => ((critPt m j : ℝ) : ℂ) ∈ Q.roots)
  have hsub : Q.roots.toFinset ⊆ S.image (fun j => ((critPt m j : ℝ) : ℂ)) := fun z hz => by
    rw [Multiset.mem_toFinset] at hz; obtain ⟨j, hj, rfl⟩ := hcrit z hz
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hz⟩, rfl⟩
  have hScard : S.card ≤ 2 := card_le_two_of_eval_critPt_eq (m := m) S
    (fun j hj => by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
    (fun i hi j hj => by
      exact_mod_cast (hval i (Finset.mem_filter.mp hi).2).trans
        (hval j (Finset.mem_filter.mp hj).2).symm)
  have hQle : Q.natDegree ≤ 2 := by
    calc Q.natDegree = Q.roots.toFinset.card := by
          rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree]
      _ ≤ S.card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ ≤ 2 := hScard
  omega
theorem descFactorial_add_const_eq_pow_iff {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∃ (c : ℂ) (Q : ℂ[X]), descFactorialPoly ℂ m + C c = Q ^ r) ↔ (r = 2 ∧ (m = 2 ∨ m = 4)) :=
  ⟨fun ⟨_, _, h⟩ => descFactorial_add_const_eq_pow_imp hm hr h, by
    rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1 / 4, X - C (1 / 2), descFactorialPoly_two_add_quarter ℂ⟩
    · exact ⟨1, X ^ 2 - 3 * X + 1, descFactorialPoly_four_add_one ℂ⟩⟩
theorem descFactorial_add_const_eq_pow_iff_real {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (∃ (c : ℝ) (Q : ℝ[X]), descFactorialPoly ℝ m + C c = Q ^ r) ↔ (r = 2 ∧ (m = 2 ∨ m = 4)) := by
  refine ⟨fun ⟨c, Q, h⟩ => descFactorial_add_const_eq_pow_imp hm hr (c := (c : ℂ))
    (Q := Q.map Complex.ofRealHom) ?_, ?_⟩
  · have h' := congrArg (Polynomial.map Complex.ofRealHom) h
    rwa [Polynomial.map_add, map_descFactorialPoly, Polynomial.map_C, Polynomial.map_pow] at h'
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1 / 4, X - C (1 / 2), descFactorialPoly_two_add_quarter ℝ⟩
    · exact ⟨1, X ^ 2 - 3 * X + 1, descFactorialPoly_four_add_one ℝ⟩
theorem exists_descFactorial_add_const_eq_pow_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ r, 2 ≤ r ∧ ∃ (c : ℂ) (Q : ℂ[X]), descFactorialPoly ℂ m + C c = Q ^ r) ↔
      (m = 2 ∨ m = 4) :=
  ⟨fun ⟨_, hr, hex⟩ => ((descFactorial_add_const_eq_pow_iff hm hr).mp hex).2,
    fun h => ⟨2, le_rfl, (descFactorial_add_const_eq_pow_iff hm le_rfl).mpr ⟨rfl, h⟩⟩⟩
theorem exists_descFactorial_add_const_eq_pow_iff_real {m : ℕ} (hm : 2 ≤ m) :
    (∃ r, 2 ≤ r ∧ ∃ (c : ℝ) (Q : ℝ[X]), descFactorialPoly ℝ m + C c = Q ^ r) ↔
      (m = 2 ∨ m = 4) :=
  ⟨fun ⟨_, hr, hex⟩ => ((descFactorial_add_const_eq_pow_iff_real hm hr).mp hex).2,
    fun h => ⟨2, le_rfl, (descFactorial_add_const_eq_pow_iff_real hm le_rfl).mpr ⟨rfl, h⟩⟩⟩
end ShiftedPower
theorem factorial_ne_factorial_mul_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (D : ℕ) :
    (m * k).factorial ≠ m.factorial * D ^ m := fun h => by
  have hmk : 2 * m ≤ m * k := by nlinarith
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (m * k / 2) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp2 : m * k < 2 * p := by omega
  have hpp : m * k < p ^ 2 := by nlinarith [hp.two_le]
  have hval : padicValNat p (m * k).factorial = 1 := by
    rw [padicValNat_factorial (b := 2) (Nat.log_lt_of_lt_pow (by omega) hpp)]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hD : D ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), mul_zero] at h; exact Nat.factorial_ne_zero _ h
  rw [h, padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ hD), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd (fun hd => absurd (hp.dvd_factorial.mp hd) (by omega)),
    zero_add] at hval
  rcases Nat.eq_zero_or_pos (padicValNat p D) with h0 | h0
  · rw [h0, mul_zero] at hval; exact absurd hval (by norm_num)
  · nlinarith
theorem no_poly_comp_binom_eq_binom {m e : ℕ} (hm : 2 ≤ m) (hme : m < e) :
    ¬ ∃ H : ℂ[X], (binomPoly ℂ m).comp H = binomPoly ℂ e := by
  rintro ⟨H, hH⟩
  have hdeg : m * H.natDegree = e := by
    have := congrArg natDegree hH
    rwa [natDegree_comp, natDegree_binomPoly, natDegree_binomPoly] at this
  have hk2 : 2 ≤ H.natDegree := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hlc : ((m.factorial : ℂ))⁻¹ * H.leadingCoeff ^ m = ((e.factorial : ℂ))⁻¹ := by
    have := congrArg leadingCoeff hH
    rwa [leadingCoeff_comp (by omega), leadingCoeff_binomPoly, natDegree_binomPoly,
      leadingCoeff_binomPoly] at this
  have hc : ((e.factorial : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr e.factorial_ne_zero)
  have hbe0 : binomPoly ℂ e ≠ 0 := fun h0 => by
    have := natDegree_binomPoly ℂ e; rw [h0, natDegree_zero] at this; omega
  have hdvd : H ∣ binomPoly ℂ e := by
    obtain ⟨Q, hQ⟩ : (X : ℂ[X]) ∣ binomPoly ℂ m := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      have h := eval_natCast_binomPoly ℂ 0 m; rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      simpa using h
    exact ⟨Q.comp H, by rw [← hH, hQ, mul_comp, X_comp]⟩
  have hroots : ∀ z ∈ H.roots, ∃ j : ℕ, j < e ∧ z = (j : ℂ) := fun z hz => by
    have h1 := Multiset.mem_of_le (roots.le_of_dvd hbe0 hdvd) hz
    rw [binomPoly, roots_C_mul _ hc, roots_descFactorialPoly, Multiset.mem_map] at h1
    obtain ⟨j, hj, rfl⟩ := h1; exact ⟨j, Multiset.mem_range.mp hj, rfl⟩
  have hfac : C H.leadingCoeff * (H.roots.map fun a => X - C a).prod = H :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨z₁, hz₁⟩ : ∃ z, IsRoot (H - 1) z := Complex.exists_root (by
    rw [← natDegree_pos_iff_degree_pos,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one]; omega)]; omega)
  have hHz₁ : H.eval z₁ = 1 := by rwa [IsRoot.def, eval_sub, eval_one, sub_eq_zero] at hz₁
  obtain ⟨i₁, -, rfl⟩ : ∃ j < e, z₁ = (j : ℂ) := by
    have h1 : (binomPoly ℂ e).eval z₁ = 0 := by
      rw [← hH, eval_comp, hHz₁, ← Nat.cast_one, eval_natCast_binomPoly,
        Nat.choose_eq_zero_of_lt (by omega : 1 < m), Nat.cast_zero]
    rwa [binomPoly, eval_mul, eval_C, mul_eq_zero, or_iff_right hc,
      eval_descFactorialPoly_eq_zero_iff] at h1
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (D : ℂ) = (H.roots.map fun a => (i₁ : ℂ) - a).prod := by
    apply Multiset.prod_induction (fun w : ℂ => ∃ D : ℤ, (D : ℂ) = w)
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, by push_cast; ring⟩
    · exact ⟨1, by simp⟩
    · intro w hw; obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hw
      obtain ⟨j, -, rfl⟩ := hroots a ha; exact ⟨(i₁ : ℤ) - j, by push_cast; ring⟩
  have hone : H.leadingCoeff * D = 1 := by
    have := congrArg (eval (i₁ : ℂ)) hfac
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hHz₁] at this
    rw [hD]; simpa [Function.comp_def] using this
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have he0 : (e.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr e.factorial_ne_zero
  have hlam : H.leadingCoeff ^ m = (m.factorial : ℂ) * ((e.factorial : ℂ))⁻¹ := by
    rw [← hlc, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
  have hC : ((e.factorial : ℤ) : ℂ) = ((m.factorial * D ^ m : ℤ) : ℂ) := by
    push_cast
    calc (e.factorial : ℂ) = e.factorial * (H.leadingCoeff * D) ^ m := by
          rw [hone, one_pow, mul_one]
      _ = e.factorial * H.leadingCoeff ^ m * (D : ℂ) ^ m := by ring
      _ = m.factorial * (D : ℂ) ^ m := by rw [hlam]; field_simp
  have hZ := congrArg Int.natAbs (Int.cast_injective hC)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast, ← hdeg] at hZ
  exact factorial_ne_factorial_mul_pow hm hk2 D.natAbs hZ
section Ehrenfeucht
noncomputable def sepDiffMv {K : Type*} [Field K] (A B : K[X]) : MvPolynomial (Fin 2) K :=
  Polynomial.aeval (MvPolynomial.X 0) A - Polynomial.aeval (MvPolynomial.X 1) B
variable {K : Type*} [Field K]
private noncomputable def ehren_sigma (K : Type*) [Field K] (a b : ℕ) :
    MvPolynomial (Fin 2) K →ₐ[K] (MvPolynomial (Fin 2) K)[X] :=
  MvPolynomial.aeval fun i => C (MvPolynomial.X i) * X ^ (if i = 0 then b else a)
private theorem ehren_sigma_monomial (a b : ℕ) (d : Fin 2 →₀ ℕ) (c : K) :
    ehren_sigma K a b (MvPolynomial.monomial d c) =
      C (MvPolynomial.monomial d c) * X ^ (d 0 * b + d 1 * a) := by
  rw [ehren_sigma, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_pow, ← pow_mul, pow_add, map_mul, map_pow,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring
private theorem ehren_coeff_sigma (a b : ℕ) (P : MvPolynomial (Fin 2) K) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d ((ehren_sigma K a b P).coeff n) =
      if d 0 * b + d 1 * a = n then MvPolynomial.coeff d P else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [ehren_sigma_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases hed : e = d
    · subst hed; by_cases hn : e 0 * b + e 1 * a = n <;> simp [hn, Ne.symm]
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hed]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp
private theorem ehren_sigma_ne_zero (a b : ℕ) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    ehren_sigma K a b P ≠ 0 := fun h => hP <| by
  ext d; have hc := ehren_coeff_sigma a b P (d 0 * b + d 1 * a) d
  rw [if_pos rfl, h, Polynomial.coeff_zero, MvPolynomial.coeff_zero] at hc; exact hc.symm
private theorem ehren_isUnit_of_natDegree_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (h : (ehren_sigma K a b P).natDegree = 0) :
    IsUnit P := by
  have hC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
    ext d; rw [MvPolynomial.coeff_C]; split_ifs with hd
    · rw [hd]
    · have hpos : 0 < d 0 * b + d 1 * a := by
        by_contra hcon
        exact hd (Finsupp.ext (Fin.forall_fin_two.mpr
          ⟨show d 0 = 0 by nlinarith, show d 1 = 0 by nlinarith⟩)).symm
      have hc := ehren_coeff_sigma a b P (d 0 * b + d 1 * a) d
      rw [if_pos rfl, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        MvPolynomial.coeff_zero] at hc
      exact hc.symm
  rw [hC]; exact (isUnit_iff_ne_zero.mpr fun h0 => hP (by rw [hC, h0, map_zero])).map MvPolynomial.C
private theorem ehren_key {a b N : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hN : N < a * b)
    {d e : Fin 2 →₀ ℕ} (hd : d 0 * b + d 1 * a = N) (he : e 0 * b + e 1 * a = N) : d = e := by
  have hd0 : d 0 < a := by nlinarith
  have he0 : e 0 < a := by nlinarith
  have hcast : ((d 0 : ℤ) * b + d 1 * a) = e 0 * b + e 1 * a := by exact_mod_cast hd.trans he.symm
  have h1 : (a : ℤ) ∣ (d 0 : ℤ) - e 0 := hab.isCoprime.dvd_of_dvd_mul_right
    ⟨(e 1 : ℤ) - d 1, by linear_combination hcast⟩
  have h2 : (d 0 : ℤ) - e 0 = 0 :=
    Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  have h3 : d 0 = e 0 := by omega
  exact Finsupp.ext (Fin.forall_fin_two.mpr
    ⟨h3, Nat.eq_of_mul_eq_mul_right ha (by rw [h3] at hd; linarith)⟩)
private theorem ehren_exists_monomial {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) K) {N : ℕ} (hN : N < a * b) :
    ∃ d c, (ehren_sigma K a b P).coeff N = MvPolynomial.monomial d c := by
  by_cases h0 : (ehren_sigma K a b P).coeff N = 0
  · exact ⟨0, 0, by rw [h0, map_zero]⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hdN : d 0 * b + d 1 * a = N := by
    by_contra hne; rw [ehren_coeff_sigma, if_neg hne] at hd; exact hd rfl
  refine ⟨d, MvPolynomial.coeff d ((ehren_sigma K a b P).coeff N), ?_⟩
  ext e; rw [MvPolynomial.coeff_monomial]; split_ifs with hde
  · rw [hde]
  · rw [ehren_coeff_sigma, if_neg fun he => hde (ehren_key hab ha hN hdN he)]
private theorem ehren_aeval_C_mul_X_pow (A : K[X]) {r : MvPolynomial (Fin 2) K} (hr : r ≠ 0)
    {k : ℕ} (hk : k ≠ 0) :
    (Polynomial.aeval (C r * X ^ k) A).natDegree = A.natDegree * k ∧
      (Polynomial.aeval (C r * X ^ k) A).leadingCoeff =
        MvPolynomial.C A.leadingCoeff * r ^ A.natDegree := by
  have hinj := (algebraMap K (MvPolynomial (Fin 2) K)).injective
  have hdeg : (C r * X ^ k : (MvPolynomial (Fin 2) K)[X]).natDegree = k :=
    natDegree_C_mul_X_pow k r hr
  rw [← Polynomial.aeval_map_algebraMap (MvPolynomial (Fin 2) K), ← Polynomial.comp_eq_aeval,
    natDegree_comp, leadingCoeff_comp (by rw [hdeg]; exact hk),
    natDegree_map_eq_of_injective hinj, leadingCoeff_map_of_injective hinj, hdeg,
    leadingCoeff_C_mul_X_pow]
  exact ⟨rfl, rfl⟩
private theorem ehren_single_ne {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    (Finsupp.single (1 : Fin 2) b) ≠ Finsupp.single 0 a := fun h => by
  have := DFunLike.congr_fun h 0; simp at this; omega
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
  have hX0 : ehren_sigma K A.natDegree B.natDegree (MvPolynomial.X 0) =
      C (MvPolynomial.X 0) * X ^ B.natDegree := by simp [ehren_sigma]
  have hX1 : ehren_sigma K A.natDegree B.natDegree (MvPolynomial.X 1) =
      C (MvPolynomial.X 1) * X ^ A.natDegree := by simp [ehren_sigma]
  have hF : ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B) =
      Polynomial.aeval (C (MvPolynomial.X 0) * X ^ B.natDegree) A -
        Polynomial.aeval (C (MvPolynomial.X 1) * X ^ A.natDegree) B := by
    rw [sepDiffMv, map_sub, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      hX0, hX1]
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
        0 := fun h => by
    have h1 := (ehren_coeff_lead hA A.leadingCoeff B.leadingCoeff (b := B.natDegree)).1
    rw [h, MvPolynomial.coeff_zero] at h1
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hA) h1.symm
  have hle : (ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B)).natDegree ≤
      A.natDegree * B.natDegree := by
    rw [hF]; refine (natDegree_sub_le _ _).trans ?_
    rw [hd1, hd2, mul_comm B.natDegree A.natDegree, max_self]
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩
theorem sepDiffMv_irreducible_of_coprime {A B : K[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree) (hAB : Nat.Coprime A.natDegree B.natDegree) :
    Irreducible (sepDiffMv A B) := by
  obtain ⟨hdeg, hlc⟩ := ehren_sigma_sepDiffMv hA hB
  have hab : 1 ≤ A.natDegree * B.natDegree := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
  · have := natDegree_eq_zero_of_isUnit (hu.map (ehren_sigma K A.natDegree B.natDegree)); omega
  have hF0 : sepDiffMv A B ≠ 0 := fun h => by rw [h, map_zero, natDegree_zero] at hdeg; omega
  have hG0 : G ≠ 0 := by rintro rfl; exact hF0 (by rw [hGH, zero_mul])
  have hH0 : H ≠ 0 := by rintro rfl; exact hF0 (by rw [hGH, mul_zero])
  have hmul : ehren_sigma K A.natDegree B.natDegree (sepDiffMv A B) =
      ehren_sigma K A.natDegree B.natDegree G * ehren_sigma K A.natDegree B.natDegree H := by
    rw [hGH, map_mul]
  have hsum : (ehren_sigma K A.natDegree B.natDegree G).natDegree +
      (ehren_sigma K A.natDegree B.natDegree H).natDegree = A.natDegree * B.natDegree := by
    rw [← natDegree_mul (ehren_sigma_ne_zero _ _ hG0) (ehren_sigma_ne_zero _ _ hH0), ← hmul, hdeg]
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
theorem sepDiff_irreducible_of_coprime {A B : K[X]} (hA : 1 ≤ A.natDegree)
    (hB : 1 ≤ B.natDegree) (hAB : Nat.Coprime A.natDegree B.natDegree) :
    Irreducible (A.map (C : K →+* K[X]) - C B) := by
  rw [← ehren_equiv_sepDiffMv]
  exact (sepDiffMv_irreducible_of_coprime hA hB hAB).map (ehren_equiv K)
theorem binom_sub_binom_irreducible_of_coprime [CharZero K] {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    Irreducible ((binomPoly K a).map (C : K →+* K[X]) - C (binomPoly K b)) :=
  sepDiff_irreducible_of_coprime (by rwa [natDegree_binomPoly]) (by rwa [natDegree_binomPoly])
    (by rwa [natDegree_binomPoly, natDegree_binomPoly])
theorem binom_sub_binom_irreducible_of_coprime_mv [CharZero K] {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hab : Nat.Coprime a b) :
    Irreducible (sepDiffMv (binomPoly K a) (binomPoly K b)) :=
  sepDiffMv_irreducible_of_coprime (by rwa [natDegree_binomPoly]) (by rwa [natDegree_binomPoly])
    (by rwa [natDegree_binomPoly, natDegree_binomPoly])
end Ehrenfeucht
def zeroSumGcd {r : ℕ} (m : Fin r → ℕ) (u : Fin r → ℤ) : ℤ :=
  Finset.univ.gcd (fun i => u i * (m i : ℤ))
def zeroSumSplus {r : ℕ} (u : Fin r → ℤ) : ℤ := ∑ i ∈ Finset.univ.filter (fun i => 0 < u i), u i
section ZeroSum
variable {r : ℕ}
private lemma zs_nonneg (m : Fin r → ℕ) (u : Fin r → ℤ) : 0 ≤ zeroSumGcd m u :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
private lemma zs_dvd_abs (m : Fin r → ℕ) (u : Fin r → ℤ) (i : Fin r) :
    zeroSumGcd m u ∣ |u i| * (m i : ℤ) := by
  rw [show |u i| * (m i : ℤ) = |u i * m i| by rw [abs_mul, Nat.abs_cast]]
  exact (dvd_abs _ _).mpr (Finset.gcd_dvd (Finset.mem_univ i))
private lemma zs_le (m : Fin r → ℕ) (u : Fin r → ℤ) (hm1 : ∀ i, 1 ≤ m i) (i : Fin r)
    (hi : u i ≠ 0) : zeroSumGcd m u ≤ |u i| * (m i : ℤ) :=
  Int.le_of_dvd (mul_pos (abs_pos.mpr hi) (by exact_mod_cast hm1 i)) (zs_dvd_abs m u i)
private lemma zs_pos (m : Fin r → ℕ) (u : Fin r → ℤ) (hm1 : ∀ i, 1 ≤ m i) (i : Fin r)
    (hi : u i ≠ 0) : 0 < zeroSumGcd m u := by
  refine lt_of_le_of_ne (zs_nonneg m u) (Ne.symm fun h => ?_)
  rw [zeroSumGcd, Finset.gcd_eq_zero_iff] at h
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h1
  · exact hi h1
  · have := hm1 i; omega
private lemma zs_two_lt (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hm1 : ∀ i, 1 ≤ m i) (imax : Fin r) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) {j k : Fin r}
    (hjk : j ≠ k) (hj : u j ≠ 0) (hk : u k ≠ 0) {S : ℤ} (hS : |u j| + |u k| ≤ S) :
    2 * zeroSumGcd m u < S * m imax := by
  have h1 := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℤ) ≤ m imax)
  have hj0 := zs_le m u hm1 j hj; have hk0 := zs_le m u hm1 k hk
  have hmj : (m j : ℤ) ≤ m imax := by exact_mod_cast hm.monotone (hmax j hj)
  have hmk : (m k : ℤ) ≤ m imax := by exact_mod_cast hm.monotone (hmax k hk)
  rcases ne_or_eq j imax with hji | rfl
  · have : (m j : ℤ) < m imax := by exact_mod_cast hm (lt_of_le_of_ne (hmax j hj) hji)
    have : 0 < |u j| := abs_pos.mpr hj; nlinarith [abs_nonneg (u k)]
  · have : (m k : ℤ) < m j := by exact_mod_cast hm (lt_of_le_of_ne (hmax k hk) hjk.symm)
    have : 0 < |u k| := abs_pos.mpr hk; nlinarith [abs_nonneg (u j)]
private lemma zs_splus_eq (u : Fin r → ℤ) (hsum : ∑ i, u i = 0) :
    zeroSumSplus u = ∑ i ∈ Finset.univ.filter (fun i => u i < 0), -u i := by
  rw [zeroSumSplus, Finset.sum_filter, Finset.sum_filter]
  have h : ∑ i, ((if 0 < u i then u i else 0) - (if u i < 0 then -u i else 0)) = 0 := by
    rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> omega
  rwa [Finset.sum_sub_distrib, sub_eq_zero] at h
private lemma zs_two_support (m : Fin r → ℕ) (hm : StrictMono m) (u : Fin r → ℤ)
    (hsum : ∑ i, u i = 0) (imax : Fin r) (himax : u imax ≠ 0)
    (hmax : ∀ i, u i ≠ 0 → i ≤ imax) (i0 : Fin r) (hi0 : i0 ≠ imax)
    (hsupp : ∀ i, u i ≠ 0 → i = i0 ∨ i = imax) :
    zeroSumSplus u = |u imax| ∧ zeroSumGcd m u ∣ |u imax| * m i0 ∧
      zeroSumGcd m u ∣ |u imax| * m imax ∧ (m i0 : ℤ) < m imax ∧
      (m imax = 2 * m i0 → |u imax| * m i0 ∣ zeroSumGcd m u) := by
  have hzero : ∀ x, x ≠ i0 ∧ x ≠ imax → u x = 0 := fun x hx => by
    by_contra h; exact (hsupp x h).elim hx.1 hx.2
  have h2 : u i0 + u imax = 0 := by rw [← hsum, Fintype.sum_eq_add i0 imax hi0 hzero]
  have hu0 : u i0 = -u imax := by omega
  have habs : |u i0| = |u imax| := by rw [hu0, abs_neg]
  refine ⟨?_, habs ▸ zs_dvd_abs m u i0, zs_dvd_abs m u imax,
    by exact_mod_cast hm (lt_of_le_of_ne (hmax i0 (by omega)) hi0), fun h2m => ?_⟩
  · rw [zeroSumSplus, Finset.sum_filter,
      Fintype.sum_eq_add i0 imax hi0 fun x hx => by simp [hzero x hx]]
    rcases lt_or_gt_of_ne himax with h | h
    · rw [abs_of_neg h, if_pos (by omega : 0 < u i0), if_neg (by omega)]; omega
    · rw [abs_of_pos h, if_neg (by omega : ¬ 0 < u i0), if_pos h]; omega
  · refine Finset.dvd_gcd fun i _ => ?_
    by_cases hi : u i = 0
    · rw [hi, zero_mul]; exact dvd_zero _
    rcases hsupp i hi with rfl | rfl
    · rw [← habs, show |u i| * (m i : ℤ) = |u i * m i| by rw [abs_mul, Nat.abs_cast]]
      exact abs_dvd_self _
    · have h3 : |u i| * (m i0 : ℤ) ∣ u i * m i0 := by
        rw [show |u i| * (m i0 : ℤ) = |u i * m i0| by rw [abs_mul, Nat.abs_cast]]
        exact abs_dvd_self _
      rw [h2m, Nat.cast_mul, Nat.cast_ofNat]; exact h3.trans ⟨2, by ring⟩
end ZeroSum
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
    right; push Not at hP hN
    rcases lt_or_gt_of_ne himax with hneg | hpos
    · obtain ⟨p, hp⟩ : ∃ p, 0 < u p := by
        by_contra! hcon
        exact himax ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => hcon i).mp hsum imax
          (Finset.mem_univ _))
      refine ⟨p, by rintro rfl; omega, fun i hi => ?_⟩
      rcases lt_or_gt_of_ne hi with h1 | h1
      · exact Or.inr (by_contra fun h2 => by have := hN i imax h2 h1; omega)
      · exact Or.inl (by_contra fun h2 => by have := hP i p h2 h1; omega)
    · obtain ⟨n, hn⟩ : ∃ n, u n < 0 := by
        by_contra! hcon
        exact himax ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hcon i).mp hsum imax
          (Finset.mem_univ _))
      refine ⟨n, by rintro rfl; omega, fun i hi => ?_⟩
      rcases lt_or_gt_of_ne hi with h1 | h1
      · exact Or.inl (by_contra fun h2 => by have := hN i n h2 h1; omega)
      · exact Or.inr (by_contra fun h2 => by have := hP i imax h2 h1; omega)
  have hpair : ∀ i0, i0 ≠ imax → (∀ i, u i ≠ 0 → i = i0 ∨ i = imax) →
      2 * zeroSumGcd m u ≤ zeroSumSplus u * m imax ∧
        (2 * zeroSumGcd m u = zeroSumSplus u * m imax → m imax = 2 * m i0) :=
    fun i0 hi0 hsupp => by
      obtain ⟨hS, ⟨p, hx⟩, ⟨q, hy⟩, hlt, -⟩ := zs_two_support m hm u hsum imax himax hmax i0 hi0
        hsupp
      have ha : 0 < |u imax| := abs_pos.mpr himax
      have hm0 : (0 : ℤ) < m i0 := by exact_mod_cast hm1 i0
      have hp : 0 < p := pos_of_mul_pos_right (hx ▸ mul_pos ha hm0) hGpos.le
      have hpq : p < q := lt_of_mul_lt_mul_left (hy ▸ hx ▸ mul_lt_mul_of_pos_left hlt ha) hGpos.le
      rw [hS, hy]
      refine ⟨by nlinarith, fun h => ?_⟩
      have hq : q = 2 := mul_left_cancel₀ hGpos.ne' (by linarith)
      have hp1 : p = 1 := by omega
      have h4 : (m imax : ℤ) = 2 * m i0 := by subst hq hp1; nlinarith
      exact_mod_cast h4
  refine ⟨hGpos, ?_, ⟨fun heq => ?_, ?_⟩⟩
  · exact key.elim le_of_lt fun ⟨i0, hi0, hsupp⟩ => (hpair i0 hi0 hsupp).1
  · exact key.elim (fun h => absurd heq h.ne) fun ⟨i0, hi0, hsupp⟩ =>
      ⟨i0, hi0, hsupp, (hpair i0 hi0 hsupp).2 heq⟩
  · rintro ⟨i0, hi0, hsupp, h2m⟩
    obtain ⟨hS, hx, -, -, hdvd⟩ := zs_two_support m hm u hsum imax himax hmax i0 hi0 hsupp
    rw [hS, Int.dvd_antisymm (zs_nonneg m u) (by positivity) hx (hdvd h2m), h2m]
    push_cast; ring
theorem zero_sum_height_floor {r : ℕ} (m : Fin r → ℕ) (hm : StrictMono m)
    (hm1 : ∀ i, 1 ≤ m i) (u : Fin r → ℤ) (hsum : ∑ i, u i = 0) (imax : Fin r)
    (himax : u imax ≠ 0) (hmax : ∀ i, u i ≠ 0 → i ≤ imax) :
    (2 : ℝ) / m imax ≤ (zeroSumSplus u : ℝ) / zeroSumGcd m u ∧
      ((zeroSumSplus u : ℝ) / zeroSumGcd m u = 2 / m imax ↔
        ∃ i0, i0 ≠ imax ∧ (∀ i, u i ≠ 0 → i = i0 ∨ i = imax) ∧ m imax = 2 * m i0) := by
  obtain ⟨hG, hle, hiff⟩ := zero_sum_height_floor_int m hm hm1 u hsum imax himax hmax
  have hGR : (0 : ℝ) < zeroSumGcd m u := by exact_mod_cast hG
  have hMR : (0 : ℝ) < m imax := by exact_mod_cast hm1 imax
  refine ⟨(div_le_div_iff₀ hMR hGR).mpr (by exact_mod_cast hle), ?_⟩
  rw [← hiff, div_eq_div_iff hGR.ne' hMR.ne']
  exact ⟨fun h => by exact_mod_cast h.symm, fun h => by exact_mod_cast h.symm⟩
end SingmastersConjecture.Outer
