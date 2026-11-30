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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem j45_mumford_norm_is_square [Fact (Irreducible (polyF45 ℚ))] :
    (∀ s₁ s₂ : ℚ,
      Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) =
        s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
        5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ -
        25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ ^ 2 -
        20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁) ∧
    (∀ a b : Polynomial ℚ, IsReducedMumford45 a b →
      ∃ r : ℚ, r ≠ 0 ∧
        Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) = r ^ 2) :=
by
  have hf_deg : (polyF45 ℚ).natDegree = 5 := by
    have hX5 : ((Polynomial.X : Polynomial ℚ) ^ 5).natDegree = 5 := Polynomial.natDegree_X_pow 5
    have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heq : polyF45 ℚ =
        (Polynomial.X : Polynomial ℚ) ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hf_ne : polyF45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have hcast : ∀ q : ℚ, algebraMap ℚ K45 q = (q : K45) := fun q =>
    eq_ratCast (algebraMap ℚ K45) q
  have hroot : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h0 : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
      rw [theta45, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (polyF45 ℚ)
    simpa only [polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using h0
  have hθ5 : theta45 ^ 5 = 5 * theta45 ^ 3 - 4 * theta45 - 5 := by
    linear_combination hroot
  have hθ6 : theta45 ^ 6 = 5 * theta45 ^ 4 - 4 * theta45 ^ 2 - 5 * theta45 := by
    calc theta45 ^ 6 = theta45 * theta45 ^ 5 := by ring
      _ = theta45 * (5 * theta45 ^ 3 - 4 * theta45 - 5) := by rw [hθ5]
      _ = 5 * theta45 ^ 4 - 4 * theta45 ^ 2 - 5 * theta45 := by ring
  let pb : PowerBasis ℚ K45 := AdjoinRoot.powerBasis hf_ne
  have hdim : pb.dim = 5 := by
    rw [AdjoinRoot.powerBasis_dim hf_ne, hf_deg]
  let B : Module.Basis (Fin 5) ℚ K45 := pb.basis.reindex (finCongr hdim)
  have hB : ∀ j : Fin 5, B j = theta45 ^ j.1 := by
    intro j
    simp only [B, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, Fin.val_cast]
    rfl
  have hB0 : B 0 = 1 := by rw [hB]; rfl
  have hB1 : B 1 = theta45 := by rw [hB]; exact pow_one theta45
  have hB2 : B 2 = theta45 ^ 2 := hB 2
  have hB3 : B 3 = theta45 ^ 3 := hB 3
  have hB4 : B 4 = theta45 ^ 4 := hB 4
  have hrepr : ∀ (c0 c1 c2 c3 c4 : ℚ) (i : Fin 5),
      B.repr (algebraMap ℚ K45 c0 + algebraMap ℚ K45 c1 * theta45 +
        algebraMap ℚ K45 c2 * theta45 ^ 2 + algebraMap ℚ K45 c3 * theta45 ^ 3 +
        algebraMap ℚ K45 c4 * theta45 ^ 4) i =
      match i.1 with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3
      | _ => c4 := by
    intro c0 c1 c2 c3 c4 i
    have hlin : algebraMap ℚ K45 c0 + algebraMap ℚ K45 c1 * theta45 +
        algebraMap ℚ K45 c2 * theta45 ^ 2 + algebraMap ℚ K45 c3 * theta45 ^ 3 +
        algebraMap ℚ K45 c4 * theta45 ^ 4 =
        c0 • B 0 + c1 • B 1 + c2 • B 2 + c3 • B 3 + c4 • B 4 := by
      simp only [hB0, hB1, hB2, hB3, hB4, Algebra.smul_def, mul_one]
    rw [hlin, map_add, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, map_smul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.repr_self]
    fin_cases i <;> simp
  have : Module.Free ℚ K45 := Module.Free.of_basis B
  have : Module.Finite ℚ K45 := Module.Finite.of_basis B
  have hfinrank : Module.finrank ℚ K45 = 5 := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  let σ₁ : Equiv.Perm (Fin 5) :=
    Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
  have hsign1 : Equiv.Perm.sign σ₁ = 1 := by
    simp only [σ₁, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    decide
  have hσ1 : ∀ i : Fin 5, σ₁ i =
      match i.1 with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 0 := by
    intro i; fin_cases i <;> decide
  let σ₂ : Equiv.Perm (Fin 5) := σ₁ * σ₁
  have hsign2 : Equiv.Perm.sign σ₂ = 1 := by
    simp only [σ₂, map_mul, hsign1, mul_one]
  have hσ2 : ∀ i : Fin 5, σ₂ i =
      match i.1 with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 0 | _ => 1 := by
    intro i; fin_cases i <;> decide
  have hnorm_deg1 : ∀ u : ℚ, Algebra.norm ℚ ((u : K45) - theta45) = (polyF45 ℚ).eval u := by
    intro u
    let M₁ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => u | 0, 4 => 5
      | 1, 0 => -1 | 1, 1 => u | 1, 4 => 4
      | 2, 1 => -1 | 2, 2 => u
      | 3, 2 => -1 | 3, 3 => u | 3, 4 => -5
      | 4, 3 => -1 | 4, 4 => u
      | _, _ => 0
    have hM₁ : Algebra.leftMulMatrix B ((u : K45) - theta45) = M₁ := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      fin_cases j
      · change (B.repr (((u : K45) - theta45) * B 0)) i = M₁ i 0
        have h0 : ((u : K45) - theta45) * B 0 =
            algebraMap ℚ K45 u + algebraMap ℚ K45 (-1) * theta45 +
            algebraMap ℚ K45 0 * theta45 ^ 2 + algebraMap ℚ K45 0 * theta45 ^ 3 +
            algebraMap ℚ K45 0 * theta45 ^ 4 := by
          rw [hB0, ← hcast u]; simp only [map_zero, map_neg, map_one]; ring
        rw [h0, hrepr]; fin_cases i <;> rfl
      · change (B.repr (((u : K45) - theta45) * B 1)) i = M₁ i 1
        have h1 : ((u : K45) - theta45) * B 1 =
            algebraMap ℚ K45 0 + algebraMap ℚ K45 u * theta45 +
            algebraMap ℚ K45 (-1) * theta45 ^ 2 + algebraMap ℚ K45 0 * theta45 ^ 3 +
            algebraMap ℚ K45 0 * theta45 ^ 4 := by
          rw [hB1, ← hcast u]; simp only [map_zero, map_neg, map_one]; ring
        rw [h1, hrepr]; fin_cases i <;> rfl
      · change (B.repr (((u : K45) - theta45) * B 2)) i = M₁ i 2
        have h2 : ((u : K45) - theta45) * B 2 =
            algebraMap ℚ K45 0 + algebraMap ℚ K45 0 * theta45 +
            algebraMap ℚ K45 u * theta45 ^ 2 + algebraMap ℚ K45 (-1) * theta45 ^ 3 +
            algebraMap ℚ K45 0 * theta45 ^ 4 := by
          rw [hB2, ← hcast u]; simp only [map_zero, map_neg, map_one]; ring
        rw [h2, hrepr]; fin_cases i <;> rfl
      · change (B.repr (((u : K45) - theta45) * B 3)) i = M₁ i 3
        have h3 : ((u : K45) - theta45) * B 3 =
            algebraMap ℚ K45 0 + algebraMap ℚ K45 0 * theta45 +
            algebraMap ℚ K45 0 * theta45 ^ 2 + algebraMap ℚ K45 u * theta45 ^ 3 +
            algebraMap ℚ K45 (-1) * theta45 ^ 4 := by
          rw [hB3, ← hcast u]; simp only [map_zero, map_neg, map_one]; ring
        rw [h3, hrepr]; fin_cases i <;> rfl
      · change (B.repr (((u : K45) - theta45) * B 4)) i = M₁ i 4
        have h4 : ((u : K45) - theta45) * B 4 =
            algebraMap ℚ K45 5 + algebraMap ℚ K45 4 * theta45 +
            algebraMap ℚ K45 0 * theta45 ^ 2 + algebraMap ℚ K45 (-5) * theta45 ^ 3 +
            algebraMap ℚ K45 u * theta45 ^ 4 := by
          rw [hB4, ← hcast u]; simp only [map_zero, map_neg, map_ofNat]
          linear_combination -hθ5
        rw [h4, hrepr]; fin_cases i <;> rfl
    let E₁ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
      | 4, 0 => u | 4, 1 => u ^ 2 | 4, 2 => u ^ 3 | 4, 3 => u ^ 4
      | _, _ => 0
    let U₁ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => -1 | 0, 1 => u | 0, 4 => 4
      | 1, 1 => -1 | 1, 2 => u
      | 2, 2 => -1 | 2, 3 => u | 2, 4 => -5
      | 3, 3 => -1 | 3, 4 => u
      | 4, 4 => u ^ 5 - 5 * u ^ 3 + 4 * u + 5
      | _, _ => 0
    have hE₁_det : E₁.det = 1 := by
      have htri : E₁.BlockTriangular OrderDual.toDual := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> rfl
      rw [Matrix.det_of_isLowerTriangular E₁ htri, Fin.prod_univ_five]
      norm_num [E₁]
    have hU₁_det : U₁.det = u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := by
      have htri : U₁.BlockTriangular id := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> rfl
      rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_five]
      simp [U₁]
    have hmul₁ : E₁ * M₁.submatrix σ₁ id = U₁ := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      simp only [Matrix.submatrix_apply, id_eq, hσ1]
      fin_cases i <;> fin_cases j <;> (simp [E₁, M₁, U₁] <;> ring)
    rw [Algebra.norm_eq_matrix_det B, hM₁]
    have hperm : (M₁.submatrix σ₁ id).det = M₁.det := by
      rw [Matrix.det_permute, hsign1]; simp
    have hdet : U₁.det = M₁.det := by
      rw [← hmul₁, Matrix.det_mul, hE₁_det, one_mul, hperm]
    rw [← hdet, hU₁_det]
    simp [polyF45]
  have hnorm_deg2 : ∀ s₁ s₂ : ℚ,
      Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) =
        s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
        5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ -
        25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ ^ 2 -
        20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁ := by
    intro s₁ s₂
    let M₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => s₂ | 0, 3 => -5 | 0, 4 => 5 * s₁
      | 1, 0 => -s₁ | 1, 1 => s₂ | 1, 3 => -4 | 1, 4 => 4 * s₁ - 5
      | 2, 0 => 1 | 2, 1 => -s₁ | 2, 2 => s₂ | 2, 4 => -4
      | 3, 1 => 1 | 3, 2 => -s₁ | 3, 3 => s₂ + 5 | 3, 4 => -5 * s₁
      | 4, 2 => 1 | 4, 3 => -s₁ | 4, 4 => s₂ + 5
      | _, _ => 0
    have hM₂ : Algebra.leftMulMatrix B (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) = M₂ := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      fin_cases j
      · change (B.repr ((theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 0)) i = M₂ i 0
        have h0 : (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 0 =
            algebraMap ℚ K45 s₂ + algebraMap ℚ K45 (-s₁) * theta45 +
            algebraMap ℚ K45 1 * theta45 ^ 2 + algebraMap ℚ K45 0 * theta45 ^ 3 +
            algebraMap ℚ K45 0 * theta45 ^ 4 := by
          rw [hB0, ← hcast s₁, ← hcast s₂]; simp only [map_zero, map_one, map_neg]; ring
        rw [h0, hrepr]; fin_cases i <;> rfl
      · change (B.repr ((theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 1)) i = M₂ i 1
        have h1 : (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 1 =
            algebraMap ℚ K45 0 + algebraMap ℚ K45 s₂ * theta45 +
            algebraMap ℚ K45 (-s₁) * theta45 ^ 2 + algebraMap ℚ K45 1 * theta45 ^ 3 +
            algebraMap ℚ K45 0 * theta45 ^ 4 := by
          rw [hB1, ← hcast s₁, ← hcast s₂]; simp only [map_zero, map_one, map_neg]; ring
        rw [h1, hrepr]; fin_cases i <;> rfl
      · change (B.repr ((theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 2)) i = M₂ i 2
        have h2 : (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 2 =
            algebraMap ℚ K45 0 + algebraMap ℚ K45 0 * theta45 +
            algebraMap ℚ K45 s₂ * theta45 ^ 2 + algebraMap ℚ K45 (-s₁) * theta45 ^ 3 +
            algebraMap ℚ K45 1 * theta45 ^ 4 := by
          rw [hB2, ← hcast s₁, ← hcast s₂]; simp only [map_zero, map_one, map_neg]; ring
        rw [h2, hrepr]; fin_cases i <;> rfl
      · change (B.repr ((theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 3)) i = M₂ i 3
        have h3 : (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 3 =
            algebraMap ℚ K45 (-5) + algebraMap ℚ K45 (-4) * theta45 +
            algebraMap ℚ K45 0 * theta45 ^ 2 + algebraMap ℚ K45 (s₂ + 5) * theta45 ^ 3 +
            algebraMap ℚ K45 (-s₁) * theta45 ^ 4 := by
          rw [hB3, ← hcast s₁, ← hcast s₂]
          simp only [map_zero, map_neg, map_add, map_ofNat]
          linear_combination hθ5
        rw [h3, hrepr]; fin_cases i <;> rfl
      · change (B.repr ((theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 4)) i = M₂ i 4
        have h4 : (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) * B 4 =
            algebraMap ℚ K45 (5 * s₁) + algebraMap ℚ K45 (4 * s₁ - 5) * theta45 +
            algebraMap ℚ K45 (-4) * theta45 ^ 2 + algebraMap ℚ K45 (-5 * s₁) * theta45 ^ 3 +
            algebraMap ℚ K45 (s₂ + 5) * theta45 ^ 4 := by
          rw [hB4, ← hcast s₁, ← hcast s₂]
          simp only [map_neg, map_add, map_sub, map_mul, map_ofNat]
          linear_combination hθ6 - algebraMap ℚ K45 s₁ * hθ5
        rw [h4, hrepr]; fin_cases i <;> rfl
    let E₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
      | 3, 0 => -s₂ | 3, 1 => -s₁ * s₂ | 3, 2 => s₂ ^ 2 - s₁ ^ 2 * s₂
      | 4, 0 => s₁ | 4, 1 => s₁ ^ 2 - s₂ | 4, 2 => s₁ ^ 3 - 2 * s₁ * s₂
      | _, _ => 0
    let S00 : ℚ := s₁ ^ 3 * s₂ - 2 * s₁ * s₂ ^ 2 - 5 * s₁ * s₂ - 5
    let S01 : ℚ := -s₁ ^ 2 * s₂ ^ 2 + s₂ ^ 3 + 5 * s₂ ^ 2 + 4 * s₂ + 5 * s₁
    let S10 : ℚ := -s₁ ^ 4 + 3 * s₁ ^ 2 * s₂ + 5 * s₁ ^ 2 - s₂ ^ 2 - 5 * s₂ - 4
    let U₂ : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => -s₁ | 0, 2 => s₂ | 0, 4 => -4
      | 1, 1 => 1 | 1, 2 => -s₁ | 1, 3 => s₂ + 5 | 1, 4 => -5 * s₁
      | 2, 2 => 1 | 2, 3 => -s₁ | 2, 4 => s₂ + 5
      | 3, 3 => S00 | 3, 4 => S01
      | 4, 3 => S10 | 4, 4 => S00
      | _, _ => 0
    have hE₂_det : E₂.det = 1 := by
      have htri : E₂.BlockTriangular OrderDual.toDual := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> rfl
      rw [Matrix.det_of_isLowerTriangular E₂ htri, Fin.prod_univ_five]
      norm_num [E₂]
    have hmul₂ : E₂ * M₂.submatrix σ₂ id = U₂ := by
      have h3 : (3 : Fin 5).1 = 3 := rfl
      have h4 : (4 : Fin 5).1 = 4 := rfl
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      simp only [Matrix.submatrix_apply, id_eq, hσ2]
      fin_cases i <;> fin_cases j <;>
        (simp only [E₂, M₂, U₂, S00, S01, S10, Matrix.of_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two, h3, h4, Fin.isValue]; ring)
    have hdet_col0 : ∀ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ),
        A 0 0 = 1 → (∀ i : Fin n, A i.succ 0 = 0) →
        A.det = (A.submatrix Fin.succ Fin.succ).det := by
      intro n A h0 hrest
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [h0, hrest, Fin.succAbove_zero]
    have hU₂_det : U₂.det = S00 * S00 - S01 * S10 := by
      rw [hdet_col0 U₂ rfl (fun i => by fin_cases i <;> rfl)]
      rw [hdet_col0 _ rfl (fun i => by fin_cases i <;> rfl)]
      rw [hdet_col0 _ rfl (fun i => by fin_cases i <;> rfl)]
      rw [Matrix.det_fin_two]
      rfl
    rw [Algebra.norm_eq_matrix_det B, hM₂]
    have hperm : (M₂.submatrix σ₂ id).det = M₂.det := by
      rw [Matrix.det_permute, hsign2]; simp
    have hdet : U₂.det = M₂.det := by
      rw [← hmul₂, Matrix.det_mul, hE₂_det, one_mul, hperm]
    rw [← hdet, hU₂_det]
    dsimp only [S00, S01, S10]
    ring
  refine ⟨hnorm_deg2, ?_⟩
  intro a b hred
  have ha_ne : a ≠ 0 := hred.1.ne_zero
  have ha_eval_ne : Polynomial.aeval theta45 a ≠ 0 := by
    intro h0
    have h0' : AdjoinRoot.mk (polyF45 ℚ) a = 0 := by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
      rw [congrArg (fun f => Polynomial.eval₂ f (AdjoinRoot.root (polyF45 ℚ)) a)
        (RingHom.ext_rat _ _)]
      exact h0
    rw [AdjoinRoot.mk_eq_zero] at h0'
    have hdvd := Polynomial.natDegree_le_of_dvd h0' ha_ne
    have hle := hred.2.1
    omega
  have hm5_ne : (-5 : K45) ≠ 0 := by
    intro h0
    have h1 : algebraMap ℚ K45 (-5 : ℚ) = algebraMap ℚ K45 (0 : ℚ) := by
      rw [map_neg, map_ofNat, map_zero]; exact h0
    have h2 : (-5 : ℚ) = 0 := (algebraMap ℚ K45).injective h1
    norm_num at h2
  have hprod_ne : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm5_ne) ha_eval_ne
  have hnorm_ne : Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hprod_ne
  suffices ∃ r : ℚ,
      Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) = r ^ 2 by
    rcases this with ⟨r, hr⟩
    refine ⟨r, ?_, hr⟩
    intro hr0
    rw [hr0, zero_pow (by norm_num)] at hr
    exact hnorm_ne hr
  have hdeg_le : a.natDegree ≤ 2 := hred.2.1
  interval_cases hdeg : a.natDegree
  · have ha1 : a = 1 := by
      ext n
      match n with
      | 0 =>
        have h0 := hred.1.coeff_natDegree
        rw [hdeg] at h0
        simp [h0]
      | n + 1 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_one]
        simp
    refine ⟨1, ?_⟩
    rw [ha1, pow_zero, map_one, one_mul, map_one]
    norm_num
  · let u : ℚ := -a.coeff 0
    let y₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X - Polynomial.C u := by
      ext n
      match n with
      | 0 => simp [u]
      | 1 =>
        have h1 := hred.1.coeff_natDegree
        rw [hdeg] at h1
        simp [h1]
      | n + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X]
    have hb_deg : b.degree < (1 : ℕ) := by
      have h := hred.2.2.1
      rwa [Polynomial.degree_eq_natDegree ha_ne, hdeg] at h
    have hb_eq : b = Polynomial.C y₀ := by
      ext n
      match n with
      | 0 => simp [y₀]
      | n + 1 =>
        rw [(Polynomial.degree_lt_iff_coeff_zero b 1).mp hb_deg (n + 1) (by omega),
          Polynomial.coeff_C]
        simp
    rcases hred.2.2.2 with ⟨q₀, hq₀⟩
    rw [ha_eq, hb_eq] at hq₀
    have hev := congrArg (Polynomial.eval u) hq₀
    simp only [curvePoly45, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, sub_self, zero_mul] at hev
    have hf_eq : 5 * (polyF45 ℚ).eval u = y₀ ^ 2 := by linarith only [hev]
    refine ⟨25 * y₀, ?_⟩
    rw [ha_eq]
    have hval : (-5 : K45) ^ 1 * Polynomial.aeval theta45 (Polynomial.X - Polynomial.C u) =
        algebraMap ℚ K45 5 * ((u : K45) - theta45) := by
      simp only [pow_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat, hcast]
      ring
    rw [hval, map_mul, Algebra.norm_algebraMap, hfinrank, hnorm_deg1 u]
    calc (5 : ℚ) ^ 5 * (polyF45 ℚ).eval u
        = 5 ^ 4 * (5 * (polyF45 ℚ).eval u) := by ring
      _ = 5 ^ 4 * y₀ ^ 2 := by rw [hf_eq]
      _ = (25 * y₀) ^ 2 := by ring
  · let s₁ : ℚ := -a.coeff 1
    let s₂ : ℚ := a.coeff 0
    let b₁ : ℚ := b.coeff 1
    let b₀ : ℚ := b.coeff 0
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
      ext n
      match n with
      | 0 => simp [s₂]
      | 1 => simp [s₁]
      | 2 =>
        have h2 := hred.1.coeff_natDegree
        rw [hdeg] at h2
        simp [h2, Polynomial.coeff_X_pow]
      | n + 3 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X_pow]
    have hb_deg : b.degree < (2 : ℕ) := by
      have h := hred.2.2.1
      rwa [Polynomial.degree_eq_natDegree ha_ne, hdeg] at h
    have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
      ext n
      match n with
      | 0 => simp [b₀]
      | 1 => simp [b₁]
      | n + 2 =>
        rw [(Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_deg (n + 2) (by omega)]
        simp
    let A₁ : ℚ := 5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
    let A₀ : ℚ := -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
    let B₁ : ℚ := b₁ ^ 2 * s₁ + 2 * b₁ * b₀
    let B₀ : ℚ := b₀ ^ 2 - b₁ ^ 2 * s₂
    let q : Polynomial ℚ :=
      5 * Polynomial.X ^ 3 +
      Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
      Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
      Polynomial.C (-b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)
    have hdiv_id : curvePoly45 ℚ - b ^ 2 =
        a * q + (Polynomial.C (A₁ - B₁) * Polynomial.X + Polynomial.C (A₀ - B₀)) := by
      rw [ha_eq, hb_eq]
      simp only [curvePoly45, polyF45, q, A₁, A₀, B₁, B₀,
        map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rcases hred.2.2.2 with ⟨q₀, hq₀⟩
    have hrem : a * (q₀ - q) =
        Polynomial.C (A₁ - B₁) * Polynomial.X + Polynomial.C (A₀ - B₀) := by
      linear_combination -hq₀ + hdiv_id
    have hqq : q₀ - q = 0 := by
      by_contra hne
      have hdeg_lhs : (a * (q₀ - q)).natDegree = 2 + (q₀ - q).natDegree := by
        rw [Polynomial.natDegree_mul ha_ne hne, hdeg]
      have hdeg_rhs : (Polynomial.C (A₁ - B₁) * Polynomial.X + Polynomial.C (A₀ - B₀)).natDegree ≤
          1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        match N with
        | 0 | 1 => omega
        | N + 2 => simp
      rw [hrem] at hdeg_lhs
      omega
    have hrem0 : Polynomial.C (A₁ - B₁) * Polynomial.X + Polynomial.C (A₀ - B₀) = 0 := by
      rw [← hrem, hqq, mul_zero]
    have hAB1 : A₁ = B₁ := by
      have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem0
      simp at hc1
      linarith only [hc1]
    have hAB0 : A₀ = B₀ := by
      have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem0
      simp [Polynomial.coeff_C] at hc0
      linarith only [hc0]
    have h25P : 25 * (s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
        5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ -
        25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ ^ 2 -
        20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁) =
        (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2) ^ 2 := by
      have h1 : 25 * (s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
          5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ -
          25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ ^ 2 -
          20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁) =
          A₁ ^ 2 * s₂ + A₁ * A₀ * s₁ + A₀ ^ 2 := by
        dsimp only [A₁, A₀]; ring
      have h2 : B₁ ^ 2 * s₂ + B₁ * B₀ * s₁ + B₀ ^ 2 =
          (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2) ^ 2 := by
        dsimp only [B₁, B₀]; ring
      rw [h1, hAB1, hAB0, h2]
    refine ⟨625 * (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2), ?_⟩
    rw [ha_eq]
    have hval : (-5 : K45) ^ 2 *
        Polynomial.aeval theta45 (Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X +
          Polynomial.C s₂) =
        algebraMap ℚ K45 25 * (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) := by
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_ofNat, hcast]
      ring
    rw [hval, map_mul, Algebra.norm_algebraMap, hfinrank, hnorm_deg2 s₁ s₂]
    linear_combination (25 : ℚ) ^ 4 * h25P

end SingmastersConjecture
