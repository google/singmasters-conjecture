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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.Common

@[expose] public section

namespace SingmastersConjecture
open NumberField InfinitePlace Finset in
theorem relative_norm_one_height_and_delta_reduction (F N : Type) [Field F] [NumberField F]
    [Field N] [NumberField N] [Algebra F N] [IsScalarTower ℚ F N]
    (hdegN : Module.finrank ℚ N = 20)
    (ι : N ≃ₐ[F] N)
    (hι_inv : ∀ x, ι (ι x) = x)
    (hι_norm : ∀ x, algebraMap F N (Algebra.norm F x) = x * ι x)
    (vPlus : Fin 6 → NumberField.InfinitePlace N)
    (hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom))) :
    (∀ μ : (NumberField.RingOfIntegers N)ˣ,
      Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N) = 1 →
      absLogHeight ((μ : NumberField.RingOfIntegers N) : N) =
        (1 / 20 : ℝ) * ∑ i : Fin 6,
          ((vPlus i).mult : ℝ) *
            |Real.log (vPlus i ((μ : NumberField.RingOfIntegers N) : N))|) ∧
    (∀ (μ : Fin 6 → (NumberField.RingOfIntegers N)ˣ),
      (∀ k, Algebra.norm F ((μ k : NumberField.RingOfIntegers N) : N) = 1) →
      let U : Matrix (Fin 6) (Fin 6) ℝ :=
        Matrix.of fun j k =>
          ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ k : NumberField.RingOfIntegers N) : N))
      U.det ≠ 0 →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ k : Fin 6, ∑ j : Fin 6, |U⁻¹ k j| ≤ K) →
      ∀ (lam : NumberField.RingOfIntegers N), lam ≠ 0 →
      ∀ (M : ℝ), 0 < M →
      (∀ σ : N →+* ℂ, |Real.log ‖σ (lam : N)‖| ≤ M) →
      ∃ (δ : N) (b : Fin 6 → ℤ),
        δ ≠ 0 ∧
        (lam : N) / ι (lam : N) =
          δ * ∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers N) : N) ^ (b k) ∧
        (∀ k : Fin 6, |(b k : ℝ)| ≤ 4 * K * M + 1) ∧
        absLogHeight δ ≤
          (1 / 2 : ℝ) * (∑ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N)) +
          (1 / 20 : ℝ) * Real.log (|Algebra.norm ℚ (lam : N)| : ℝ)) := by
  let vMinus := (fun i : Fin 6 => (vPlus i).comap ι.toRingHom); let vm (i : Fin 6) : ℝ := (
    vPlus i).mult; let pInf (y : N) : ℝ := ∏ v : InfinitePlace N, max (v y) 1 ^ v.mult
  have hmult (i) : (vMinus i).mult = (vPlus i).mult ∧ (vPlus i).mult ≤ 2 := (by
    have hr : (vMinus i).IsReal ↔ (vPlus i).IsReal := (by
      simpa [vMinus] using isReal_comap_iff (w := vPlus i) ι.toRingEquiv)
    by_cases h : (vPlus i).IsReal <;> simp [mult, h, hr])
  have harch_l1 (y : N) (hy : y ≠ 0) (hιy : ι y = y⁻¹) : (Real.log (pInf y) = ∑ i : Fin 6,
      vm i * |Real.log (vPlus i y)|) := (by
    dsimp only [pInf]; rw [Real.log_prod fun _ _ => by positivity,
      ← Fintype.sum_bijective (Sum.elim vPlus vMinus) hv_bij _ _ fun _ => rfl,
      Fintype.sum_sum_type, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Real.log_pow, (hmult i).1,
      show vMinus i y = (vPlus i y)⁻¹ by simp [vMinus, hιy], ← mul_add]; congr 1
    have ha := (vPlus i).pos_iff.mpr hy; rcases le_or_gt 1 (vPlus i y) with h1 | h1; exacts
      [(by rw [max_eq_left h1, max_eq_right (inv_le_one_of_one_le₀ h1), Real.log_one, add_zero,
             abs_of_nonneg (Real.log_nonneg h1)]),
       (by rw [max_eq_right h1.le, max_eq_left (one_lt_inv_iff₀.mpr ⟨ha, h1⟩).le, Real.log_one,
             zero_add, Real.log_inv, abs_of_nonpos (Real.log_nonpos ha.le h1.le)])])
  have h_part1 : (∀ μ : (RingOfIntegers N)ˣ, Algebra.norm F ((μ : _) : N) = 1 →
      absLogHeight ((μ : _) : N) = (1 / 20 : ℝ) * ∑ i : Fin 6,
        vm i * |Real.log (vPlus i ((μ : _) : N))|) := (by
    intro μ hμ; let x : N := (μ : _); have hm : x * ι x = 1 := (by rw [← hι_norm x, hμ, map_one])
    change absLogHeight x = _; simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁,
      mulHeight₁_eq, finprod_finitePlace_max_eq_one (x := x) μ.1.2, mul_one, hdegN]
    rw [show (∏ v : InfinitePlace N, max (v x) 1 ^ v.mult) = pInf x from rfl, harch_l1 x (
      left_ne_zero_of_mul_eq_one hm) (eq_inv_of_mul_eq_one_right hm)]; norm_num; ring)
  refine ⟨h_part1, ?_⟩; intro μ hμ_norm U hU_det K hK hU_inv lam hlam M hM hlam_emb
  let x : N := (lam : N); let z := x / ι x; let w := fun j => vm j * Real.log (vPlus j z)
  have hx : x ≠ 0 := (fun h0 => hlam (Subtype.ext h0))
  have hz := div_ne_zero hx ((map_ne_zero ι).mpr hx); have hιz : ι z = z⁻¹ := (by
    simp only [z, map_div₀, hι_inv, inv_div]); have hw (j) : |w j| ≤ 4 * M := (by
    have hvl (v : InfinitePlace N) : |Real.log (v x)| ≤ M := ((norm_embedding_eq v x).symm ▸
      hlam_emb _); rw [show w j = vm j * _ from rfl, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      show vPlus j z = vPlus j x / vMinus j x by simp only [z, vMinus, map_div₀]; rfl,
      Real.log_div ((vPlus j).pos_iff.mpr hx).ne' ((vMinus j).pos_iff.mpr hx).ne']
    linarith [mul_le_mul (by exact_mod_cast (hmult j).2 : ((vPlus j).mult : ℝ) ≤ 2)
      ((abs_sub (Real.log (vPlus j x)) (Real.log (vMinus j x))).trans
        (by linarith [hvl (vPlus j), hvl (vMinus j)] : _ ≤ 2 * M)) (abs_nonneg _) (by norm_num)])
  let t := Matrix.mulVec U⁻¹ w; let b : Fin 6 → ℤ := fun k => ⌊t k + 1 / 2⌋
  let u : Fin 6 → N := fun k => ((μ k : _) : N); let δ := z * ∏ k, u k ^ (-b k)
  have hUt : Matrix.mulVec U t = w := (by simp only [t, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU_det), Matrix.one_mulVec])
  have ht (k) : |t k| ≤ 4 * K * M := show |∑ j, U⁻¹ k j * w j| ≤ 4 * K * M from
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun j _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _))).trans <| by
        rw [← sum_mul]; nlinarith [hU_inv k, show (0 : ℝ) ≤ 4 * M by linarith]
  have htb (k) : |t k - (b k : ℝ)| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [Int.floor_le (t k + 1 / 2)], by linarith [Int.lt_floor_add_one (t k + 1 / 2)]⟩
  have hum (k) : u k * ι (u k) = 1 := (by rw [← hι_norm (u k), hμ_norm k, map_one])
  have hun (k) := left_ne_zero_of_mul_eq_one (hum k); have hδ_ne : δ ≠ 0 := mul_ne_zero hz (
    prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hun k))
  have hδ_fac : x / ι x = δ * ∏ k, u k ^ (b k) := (by
    change z = (z * ∏ k, u k ^ (-b k)) * ∏ k, u k ^ (b k); rw [mul_assoc, ← prod_mul_distrib,
      prod_eq_one fun k _ => by rw [← zpow_add₀ (hun k), neg_add_cancel, zpow_zero], mul_one])
  have hιδ : ι δ = δ⁻¹ := (by simp only [δ, map_mul, map_prod, map_zpow₀, hιz,
    fun k => eq_inv_of_mul_eq_one_right (hum k), fun k => inv_zpow (u k) (-b k), mul_inv,
    ← prod_inv_distrib])
  have hδ_log (j) : (vm j * Real.log (vPlus j δ) = ∑ k, U j k * (t k - (b k : ℝ))) := (by
    have hvu : ∀ k ∈ univ, vPlus j (u k ^ (-b k)) ≠ 0 := (
      fun k _ => ((vPlus j).pos_iff.mpr (zpow_ne_zero _ (hun k))).ne')
    rw [show vPlus j δ = vPlus j z * ∏ k, vPlus j (u k ^ (-b k)) by simp [δ],
      Real.log_mul ((vPlus j).pos_iff.mpr hz).ne' (prod_ne_zero_iff.mpr hvu), Real.log_prod hvu,
      mul_add, mul_sum, show vm j * Real.log (vPlus j z) = ∑ k, U j k * t k from
      (congrFun hUt j).symm, ← sum_add_distrib]; exact sum_congr rfl fun k _ => (by
      simp only [U, Matrix.of_apply, u, map_zpow₀, Real.log_zpow, Int.cast_neg, vm]; ring))
  have hδ_arch : Real.log (pInf δ) ≤ 10 * ∑ k, absLogHeight ((μ k : _) : N) := (by
    rw [harch_l1 δ hδ_ne hιδ]; have hcol (k) : ∑ j, |U j k| = 20 * absLogHeight (u k) := (by
      have h1 := h_part1 (μ k) (hμ_norm k); simp only [U, Matrix.of_apply, abs_mul,
        abs_of_nonneg (a := vm _) (Nat.cast_nonneg _), vm] at *; dsimp [u] at *; linarith)
    refine ((sum_le_sum (g := fun j => ∑ k, |U j k| * |t k - (b k : ℝ)|) fun j _ => (by
      rw [← abs_of_nonneg (a := vm j) (Nat.cast_nonneg _), ← abs_mul, hδ_log j]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _))).trans_eq
      sum_comm).trans <| (sum_le_sum fun k _ => (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (htb k) (abs_nonneg _)).trans_eq
        (by rw [← sum_mul, hcol k])).trans_eq (by rw [← sum_mul, ← mul_sum]; dsimp [u]; ring))
  have hfin := (finprod_finitePlace_max_le_absNorm (ι x) δ ((map_ne_zero ι).mpr hx)
    (lam.2.map ι.toRingHom.toIntAlgHom) (by
      rw [show ι x * δ = x * ∏ k, u k ^ (-b k) from (by
        simp only [δ, z]; rw [← mul_assoc, mul_div_cancel₀ _ ((map_ne_zero ι).mpr hx)])]
      exact lam.2.mul (isIntegral_prod_zpow_units μ (-b))))
  let pF := ∏ᶠ w : FinitePlace N, max (w δ) 1; have hfp : (0 : ℝ) < pF := zero_lt_one.trans_le (
    finprod_finitePlace_max_ge_one δ)
  have hfl := (Real.log_le_log hfp ((Algebra.norm_eq_of_algEquiv (ι.restrictScalars ℚ) (lam : N)
    : Algebra.norm ℚ (ι (lam : N)) = _) ▸ hfin)); refine ⟨δ, b, hδ_ne, hδ_fac, fun k =>
    by linarith [by simpa [sub_sub_cancel] using abs_sub (t k) (t k - (b k : ℝ)), ht k, htb k], ?_⟩
  rw [show absLogHeight δ = (Real.log (pInf δ) + Real.log pF) / 20 from (by
    simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq, hdegN, pInf]
    rw [Real.log_mul (prod_pos fun _ _ => by positivity).ne' hfp.ne']; norm_num)]; linarith
end SingmastersConjecture
