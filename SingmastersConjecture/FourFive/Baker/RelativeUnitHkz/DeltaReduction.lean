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

@[expose] public section

namespace SingmastersConjecture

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
          (1 / 20 : ℝ) * Real.log (|Algebra.norm ℚ (lam : N)| : ℝ)) :=
by
  let vMinus : Fin 6 → NumberField.InfinitePlace N :=
    fun i => (vPlus i).comap ι.toRingHom
  have hmult_eq_and_le : ∀ i : Fin 6, (vMinus i).mult = (vPlus i).mult ∧ (vPlus i).mult ≤ 2 := by
    intro i
    have hreal_iff : (vMinus i).IsReal ↔ (vPlus i).IsReal := by
      simpa [vMinus] using
        (NumberField.InfinitePlace.isReal_comap_iff (w := vPlus i) ι.toRingEquiv)
    have hcplx_iff : (vMinus i).IsComplex ↔ (vPlus i).IsComplex := by
      rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex,
        ← NumberField.InfinitePlace.not_isReal_iff_isComplex, hreal_iff]
    rcases NumberField.InfinitePlace.isReal_or_isComplex (vPlus i) with hr | hc
    · have hr' : (vMinus i).IsReal := hreal_iff.mpr hr
      have h1 : (vPlus i).mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨vPlus i, hr⟩
      have h2 : (vMinus i).mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨vMinus i, hr'⟩
      omega
    · have hc' : (vMinus i).IsComplex := hcplx_iff.mpr hc
      have h1 : (vPlus i).mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨vPlus i, hc⟩
      have h2 : (vMinus i).mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨vMinus i, hc'⟩
      omega
  have hlog_max_pair : ∀ a : ℝ, 0 < a →
      Real.log (max a 1 * max a⁻¹ 1) = |Real.log a| := by
    intro a ha
    rcases le_or_gt 1 a with ha1 | ha1
    · have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
      rw [max_eq_left ha1, max_eq_right hinv, mul_one, abs_of_nonneg (Real.log_nonneg ha1)]
    · have hinv : 1 < a⁻¹ := one_lt_inv_iff₀.mpr ⟨ha, ha1⟩
      rw [max_eq_right ha1.le, max_eq_left hinv.le, one_mul, Real.log_inv,
        abs_of_nonpos (Real.log_nonpos ha.le ha1.le)]
  have harch_l1 : ∀ y : N, y ≠ 0 → ι y = y⁻¹ →
      Real.log (∏ v : NumberField.InfinitePlace N, max (v y) 1 ^ v.mult) =
        ∑ i : Fin 6, ((vPlus i).mult : ℝ) * |Real.log (vPlus i y)| := by
    intro y hy hιy
    let e : Fin 6 ⊕ Fin 6 ≃ NumberField.InfinitePlace N :=
      Equiv.ofBijective (Sum.elim vPlus vMinus) hv_bij
    have hprod_eq : (∏ v : NumberField.InfinitePlace N, max (v y) 1 ^ v.mult) =
        ∏ i : Fin 6, (max (vPlus i y) 1 * max (vPlus i y)⁻¹ 1) ^ (vPlus i).mult := by
      rw [← Fintype.prod_equiv e (fun s => max (e s y) 1 ^ (e s).mult)
        (fun v => max (v y) 1 ^ v.mult) (fun _ => rfl)]
      rw [Fintype.prod_sum_type]
      have hleft : ∀ i : Fin 6, e (Sum.inl i) = vPlus i := fun _ => rfl
      have hright : ∀ i : Fin 6, e (Sum.inr i) = vMinus i := fun _ => rfl
      simp only [hleft, hright]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hv_inv : vMinus i y = (vPlus i y)⁻¹ := by
        rw [show vMinus i y = vPlus i (ι y) from NumberField.InfinitePlace.comap_apply _ _ _,
          hιy, map_inv₀]
      rw [(hmult_eq_and_le i).1, hv_inv, ← mul_pow]
    rw [hprod_eq]
    have hfactor_ne : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
        (max (vPlus i y) 1 * max (vPlus i y)⁻¹ 1) ^ (vPlus i).mult ≠ 0 := by
      intro i _
      have h1 : (1 : ℝ) ≤ max (vPlus i y) 1 * max (vPlus i y)⁻¹ 1 := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ max (vPlus i y) 1 * max (vPlus i y)⁻¹ 1 :=
            mul_le_mul (le_max_right _ _) (le_max_right _ _) zero_le_one
              (le_trans zero_le_one (le_max_right _ _))
      exact (pow_pos (lt_of_lt_of_le zero_lt_one h1) _).ne'
    rw [Real.log_prod hfactor_ne]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, hlog_max_pair (vPlus i y) ((vPlus i).pos_iff.mpr hy)]
  have h_fin_le_one : ∀ (w : NumberField.FinitePlace N) (x : N), IsIntegral ℤ x → w x ≤ 1 := by
    intro w x hx
    rw [← NumberField.FinitePlace.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one (K := N) (v := w.maximalIdeal) ⟨x, hx⟩
  have h_part1 : ∀ μ : (NumberField.RingOfIntegers N)ˣ,
      Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N) = 1 →
      absLogHeight ((μ : NumberField.RingOfIntegers N) : N) =
        (1 / 20 : ℝ) * ∑ i : Fin 6,
          ((vPlus i).mult : ℝ) *
            |Real.log (vPlus i ((μ : NumberField.RingOfIntegers N) : N))| := by
    intro μ hμ_norm
    let x : N := ((μ : NumberField.RingOfIntegers N) : N)
    have hmul1 : x * ι x = 1 := by
      have h := hι_norm x
      rw [hμ_norm, map_one] at h
      exact h.symm
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul1
      exact zero_ne_one hmul1
    have hιx : ι x = x⁻¹ := eq_inv_of_mul_eq_one_right hmul1
    have hx_int : IsIntegral ℤ x := (μ : NumberField.RingOfIntegers N).2
    have hfin1 : ∏ᶠ (w : NumberField.FinitePlace N), max (w x) 1 = 1 := by
      have hfun : (fun w : NumberField.FinitePlace N => max (w x) 1) = fun _ => 1 := by
        ext w
        exact max_eq_right (h_fin_le_one w x hx_int)
      rw [hfun, finprod_one]
    change absLogHeight x =
      (1 / 20 : ℝ) * ∑ i : Fin 6, ((vPlus i).mult : ℝ) * |Real.log (vPlus i x)|
    simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq,
      hfin1, mul_one, hdegN]
    rw [harch_l1 x hx_ne hιx]
    norm_num
    ring
  have h_fin_denom : ∀ (a y : N), a ≠ 0 → y ≠ 0 → IsIntegral ℤ a → IsIntegral ℤ (a * y) →
      (1 : ℝ) ≤ (∏ᶠ w : NumberField.FinitePlace N, max (w y) 1) ∧
      Real.log (∏ᶠ w : NumberField.FinitePlace N, max (w y) 1) ≤
        Real.log (|Algebra.norm ℚ a| : ℝ) := by
    intro a y ha hy ha_int hay_int
    classical
    have hf : (Function.mulSupport (fun w : NumberField.FinitePlace N => max (w y) 1)).Finite :=
      (NumberField.FinitePlace.hasFiniteMulSupport hy).subset fun w hw => by
        simp only [Function.mem_mulSupport] at hw ⊢
        intro h1
        exact hw (by rw [h1, max_self])
    have hg : (Function.mulSupport (fun w : NumberField.FinitePlace N => (w a)⁻¹)).Finite :=
      (NumberField.FinitePlace.hasFiniteMulSupport ha).subset fun w hw => by
        simp only [Function.mem_mulSupport] at hw ⊢
        intro h1
        exact hw (by rw [h1, inv_one])
    let S : Finset (NumberField.FinitePlace N) := hf.toFinset ∪ hg.toFinset
    have hSf : Function.mulSupport (fun w : NumberField.FinitePlace N => max (w y) 1) ⊆
        (S : Set (NumberField.FinitePlace N)) := fun w hw => by
      simp only [S, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inl hw
    have hSg : Function.mulSupport (fun w : NumberField.FinitePlace N => (w a)⁻¹) ⊆
        (S : Set (NumberField.FinitePlace N)) := fun w hw => by
      simp only [S, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw
    have hpt_le : ∀ w : NumberField.FinitePlace N, max (w y) 1 ≤ (w a)⁻¹ := by
      intro w
      have hwa_pos : 0 < w a := NumberField.FinitePlace.pos_iff.mpr ha
      have hwa_le : w a ≤ 1 := h_fin_le_one w a ha_int
      have hway_le : w a * w y ≤ 1 := by
        rw [← map_mul]
        exact h_fin_le_one w (a * y) hay_int
      refine max_le ?_ ?_
      · rw [← one_div, le_div_iff₀' hwa_pos]
        exact hway_le
      · exact (one_le_inv₀ hwa_pos).mpr hwa_le
    have hge1 : (1 : ℝ) ≤ ∏ᶠ w : NumberField.FinitePlace N, max (w y) 1 := by
      rw [finprod_eq_prod_of_mulSupport_subset _ hSf]
      calc (1 : ℝ) = ∏ _w ∈ S, (1 : ℝ) := by simp
        _ ≤ ∏ w ∈ S, max (w y) 1 :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) (fun w _ => le_max_right _ _)
    have hle_inv : (∏ᶠ w : NumberField.FinitePlace N, max (w y) 1) ≤
        ∏ᶠ w : NumberField.FinitePlace N, (w a)⁻¹ := by
      rw [finprod_eq_prod_of_mulSupport_subset _ hSf,
        finprod_eq_prod_of_mulSupport_subset _ hSg]
      exact Finset.prod_le_prod (fun w _ => le_trans zero_le_one (le_max_right _ _))
        (fun w _ => hpt_le w)
    have hprod_inv_eq : (∏ᶠ w : NumberField.FinitePlace N, (w a)⁻¹) =
        (|Algebra.norm ℚ a| : ℝ) := by
      rw [finprod_inv_distrib]
      have hpf := NumberField.prod_abs_eq_one ha
      have hinf := NumberField.InfinitePlace.prod_eq_abs_norm a
      rw [hinf] at hpf
      have hne : (∏ᶠ w : NumberField.FinitePlace N, w a) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpf
        exact zero_ne_one hpf
      have heq_cast : ((|Algebra.norm ℚ a| : ℚ) : ℝ) = (|Algebra.norm ℚ a| : ℝ) := by
        exact_mod_cast rfl
      rw [heq_cast] at hpf
      exact (eq_inv_of_mul_eq_one_left hpf).symm
    refine ⟨hge1, ?_⟩
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) (hle_inv.trans hprod_inv_eq.le)
  refine ⟨h_part1, ?_⟩
  intro μ hμ_norm U hU_det K hK hU_inv lam hlam M hM hlam_emb
  let xlam : N := (lam : N)
  have hxlam_ne : xlam ≠ 0 := fun h0 => hlam (Subtype.ext h0)
  have hιxlam_ne : ι xlam ≠ 0 := (map_ne_zero ι).mpr hxlam_ne
  let z : N := xlam / ι xlam
  have hz_ne : z ≠ 0 := div_ne_zero hxlam_ne hιxlam_ne
  have hιz : ι z = z⁻¹ := by
    simp only [z, map_div₀, hι_inv, inv_div]
  let w : Fin 6 → ℝ := fun j => ((vPlus j).mult : ℝ) * Real.log (vPlus j z)
  have hv_lam_bound : ∀ v : NumberField.InfinitePlace N, |Real.log (v xlam)| ≤ M := by
    intro v
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    exact hlam_emb v.embedding
  have hw_bound : ∀ j : Fin 6, |w j| ≤ 4 * M := by
    intro j
    have hvz : vPlus j z = vPlus j xlam / vMinus j xlam := by
      simp only [z, vMinus, map_div₀, NumberField.InfinitePlace.comap_apply]
      rfl
    have hp1 : 0 < vPlus j xlam := (vPlus j).pos_iff.mpr hxlam_ne
    have hp2 : 0 < vMinus j xlam := (vMinus j).pos_iff.mpr hxlam_ne
    have hlogz : Real.log (vPlus j z) = Real.log (vPlus j xlam) - Real.log (vMinus j xlam) := by
      rw [hvz, Real.log_div hp1.ne' hp2.ne']
    have hlogz_abs : |Real.log (vPlus j z)| ≤ 2 * M := by
      rw [hlogz]
      calc |Real.log (vPlus j xlam) - Real.log (vMinus j xlam)|
          ≤ |Real.log (vPlus j xlam)| + |Real.log (vMinus j xlam)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hv_lam_bound (vPlus j)) (hv_lam_bound (vMinus j))
        _ = 2 * M := by ring
    have hd_le : ((vPlus j).mult : ℝ) ≤ 2 := by exact_mod_cast (hmult_eq_and_le j).2
    have hd_nn : (0 : ℝ) ≤ ((vPlus j).mult : ℝ) := Nat.cast_nonneg _
    simp only [w, abs_mul, abs_of_nonneg hd_nn]
    calc ((vPlus j).mult : ℝ) * |Real.log (vPlus j z)|
        ≤ 2 * (2 * M) := mul_le_mul hd_le hlogz_abs (abs_nonneg _) (by norm_num)
      _ = 4 * M := by ring
  let t : Fin 6 → ℝ := Matrix.mulVec U⁻¹ w
  have hUt : Matrix.mulVec U t = w := by
    have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hU_det
    simp only [t, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU_unit, Matrix.one_mulVec]
  have ht_bound : ∀ k : Fin 6, |t k| ≤ 4 * K * M := by
    intro k
    have h1 : |t k| ≤ ∑ j : Fin 6, |U⁻¹ k j| * |w j| := by
      simp only [t, Matrix.mulVec, dotProduct]
      calc |∑ j : Fin 6, U⁻¹ k j * w j|
          ≤ ∑ j : Fin 6, |U⁻¹ k j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin 6, |U⁻¹ k j| * |w j| :=
            Finset.sum_congr rfl fun j _ => abs_mul _ _
    have h2 : ∑ j : Fin 6, |U⁻¹ k j| * |w j| ≤ (∑ j : Fin 6, |U⁻¹ k j|) * (4 * M) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw_bound j) (abs_nonneg _)
    have h3 : (∑ j : Fin 6, |U⁻¹ k j|) * (4 * M) ≤ K * (4 * M) :=
      mul_le_mul_of_nonneg_right (hU_inv k) (by linarith)
    calc |t k| ≤ K * (4 * M) := h1.trans (h2.trans h3)
      _ = 4 * K * M := by ring
  let b : Fin 6 → ℤ := fun k => ⌊t k + 1 / 2⌋
  have htb_bound : ∀ k : Fin 6, |t k - (b k : ℝ)| ≤ 1 / 2 := by
    intro k
    have hle : (b k : ℝ) ≤ t k + 1 / 2 := Int.floor_le (t k + 1 / 2)
    have hlt : t k + 1 / 2 < (b k : ℝ) + 1 := Int.lt_floor_add_one (t k + 1 / 2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb_bound : ∀ k : Fin 6, |(b k : ℝ)| ≤ 4 * K * M + 1 := by
    intro k
    have hsplit : (b k : ℝ) = t k - (t k - (b k : ℝ)) := by ring
    have h1 : |(b k : ℝ)| ≤ |t k| + |t k - (b k : ℝ)| := by
      calc |(b k : ℝ)| = |t k - (t k - (b k : ℝ))| := congrArg abs hsplit
        _ ≤ |t k| + |t k - (b k : ℝ)| := abs_sub _ _
    linarith [h1, ht_bound k, htb_bound k]
  let u : Fin 6 → N := fun k => ((μ k : NumberField.RingOfIntegers N) : N)
  have hu_mul : ∀ k : Fin 6, u k * ι (u k) = 1 := by
    intro k
    have h := hι_norm (u k)
    rw [hμ_norm k, map_one] at h
    exact h.symm
  have hu_ne : ∀ k : Fin 6, u k ≠ 0 := by
    intro k h0
    have h := hu_mul k
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have hιu : ∀ k : Fin 6, ι (u k) = (u k)⁻¹ := fun k => eq_inv_of_mul_eq_one_right (hu_mul k)
  let δ : N := z * ∏ k : Fin 6, (u k) ^ (-b k)
  have hδ_ne : δ ≠ 0 :=
    mul_ne_zero hz_ne (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hu_ne k))
  have hδ_fac : xlam / ι xlam = δ * ∏ k : Fin 6, (u k) ^ (b k) := by
    change z = (z * ∏ k : Fin 6, (u k) ^ (-b k)) * ∏ k : Fin 6, (u k) ^ (b k)
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have hprod1 : (∏ k : Fin 6, (u k) ^ (-b k) * (u k) ^ (b k)) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      rw [← zpow_add₀ (hu_ne k), neg_add_cancel, zpow_zero]
    rw [hprod1, mul_one]
  have hιδ : ι δ = δ⁻¹ := by
    simp only [δ, map_mul, map_prod, map_zpow₀, hιz, hιu]
    rw [mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => inv_zpow (u k) (-b k)
  have hδ_log : ∀ j : Fin 6,
      ((vPlus j).mult : ℝ) * Real.log (vPlus j δ) =
        ∑ k : Fin 6, U j k * (t k - (b k : ℝ)) := by
    intro j
    have hvz_ne : vPlus j z ≠ 0 := ((vPlus j).pos_iff.mpr hz_ne).ne'
    have hvu_ne : ∀ k ∈ (Finset.univ : Finset (Fin 6)), vPlus j ((u k) ^ (-b k)) ≠ 0 := by
      intro k _
      exact ((vPlus j).pos_iff.mpr (zpow_ne_zero _ (hu_ne k))).ne'
    have hvprod_ne : (∏ k : Fin 6, vPlus j ((u k) ^ (-b k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hvu_ne
    have hlog_vδ : Real.log (vPlus j δ) =
        Real.log (vPlus j z) + ∑ k : Fin 6, (-(b k : ℝ)) * Real.log (vPlus j (u k)) := by
      simp only [δ, map_mul, map_prod]
      rw [Real.log_mul hvz_ne hvprod_ne, Real.log_prod hvu_ne]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zpow₀, Real.log_zpow, Int.cast_neg]
    have hwt : w j = ∑ k : Fin 6, U j k * t k := by
      have h := congrFun hUt j
      simpa only [Matrix.mulVec, dotProduct] using h.symm
    rw [hlog_vδ, mul_add, Finset.mul_sum]
    change w j + ∑ k : Fin 6, ((vPlus j).mult : ℝ) * (-(b k : ℝ) * Real.log (vPlus j (u k))) =
      ∑ k : Fin 6, U j k * (t k - (b k : ℝ))
    rw [hwt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [U, Matrix.of_apply, u]
    ring
  have hδ_arch :
      Real.log (∏ v : NumberField.InfinitePlace N, max (v δ) 1 ^ v.mult) ≤
        10 * ∑ k : Fin 6, absLogHeight (u k) := by
    rw [harch_l1 δ hδ_ne hιδ]
    have hstep1 : ∑ j : Fin 6, ((vPlus j).mult : ℝ) * |Real.log (vPlus j δ)| ≤
        ∑ j : Fin 6, ∑ k : Fin 6, |U j k| * |t k - (b k : ℝ)| := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hd_nn : (0 : ℝ) ≤ ((vPlus j).mult : ℝ) := Nat.cast_nonneg _
      rw [← abs_of_nonneg hd_nn, ← abs_mul, hδ_log j]
      calc |∑ k : Fin 6, U j k * (t k - (b k : ℝ))|
          ≤ ∑ k : Fin 6, |U j k * (t k - (b k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin 6, |U j k| * |t k - (b k : ℝ)| :=
            Finset.sum_congr rfl fun k _ => abs_mul _ _
    have hstep2 : ∑ j : Fin 6, ∑ k : Fin 6, |U j k| * |t k - (b k : ℝ)| ≤
        ∑ k : Fin 6, (1 / 2 : ℝ) * (∑ j : Fin 6, |U j k|) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc |U j k| * |t k - (b k : ℝ)|
          ≤ |U j k| * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (htb_bound k) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * |U j k| := by ring
    have hcol_sum : ∀ k : Fin 6, ∑ j : Fin 6, |U j k| = 20 * absLogHeight (u k) := by
      intro k
      have hp1 := h_part1 (μ k) (hμ_norm k)
      have hsum_eq : ∑ j : Fin 6, |U j k| =
          ∑ j : Fin 6, ((vPlus j).mult : ℝ) * |Real.log (vPlus j (u k))| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [U, Matrix.of_apply, u, abs_mul,
          abs_of_nonneg (a := ((vPlus j).mult : ℝ)) (Nat.cast_nonneg _)]
      rw [hsum_eq]
      change ∑ j : Fin 6, ((vPlus j).mult : ℝ) *
          |Real.log (vPlus j ((μ k : NumberField.RingOfIntegers N) : N))| =
        20 * absLogHeight ((μ k : NumberField.RingOfIntegers N) : N)
      rw [hp1]
      ring
    calc ∑ j : Fin 6, ((vPlus j).mult : ℝ) * |Real.log (vPlus j δ)|
        ≤ ∑ k : Fin 6, (1 / 2 : ℝ) * (∑ j : Fin 6, |U j k|) := hstep1.trans hstep2
      _ = ∑ k : Fin 6, (1 / 2 : ℝ) * (20 * absLogHeight (u k)) :=
          Finset.sum_congr rfl fun k _ => by rw [hcol_sum k]
      _ = 10 * ∑ k : Fin 6, absLogHeight (u k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  let a : N := ι xlam
  have ha_ne : a ≠ 0 := hιxlam_ne
  have ha_int : IsIntegral ℤ a := lam.2.map ι.toRingHom.toIntAlgHom
  have hprod_inv_int : IsIntegral ℤ (∏ k : Fin 6, (u k) ^ (-b k)) := by
    let coeUnitN : (NumberField.RingOfIntegers N)ˣ →* Nˣ :=
      Units.map (algebraMap (NumberField.RingOfIntegers N) N).toMonoidHom
    let uProd : (NumberField.RingOfIntegers N)ˣ := ∏ k : Fin 6, (μ k) ^ (-b k)
    have hcoe : ((uProd : NumberField.RingOfIntegers N) : N) = ∏ k : Fin 6, (u k) ^ (-b k) := by
      have h1 : ((uProd : NumberField.RingOfIntegers N) : N) = ((coeUnitN uProd : Nˣ) : N) := rfl
      rw [h1]
      simp only [uProd, map_prod, map_zpow]
      rw [← Units.coeHom_apply, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
      rfl
    rw [← hcoe]
    exact (uProd : NumberField.RingOfIntegers N).2
  have haδ_int : IsIntegral ℤ (a * δ) := by
    have haδ_eq : a * δ = xlam * ∏ k : Fin 6, (u k) ^ (-b k) := by
      simp only [a, δ, z]
      rw [← mul_assoc, mul_div_cancel₀ _ hιxlam_ne]
    rw [haδ_eq]
    exact lam.2.mul hprod_inv_int
  have ⟨hδ_fin_ge1, hδ_fin_log_a⟩ := h_fin_denom a δ ha_ne hδ_ne ha_int haδ_int
  have hnorm_a : Algebra.norm ℚ a = Algebra.norm ℚ xlam :=
    Algebra.norm_eq_of_algEquiv (ι.restrictScalars ℚ) xlam
  rw [hnorm_a] at hδ_fin_log_a
  have hδ_arch_ge1 : (1 : ℝ) ≤ ∏ v : NumberField.InfinitePlace N, max (v δ) 1 ^ v.mult := by
    calc (1 : ℝ) = ∏ _v : NumberField.InfinitePlace N, (1 : ℝ) := by simp
      _ ≤ ∏ v : NumberField.InfinitePlace N, max (v δ) 1 ^ v.mult :=
        Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun v _ => one_le_pow₀ (le_max_right _ _))
  have hδ_height :
      absLogHeight δ ≤
        (1 / 2 : ℝ) * (∑ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers N) : N)) +
        (1 / 20 : ℝ) * Real.log (|Algebra.norm ℚ (lam : N)| : ℝ) := by
    have hδ_lhs : absLogHeight δ =
        (Real.log (∏ v : NumberField.InfinitePlace N, max (v δ) 1 ^ v.mult) +
          Real.log (∏ᶠ w : NumberField.FinitePlace N, max (w δ) 1)) / 20 := by
      simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq,
        hdegN]
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hδ_arch_ge1).ne'
        (lt_of_lt_of_le zero_lt_one hδ_fin_ge1).ne']
      norm_num
    rw [hδ_lhs]
    dsimp only [u, xlam] at hδ_arch hδ_fin_log_a
    linarith [hδ_arch, hδ_fin_log_a]
  exact ⟨δ, b, hδ_ne, hδ_fac, hb_bound, hδ_height⟩

end SingmastersConjecture
