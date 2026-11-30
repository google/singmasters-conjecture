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
-- Ported proof from LEMMA proof graph.
theorem mordell_weil_descent_free_rank_four {A : Type*} [AddCommGroup A]
    (P : Fin 4 → A) (h h_hat : A → ℝ) (C lam1 : ℝ)
    (hlam : 0 < lam1)
    (h_cover : ∀ x : A, ∃ (m : Fin 4 → ℤ) (y : A), x = linComb4 P m + (2 : ℤ) • y)
    (h_indep : ∀ m : Fin 4 → ℤ, (∃ y : A, linComb4 P m = (2 : ℤ) • y) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i)
    (h_fin : ∀ B : ℝ, {x : A | h x ≤ B}.Finite)
    (hhat_nonneg : ∀ x : A, 0 ≤ h_hat x)
    (hhat_zero : h_hat 0 = 0)
    (hhat_neg : ∀ x : A, h_hat (-x) = h_hat x)
    (hhat_nsmul : ∀ (n : ℕ) (x : A), h_hat (n • x) = (n : ℝ) ^ 2 * h_hat x)
    (hhat_tri : ∀ x y : A, Real.sqrt (h_hat (x + y)) ≤ Real.sqrt (h_hat x) + Real.sqrt (h_hat y))
    (hhat_lower : ∀ x : A, h x - C ≤ h_hat x)
    (h_min : ∀ x : A, x ≠ 0 → lam1 ≤ h_hat x) :
    (∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → x = 0) ∧
    Function.Injective (linComb4 P) ∧
    ∃ (e : A ≃+ (Fin 4 → ℤ)) (U : Matrix (Fin 4) (Fin 4) ℤ),
      U.det ≠ 0 ∧ ∀ m : Fin 4 → ℤ, e (linComb4 P m) = U.mulVec m :=
by
  have htors : ∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → x = 0 := by
    intro n x hn hnx
    by_contra hx
    have h1 : h_hat (n • x) = 0 := by rw [hnx, hhat_zero]
    rw [hhat_nsmul n x] at h1
    have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hxge : lam1 ≤ h_hat x := h_min x hx
    nlinarith
  have : IsAddTorsionFree A :=
    { nsmul_right_injective := fun n hn x y hxy => by
        dsimp only at hxy
        have hsub : n • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
        exact sub_eq_zero.mp (htors n (x - y) (Nat.pos_of_ne_zero hn) hsub) }
  have hinj : Function.Injective (linComb4 P) := by
    rw [injective_iff_map_eq_zero]
    have hmain : ∀ N : ℕ, ∀ m : Fin 4 → ℤ,
        (∑ i : Fin 4, (m i).natAbs) ≤ N → linComb4 P m = 0 → m = 0 := by
      intro N
      induction N with
      | zero =>
        intro m hle _
        ext i
        have hi : (m i).natAbs ≤ ∑ j : Fin 4, (m j).natAbs :=
          Finset.single_le_sum (f := fun j => (m j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h0 : (m i).natAbs = 0 := by omega
        exact Int.natAbs_eq_zero.mp h0
      | succ N ih =>
        intro m hle hm0
        by_cases hall : ∀ i : Fin 4, m i = 0
        · ext i; exact hall i
        · have hdvd2 : ∀ i : Fin 4, (2 : ℤ) ∣ m i :=
            h_indep m ⟨0, by rw [hm0, smul_zero]⟩
          let m' : Fin 4 → ℤ := fun i => m i / 2
          have hm_eq : m = (2 : ℤ) • m' := by
            ext i
            simp only [Pi.smul_apply, smul_eq_mul, m']
            exact (Int.mul_ediv_cancel' (hdvd2 i)).symm
          have h2m' : (2 : ℕ) • linComb4 P m' = 0 := by
            have h2z : (2 : ℤ) • linComb4 P m' = 0 := by
              rw [← map_zsmul, ← hm_eq, hm0]
            rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at h2z
          have hm'0 : linComb4 P m' = 0 := htors 2 (linComb4 P m') (by norm_num) h2m'
          have hsum_eq : ∑ i : Fin 4, (m i).natAbs = 2 * ∑ i : Fin 4, (m' i).natAbs := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmi : m i = 2 * m' i := (Int.mul_ediv_cancel' (hdvd2 i)).symm
            rw [hmi, Int.natAbs_mul]
            norm_num
          have hpos : 0 < ∑ i : Fin 4, (m' i).natAbs := by
            by_contra h0
            have h0' : ∑ i : Fin 4, (m' i).natAbs = 0 := by omega
            apply hall
            intro i
            have hi : (m' i).natAbs = 0 := by
              have hle_i : (m' i).natAbs ≤ ∑ j : Fin 4, (m' j).natAbs :=
                Finset.single_le_sum (f := fun j => (m' j).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hm'i : m' i = 0 := Int.natAbs_eq_zero.mp hi
            have hmi : m i = 2 * m' i := (Int.mul_ediv_cancel' (hdvd2 i)).symm
            rw [hmi, hm'i, mul_zero]
          have hm'le : ∑ i : Fin 4, (m' i).natAbs ≤ N := by omega
          have hm'eq : m' = 0 := ih m' hm'le hm'0
          rw [hm_eq, hm'eq, smul_zero]
    intro m hm0
    exact hmain (∑ i : Fin 4, (m i).natAbs) m le_rfl hm0
  have h_cover01 : ∀ x : A, ∃ (c : Fin 4 → Fin 2) (y : A),
      x = linComb4 P (fun i => ((c i : ℕ) : ℤ)) + (2 : ℤ) • y := by
    intro x
    obtain ⟨m, y, rfl⟩ := h_cover x
    let c : Fin 4 → Fin 2 := fun i => ⟨(m i % 2).toNat, by
      have h1 : 0 ≤ m i % 2 := Int.emod_nonneg (m i) (by norm_num)
      have h2 : m i % 2 < 2 := Int.emod_lt_of_pos (m i) (by norm_num)
      omega⟩
    let q : Fin 4 → ℤ := fun i => m i / 2
    refine ⟨c, linComb4 P q + y, ?_⟩
    have hm_split : m = (fun i => ((c i : ℕ) : ℤ)) + (2 : ℤ) • q := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, q]
      have h1 : 0 ≤ m i % 2 := Int.emod_nonneg (m i) (by norm_num)
      have h2 : ((m i % 2).toNat : ℤ) = m i % 2 := Int.toNat_of_nonneg h1
      rw [h2, Int.emod_add_mul_ediv]
    rw [hm_split, map_add, map_zsmul, smul_add, add_assoc]
  let rOf : (Fin 4 → Fin 2) → A := fun c => linComb4 P (fun i => ((c i : ℕ) : ℤ))
  have hU_ne : (Finset.univ : Finset (Fin 4 → Fin 2)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  let M0 : ℝ := Finset.univ.sup' hU_ne (fun c => Real.sqrt (h_hat (rOf c)))
  have hM0_ge : ∀ c : Fin 4 → Fin 2, Real.sqrt (h_hat (rOf c)) ≤ M0 := fun c =>
    Finset.le_sup' (fun c => Real.sqrt (h_hat (rOf c))) (Finset.mem_univ c)
  have hM0_nonneg : 0 ≤ M0 :=
    le_trans (Real.sqrt_nonneg _) (hM0_ge (fun _ => 0))
  let S_set : Set A := Set.range rOf ∪ {z : A | h z ≤ (M0 + 1) ^ 2 + C}
  have hS_fin : S_set.Finite := (Set.finite_range rOf).union (h_fin ((M0 + 1) ^ 2 + C))
  have hspan_descent : ∀ n : ℕ, ∀ x : A,
      Real.sqrt (h_hat x) - M0 ≤ (2 : ℝ) ^ n → x ∈ Submodule.span ℤ S_set := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hsq1 : Real.sqrt (h_hat x) ≤ M0 + 1 := by
        have h20 : (2 : ℝ) ^ (0 : ℕ) = 1 := by norm_num
        linarith
      have hhhat : h_hat x ≤ (M0 + 1) ^ 2 := by
        have h1 : Real.sqrt (h_hat x) ^ 2 ≤ (M0 + 1) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq1 2
        rwa [Real.sq_sqrt (hhat_nonneg x)] at h1
      have hhx : h x ≤ (M0 + 1) ^ 2 + C := by linarith [hhat_lower x]
      exact Submodule.subset_span (Or.inr hhx)
    | succ n ih =>
      intro x hx
      obtain ⟨c, y, hxy⟩ := h_cover01 x
      have h2y_eq : (2 : ℕ) • y = x + (-rOf c) := by
        have h1 : (2 : ℤ) • y = x + (-rOf c) := by
          change (2 : ℤ) • y = x + (-linComb4 P (fun i => ((c i : ℕ) : ℤ)))
          rw [hxy]
          abel
        rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at h1
      have h2y_sqrt : 2 * Real.sqrt (h_hat y) = Real.sqrt (h_hat ((2 : ℕ) • y)) := by
        rw [hhat_nsmul 2 y]
        have h24 : ((2 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ 2 := by norm_num
        rw [h24, Real.sqrt_mul (sq_nonneg (2 : ℝ)), Real.sqrt_sq (by norm_num)]
      have htri : 2 * Real.sqrt (h_hat y) ≤ Real.sqrt (h_hat x) + M0 := by
        calc 2 * Real.sqrt (h_hat y)
            = Real.sqrt (h_hat (x + (-rOf c))) := by rw [h2y_sqrt, h2y_eq]
          _ ≤ Real.sqrt (h_hat x) + Real.sqrt (h_hat (-rOf c)) := hhat_tri x (-rOf c)
          _ = Real.sqrt (h_hat x) + Real.sqrt (h_hat (rOf c)) := by rw [hhat_neg]
          _ ≤ Real.sqrt (h_hat x) + M0 := by linarith [hM0_ge c]
      have hy_bound : Real.sqrt (h_hat y) - M0 ≤ (2 : ℝ) ^ n := by
        rw [pow_succ] at hx
        linarith
      have hy_mem : y ∈ Submodule.span ℤ S_set := ih y hy_bound
      have hr_mem : rOf c ∈ Submodule.span ℤ S_set :=
        Submodule.subset_span (Or.inl ⟨c, rfl⟩)
      rw [hxy]
      exact Submodule.add_mem _ hr_mem (Submodule.smul_mem _ (2 : ℤ) hy_mem)
  have hspan_top : Submodule.span ℤ S_set = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (h_hat x) - M0)
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast hnat.le
    exact hspan_descent n x (le_trans hn.le hpow)
  have : Module.Finite ℤ A :=
    Module.Finite.of_fg_top ⟨hS_fin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hspan_top⟩
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ A
  let : Fintype ι := Fintype.ofFinite ι
  let r : ℕ := Fintype.card ι
  let eqv : ι ≃ Fin r := Fintype.equivFin ι
  let b := Module.Free.chooseBasis ℤ A
  let e_r : A ≃+ (Fin r → ℤ) :=
    { toFun := fun x i => b.repr x (eqv.symm i)
      invFun := fun v => b.repr.symm (Finsupp.equivFunOnFinite.symm (fun j => v (eqv j)))
      left_inv := fun x => by
        dsimp only
        have h1 : Finsupp.equivFunOnFinite.symm (fun j => b.repr x (eqv.symm (eqv j))) =
            b.repr x := by
          ext j
          change b.repr x (eqv.symm (eqv j)) = b.repr x j
          rw [Equiv.symm_apply_apply]
        rw [h1, LinearEquiv.symm_apply_apply]
      right_inv := fun v => by
        dsimp only
        ext i
        rw [LinearEquiv.apply_symm_apply]
        change v (eqv (eqv.symm i)) = v i
        rw [Equiv.apply_symm_apply]
      map_add' := fun x y => by
        ext i
        simp only [map_add, Finsupp.add_apply, Pi.add_apply] }
  let dbl : A →+ A :=
    { toFun := fun y => (2 : ℤ) • y
      map_zero' := smul_zero _
      map_add' := fun a b => smul_add _ a b }
  let TwoA : AddSubgroup A := dbl.range
  let ψ₁ : A →+ (Fin r → ZMod 2) :=
    { toFun := fun x i => ((e_r x i : ℤ) : ZMod 2)
      map_zero' := by
        ext i
        simp only [map_zero, Pi.zero_apply, Int.cast_zero]
      map_add' := fun x y => by
        ext i
        simp only [map_add, Pi.add_apply, Int.cast_add] }
  have hψ₁_surj : Function.Surjective ψ₁ := by
    intro v
    refine ⟨e_r.symm (fun i => ((v i).val : ℤ)), ?_⟩
    ext i
    simp only [ψ₁, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e_r.apply_symm_apply, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hψ₁_ker : ψ₁.ker = TwoA := by
    ext x
    simp only [AddMonoidHom.mem_ker, TwoA, AddMonoidHom.mem_range, dbl, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ψ₁, funext_iff, Pi.zero_apply]
    constructor
    · intro hx
      have hdvd : ∀ i : Fin r, (2 : ℤ) ∣ e_r x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (e_r x i) 2).mp (hx i)
      refine ⟨e_r.symm (fun i => e_r x i / 2), ?_⟩
      apply e_r.injective
      rw [map_zsmul, e_r.apply_symm_apply]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel' (hdvd i)
    · rintro ⟨y, rfl⟩ i
      rw [map_zsmul]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
  let eq1 : (A ⧸ TwoA) ≃ (Fin r → ZMod 2) :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ₁_ker.symm).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ₁ hψ₁_surj).toEquiv
  let f : (Fin 4 → Fin 2) → (A ⧸ TwoA) :=
    fun c => QuotientAddGroup.mk (linComb4 P (fun i => ((c i : ℕ) : ℤ)))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ hfc
      have hmem : -linComb4 P (fun i => ((c₁ i : ℕ) : ℤ)) +
          linComb4 P (fun i => ((c₂ i : ℕ) : ℤ)) ∈ TwoA :=
        (QuotientAddGroup.eq).mp hfc
      rcases hmem with ⟨y, hy⟩
      have hcomb : linComb4 P (fun i => ((c₂ i : ℕ) : ℤ) - ((c₁ i : ℕ) : ℤ)) = (2 : ℤ) • y := by
        have hsub : (fun i => ((c₂ i : ℕ) : ℤ) - ((c₁ i : ℕ) : ℤ)) =
            (fun i => ((c₂ i : ℕ) : ℤ)) - (fun i => ((c₁ i : ℕ) : ℤ)) := rfl
        rw [hsub, map_sub]
        change (2 : ℤ) • y = -linComb4 P (fun i => ((c₁ i : ℕ) : ℤ)) +
          linComb4 P (fun i => ((c₂ i : ℕ) : ℤ)) at hy
        rw [sub_eq_neg_add]
        exact hy.symm
      have hdvd := h_indep _ ⟨y, hcomb⟩
      ext i
      have hi := hdvd i
      have h1 : (c₁ i : ℕ) < 2 := (c₁ i).isLt
      have h2 : (c₂ i : ℕ) < 2 := (c₂ i).isLt
      rcases hi with ⟨k, hk⟩
      omega
    · intro q
      rcases QuotientAddGroup.mk_surjective q with ⟨x, rfl⟩
      obtain ⟨c, y, hxy⟩ := h_cover01 x
      refine ⟨c, ?_⟩
      change (QuotientAddGroup.mk (linComb4 P (fun i => ((c i : ℕ) : ℤ))) : A ⧸ TwoA) =
        QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      refine ⟨y, ?_⟩
      change (2 : ℤ) • y = -linComb4 P (fun i => ((c i : ℕ) : ℤ)) + x
      rw [hxy]
      abel
  let eq2 : (Fin 4 → Fin 2) ≃ (Fin r → ZMod 2) := (Equiv.ofBijective f hf_bij).trans eq1
  have hr4 : r = 4 := by
    have hcard := Fintype.card_congr eq2
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      ZMod.card] at hcard
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard).symm
  let eqv4 : Fin 4 ≃ Fin r := finCongr hr4.symm
  let e : A ≃+ (Fin 4 → ℤ) :=
    { toFun := fun x i => e_r x (eqv4 i)
      invFun := fun v => e_r.symm (fun j => v (eqv4.symm j))
      left_inv := fun x => by
        dsimp only
        have h1 : (fun j => e_r x (eqv4 (eqv4.symm j))) = e_r x := by
          ext j
          rw [Equiv.apply_symm_apply]
        rw [h1, e_r.symm_apply_apply]
      right_inv := fun v => by
        ext i
        simp only [e_r.apply_symm_apply, Equiv.symm_apply_apply]
      map_add' := fun x y => by
        ext i
        simp only [map_add, Pi.add_apply] }
  let U : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => e (P j) i
  have hU_eq : ∀ m : Fin 4 → ℤ, e (linComb4 P m) = U.mulVec m := by
    intro m
    ext i
    simp only [linComb4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, Finset.sum_apply,
      map_zsmul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, U, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hU_det : U.det ≠ 0 := by
    let U2 : Matrix (Fin 4) (Fin 4) (ZMod 2) := U.map (Int.castRingHom (ZMod 2))
    have hU2_inj : Function.Injective (Matrix.toLin' U2) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let m : Fin 4 → ℤ := fun j => ((c j).val : ℤ)
      have hm_even : ∀ i : Fin 4, (2 : ℤ) ∣ e (linComb4 P m) i := by
        intro i
        rw [hU_eq m]
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd (U.mulVec m i) 2).mp
        have hci : (Matrix.toLin' U2 c) i = 0 := congrFun hc i
        rw [← hci]
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, U2, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, m]
        rfl
      have h2y : ∃ y : A, linComb4 P m = (2 : ℤ) • y := by
        refine ⟨e.symm (fun i => e (linComb4 P m) i / 2), ?_⟩
        apply e.injective
        rw [map_zsmul, e.apply_symm_apply]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (hm_even i)).symm
      have hdvd := h_indep m h2y
      ext j
      have h0 : ((m j : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (m j) 2).mpr (hdvd j)
      simpa only [m, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.zero_apply] using h0
    have hU2_bij : Function.Bijective (Matrix.toLin' U2) :=
      Finite.injective_iff_bijective.mp hU2_inj
    let e2 : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      LinearEquiv.ofBijective (Matrix.toLin' U2) hU2_bij
    let V2 : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.toLin'.symm e2.symm.toLinearMap
    have hUV : U2 * V2 = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have h1 : Matrix.toLin' (U2 * V2) v = Matrix.toLin' U2 (Matrix.toLin' V2 v) := by
        rw [Matrix.toLin'_mul]; rfl
      have h2 : Matrix.toLin' V2 = e2.symm.toLinearMap :=
        Matrix.toLin'.apply_symm_apply e2.symm.toLinearMap
      rw [h1, h2]
      change e2 (e2.symm v) = Matrix.toLin' 1 v
      rw [e2.apply_symm_apply, Matrix.toLin'_one, LinearMap.id_apply]
    have hdet2_ne : U2.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hUV
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hmap_det : U2.det = ((U.det : ℤ) : ZMod 2) := by
      change ((Int.castRingHom (ZMod 2)).mapMatrix U).det = Int.castRingHom (ZMod 2) U.det
      exact (RingHom.map_det (Int.castRingHom (ZMod 2)) U).symm
    intro h0
    rw [h0, Int.cast_zero] at hmap_det
    exact hdet2_ne hmap_det
  exact ⟨htors, hinj, e, U, hU_det, hU_eq⟩

end SingmastersConjecture
