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
public import SingmastersConjecture.FourFive.Baker.Hecke.Defs
@[expose] public section
namespace SingmastersConjecture
section
open MeasureTheory Real Finset
open ENNReal (ofReal ofReal_mul ofReal_ne_top ofReal_natCast)
local notation "O" => ofReal
open NumberField (InfinitePlace)
open NumberField.InfinitePlace (card_eq_nrRealPlaces_add_nrComplexPlaces mult_isReal
  mult_isComplex prod_eq_prod_mul_prod sum_mult_eq)
open NumberField.RingOfIntegers (coe_eq_algebraMap)
open NumberField.Units (exist_unique_eq_mul_prod mem_torsion)
open MeasurableEquiv (piCongrLeft piFinSuccAbove coe_piCongrLeft piFinSuccAbove_symm_apply)
open ContinuousLinearMap (proj)
open Matrix (diagonal of mul_apply diagonal_mul of_apply submatrix_apply det_succ_row_zero
 det_transpose reindex_apply mulVec_diagonal mulVec_mulVec mul_nonsing_inv one_mulVec)
theorem ideal_class_unit_orbit_unfolding (N : Type) [Field N] [NumberField N]
    (hplaces : 2 ≤ NumberField.InfinitePlace.nrRealPlaces N +
      NumberField.InfinitePlace.nrComplexPlaces N)
    (s : ℝ) (hs : 0 < s)
    (a : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)))
    (α : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
        ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹} → NumberField.RingOfIntegers N)
    (hα : ∀ I, (a : Ideal (NumberField.RingOfIntegers N)) *
        (I.1 : Ideal (NumberField.RingOfIntegers N)) = Ideal.span {α I}) :
    ENNReal.ofReal (NumberField.Units.torsionOrder N : ℝ) *
      ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
          ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
        heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N) =
    ENNReal.ofReal
      (((Module.finrank ℚ N : ℝ) * (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
        NumberField.Units.regulator N) / 2) *
      ∫⁻ t : ℝ,
        (∫⁻ z' in Set.univ.pi (fun _ : Fin (NumberField.Units.rank N) => Set.Ico (0 : ℝ) 1),
          ∑' β : {x : NumberField.RingOfIntegers N //
              x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2))) *
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ N : ℝ) * s * t / 2)) :=
by
 classical
 have _ := hs; set D := Module.finrank ℚ N; set r₁ := InfinitePlace.nrRealPlaces N
 set r₂ := InfinitePlace.nrComplexPlaces N; set r := NumberField.Units.rank N
 set R := NumberField.Units.regulator N; set wN := NumberField.Units.torsionOrder N
 let R_N := NumberField.RingOfIntegers N; let Q := heckeCube r; let η := heckeUnitParam N
 let IP := InfinitePlace N; let fs := NumberField.Units.fundSystem N
 let tor := NumberField.Units.torsion N; let fsN (j : Fin r) : N := fs j
 let exs (t : ℝ) := O (exp ((D : ℝ) * s * t / 2))
 obtain ⟨p⟩ : Nonempty (Fin (r + 1) ≃ InfinitePlace N) := ⟨(Fintype.equivFinOfCardEq <| by
  have := card_eq_nrRealPlaces_add_nrComplexPlaces N; have hr : r = Fintype.card (InfinitePlace N) -
    1 := rfl; omega).symm⟩
 let M_L := of fun i : Fin (r + 1) => Fin.cases (1 : ℝ) fun j : Fin r => 2 * log (p i (fsN j))
 have hML_det : |M_L.det| = ((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2 := by
  have hr : r + 1 = r₁ + r₂ := by
   dsimp [r, r₁, r₂]; rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]; omega
  have hpow2 : (2 : ℝ) * 2 ^ r = 2 ^ r₁ * 2 ^ r₂ := by rw [← pow_succ', hr, pow_add]
  let Dm := diagonal fun i : Fin (r + 1) => ((p i).mult : ℝ); have hD : Dm.det = 2 ^ r₂ := by
   rw [Matrix.det_diagonal, Equiv.prod_comp p fun w : IP => (w.mult : ℝ), prod_eq_prod_mul_prod]
   simp [mult_isReal, mult_isComplex, r₂]
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := of fun i k => if i = 0 ∨ i = k then 1 else 0
  have hU : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular fun i k hki => (by
    have h0 : i ≠ 0 := fun h => not_lt_of_ge (Fin.zero_le k) (h ▸ hki)
    simp [U, h0, ne_of_gt (show k < i from hki)])]; simp [U]
  let A := U * (Dm * M_L); have hA00 : A 0 0 = D := by
   dsimp [A, Dm]; rw [mul_apply]; simp only [diagonal_mul, U, of_apply, true_or, ite_true, one_mul,
    M_L, Fin.cases_zero, mul_one, Equiv.sum_comp p fun w : IP => (w.mult : ℝ)]
   exact_mod_cast sum_mult_eq (K := N)
  have hA0s (j : Fin r) : A 0 j.succ = 0 := by
   have hl := NumberField.Units.sum_mult_mul_log (K := N) (fs j)
   simp only [← coe_eq_algebraMap] at hl; dsimp [A, Dm]; rw [mul_apply]; simp only [diagonal_mul, U,
    of_apply, true_or, ite_true, one_mul, M_L, Fin.cases_succ]; simp_rw [mul_left_comm _ (2 : ℝ)]
   rw [← mul_sum, Equiv.sum_comp p fun w : IP => (w.mult : ℝ) * log (w _), hl, mul_zero]
  let B : Matrix (Fin r) (Fin r) ℝ := of fun a b => ((p a.succ).mult : ℝ) * log (p a.succ (fsN b))
  have hsub : A.submatrix Fin.succ Fin.succ = (2 : ℝ) • B := by
   ext a b; dsimp only [A, Dm]; rw [submatrix_apply, mul_apply]; simp only [diagonal_mul, U,
    of_apply, Fin.succ_ne_zero, false_or, M_L, Fin.cases_succ, Matrix.smul_apply, smul_eq_mul, B]
   rw [sum_eq_single a.succ (fun m _ hm => by simp [hm.symm]) (by simp)]; simp; ring
  have hAd : A.det = (D : ℝ) * 2 ^ r * B.det := by
   rw [det_succ_row_zero A, Fin.sum_univ_succ]; simp [hA0s, hsub, hA00]; ring
  let e : {w : IP // w ≠ p 0} ≃ Fin r := ⟨fun w => (p.symm w.1).pred fun h => w.2
   (by rw [← p.apply_symm_apply w.1, h]), fun j => ⟨p j.succ, fun h => Fin.succ_ne_zero j
   (p.injective h)⟩, fun _ => Subtype.ext (by simp), fun _ => by simp⟩
  have hB : |B.det| = R := by
   dsimp [R]; rw [NumberField.Units.regulator_eq_det N (p 0) e, ← Matrix.det_reindex_self e,
    ← det_transpose B]; congr 2; ext a b; simp [reindex_apply, B, fs, fsN, ← coe_eq_algebraMap]; rfl
  have h1 := congrArg abs ((show A.det = 2 ^ r₂ * M_L.det by simp [A, hU, hD]).symm.trans hAd)
  rw [abs_mul, abs_pow, abs_two, abs_mul, abs_mul, (abs_of_nonneg (Nat.cast_nonneg D) :
    |(D : ℝ)| = _), abs_pow, abs_two, hB] at h1; linarith [mul_left_cancel₀ (pow_ne_zero r₂
    two_ne_zero) (show (2 : ℝ) ^ r₂ * (2 * |M_L.det|) = (2 : ℝ) ^ r₂ * ((D : ℝ) * 2 ^ r₁ * R)
    by linear_combination 2 * h1 + (D : ℝ) * R * hpow2)]
 have hexp (G : (Fin (r + 1) → ℝ) → ENNReal) : ∫⁻ y in Set.univ.pi (fun _ : Fin (r + 1) =>
   Set.Ioi (0 : ℝ)), G y = O |M_L.det| * ∫⁻ v, O (∏ i, exp (M_L.mulVec v i)) *
   G (fun i => exp (M_L.mulVec v i)) := by
  let f (v : Fin (r + 1) → ℝ) (i : Fin (r + 1)) := exp (M_L.mulVec v i)
  let L := M_L.toLin'.toContinuousLinearMap
  have hdu : IsUnit M_L.det := isUnit_iff_ne_zero.2 <| abs_pos.1 (by
    have := NumberField.Units.regulator_pos N
    have : 0 < (D : ℝ) := Nat.cast_pos.2 Module.finrank_pos; rw [hML_det]; positivity)
  let f' (v : Fin (r + 1) → ℝ) := ((diagonal (f v)).toLin'.toContinuousLinearMap).comp L
  have hfd : ∀ v ∈ (Set.univ : Set (Fin (r + 1) → ℝ)), HasFDerivWithinAt f (f' v) Set.univ v := by
   intro v _; refine HasFDerivAt.hasFDerivWithinAt ?_
   rw [show f' v = ContinuousLinearMap.pi fun i => f v i • ((proj i).comp L) from by
     ext h i; simp [f', L, mulVec_diagonal],
    hasFDerivAt_pi]; intro i; let Li := (proj (R := ℝ) i).comp L
   simpa only [Function.comp_def, show ∀ x, Li x = M_L.mulVec x i from fun x => by simp [Li, L],
    f] using (hasDerivAt_exp (Li v)).comp_hasFDerivAt v Li.hasFDerivAt
  have hfi : Set.InjOn f Set.univ := fun _ _ _ _ hfv => Matrix.mulVec_injective_of_isUnit
   ((Matrix.isUnit_iff_isUnit_det M_L).2 hdu) (funext fun i => exp_injective (congrFun hfv i))
  have him : f '' Set.univ = Set.univ.pi (fun _ => Set.Ioi 0) := by
   ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_pi, true_implies, Set.mem_Ioi]
   refine ⟨fun ⟨v, hv⟩ i => hv ▸ exp_pos _, fun hy => ?_⟩; let u (i) := log (y i)
   exact ⟨M_L⁻¹.mulVec u, funext fun i => (by
     simpa [f, show M_L.mulVec (M_L⁻¹.mulVec u) = u from (by
       rw [mulVec_mulVec, mul_nonsing_inv M_L hdu, one_mulVec]), u] using exp_log (hy i))⟩
  have hdet (v) : O |(f' v).det| = O |M_L.det| * O (∏ i, f v i) := by
   rw [show (f' v).det = (∏ i, f v i) * M_L.det from (by
     rw [show (f' v).det = LinearMap.det ((diagonal (f v)).toLin'.comp M_L.toLin') from congrArg
       LinearMap.det (by ext h i; simp [f', L]), LinearMap.det_comp, LinearMap.det_toLin',
      LinearMap.det_toLin', Matrix.det_diagonal]), abs_mul,
    abs_of_nonneg (prod_nonneg fun _ _ => (exp_pos _).le), mul_comm, ofReal_mul (abs_nonneg _)]
  rw [← setLIntegral_univ (μ := volume), ← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume MeasurableSet.univ hfd hfi G]
  simp_rw [hdet, mul_assoc]; exact lintegral_const_mul' _ _ ofReal_ne_top
 let ℐa := {I : nonZeroDivisors (Ideal R_N) // ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹}
 let αN (I : ℐa) : N := α I; let ε (ζk : tor × (Fin r → ℤ)) : R_Nˣ := ζk.1.1 * ∏ j, (fs j) ^ ζk.2 j
 have hα0 (I : ℐa) : α I ≠ 0 := fun h0 => by
  have := nonZeroDivisors.ne_zero (a * I.1).2; simp [hα I, h0] at this
 let Φ : ℐa × (tor × (Fin r → ℤ)) ≃ {x : R_N // x ∈ (a : Ideal R_N) ∧ x ≠ 0} := Equiv.ofBijective
  (fun q => ⟨((ε q.2 : R_Nˣ) : R_N) * α q.1, ⟨Ideal.mul_mem_left _ _
    ((Ideal.span_singleton_le_iff_mem _).1 (hα q.1 ▸ Ideal.mul_le_left)),
   mul_ne_zero (Units.ne_zero _) (hα0 q.1)⟩⟩) ⟨by
   rintro ⟨I₁, ζk₁⟩ ⟨I₂, ζk₂⟩ hq; have hv : ((ε ζk₁ : R_Nˣ) : R_N) * α I₁ = ((ε ζk₂ : R_Nˣ) : R_N)
    * α I₂ := congrArg Subtype.val hq; have hI : I₁ = I₂ := Subtype.ext <| Subtype.ext <|
    mul_left_cancel₀ (nonZeroDivisors.ne_zero a.2) (by
     rw [hα I₁, hα I₂, Ideal.span_singleton_eq_span_singleton]; exact ⟨ε ζk₁ * (ε ζk₂)⁻¹, by
      rw [Units.val_mul, ← mul_assoc, mul_comm (α I₁), hv, mul_assoc, mul_comm (α I₂), ← mul_assoc,
       ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩)
   subst hI; rw [(exist_unique_eq_mul_prod N (ε ζk₁)).unique rfl (Units.ext (mul_right_cancel₀
    (hα0 I₁) hv))], by
   rintro ⟨x, hxa, hx0⟩; rcases Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hxa) with
    ⟨J, hJ⟩; let J₀ : nonZeroDivisors (Ideal R_N) := ⟨J, mem_nonZeroDivisors_iff_ne_zero.2 fun h0
    => hx0 (by simpa [h0, Ideal.zero_eq_bot] using hJ)⟩; let I : ℐa := ⟨J₀,
    eq_inv_of_mul_eq_one_right (by
     rw [← map_mul, ClassGroup.mk0_eq_one_iff]; exact ⟨⟨x, by simpa [J₀] using hJ.symm⟩⟩)⟩
   rcases Ideal.span_singleton_eq_span_singleton.1 ((hα I).symm.trans hJ.symm) with ⟨u, hu⟩
   rcases (exist_unique_eq_mul_prod N u).exists with ⟨ζk, hζk⟩; exact ⟨(I, ζk), Subtype.ext <| (by
     change ((ε ζk : R_Nˣ) : R_N) * α I = x; rw [show ε ζk = u from hζk.symm, mul_comm]; exact hu)⟩⟩
 have : Countable N := Countable.of_equiv (Fin D → ℚ) (Module.finBasis ℚ N).equivFun.symm.toEquiv
 have : Countable ℐa := Function.Injective.countable (f := fun I : ℐa => ((Φ (I, (1, 0))).1 : N))
  fun _ _ h => congrArg Prod.fst <| Φ.injective <| Subtype.ext <| Subtype.ext h
 let fk (k : Fin r → ℤ) (j : Fin r) : ℝ := k j
 let ΦN (q : ℐa × (tor × (Fin r → ℤ))) : N := ((Φ q).1 : R_N)
 let E (γ : N) (t : ℝ) (z' : Fin r → ℝ) := O (exp (-π * ∑ w : IP, (w.mult : ℝ) * η t z' w *
  (w γ) ^ 2)); have hEc (γ) : Continuous fun q : ℝ × (Fin r → ℝ) => E γ q.1 q.2 :=
  ENNReal.continuous_ofReal.comp (by dsimp [η, heckeUnitParam]; fun_prop)
 have hEk (γ) (k : Fin r → ℤ) : Measurable (fun q : ℝ × (Fin r → ℝ) => E γ q.1 (q.2 + fk k)) :=
  ((hEc γ).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).measurable
 have hsm (γ) : Measurable (fun q : ℝ × (Fin r → ℝ) => ∑' k, E γ q.1 (q.2 + fk k)) := .tsum (hEk γ)
 have hjac (t) (z') : (∏ w : IP, η t z' w) * (∏ w : IP, (η t z' w) ^ ((w.mult : ℝ) * s / 2 - 1)) =
   exp ((D : ℝ) * s * t / 2) := by
  rw [← prod_mul_distrib, prod_congr rfl fun w _ => show η t z' w * (η t z' w) ^ ((w.mult : ℝ) * s
    / 2 - 1) = (η t z' w) ^ ((w.mult : ℝ) * (s / 2)) from (by
    nth_rw 1 [← rpow_one (η t z' w)]
    rw [← rpow_add (by dsimp [η, heckeUnitParam]; exact exp_pos _)]; congr 1; ring),
   heckeUnitParam_prod_rpow N (s / 2) t z']; congr 1; ring
 have hshift (I) (ζ : tor) (k) (t) (z') : E (αN I) t (z' + fk k) = E (ΦN (I, (ζ, k))) t z' := by
  simp only [E]; congr 2; congr 1; refine sum_congr rfl fun w _ => ?_; rw [mul_assoc, mul_assoc]
  congr 1; let ψ : R_Nˣ →* N := (algebraMap R_N N).toMonoidHom.comp (Units.coeHom R_N)
  have hwΦ : w (ΦN (I, (ζ, k))) ^ 2 = (∏ j, (w (ψ (fs j)) ^ (k j)) ^ 2) * (w (αN I)) ^ 2 := by
   rw [show ΦN (I, (ζ, k)) = ψ ζ.1 * (∏ j, (ψ (fs j)) ^ (k j)) * αN I by
     change (((ζ.1 * ∏ j, (fs j) ^ (k j) : R_Nˣ) : R_N) * α I : N) = _; rw [coe_eq_algebraMap]
     change ψ (ζ.1 * ∏ j, (fs j) ^ (k j)) * _ = _; rw [map_mul, map_prod]; congr 1; congr 1
     exact prod_congr rfl fun j _ => map_zpow ψ _ _, map_mul, map_mul,
    (show w (ψ ζ.1) = 1 from (mem_torsion N).1 ζ.2 w), one_mul, map_prod, mul_pow, prod_pow]
   simp_rw [map_zpow₀ w]
  have hps : η t (z' + fk k) w = η t z' w * ∏ j, (w (ψ (fs j)) ^ (k j)) ^ 2 := by
   simp only [η, heckeUnitParam, Pi.add_apply, fk]
   rw [show t + 2 * ∑ j, (z' j + (k j : ℝ)) * log (w (fsN j)) = (t + 2 * ∑ j, z' j * log (w
     (fsN j))) + ∑ j, 2 * ((k j : ℝ) * log (w (fsN j))) from (by
      simp_rw [add_mul, sum_add_distrib, mul_add, mul_sum]; ring), exp_add, exp_sum]; congr 1
   refine prod_congr rfl fun j _ => ?_; rw [show ψ (fs j) = fsN j from (coe_eq_algebraMap _
    ).symm, show (2 : ℝ) * ((k j : ℝ) * log (w (fsN j))) = log (w (fsN j)) * (k j : ℝ) + log (w
     (fsN j)) * (k j : ℝ) by ring, exp_add, ← sq, ← rpow_def_of_pos (show 0 < w (fsN j) from
     InfinitePlace.pos_iff.2 fun h0 => Units.ne_zero _ (Subtype.ext h0)), rpow_intCast]
  rw [hps, hwΦ]; ring
 have hmellin (γ : N) : heckeMellinIntegral N s γ = O |M_L.det| * ∫⁻ t : ℝ, (∫⁻ z' in Q, ∑' k :
   Fin r → ℤ, E γ t (z' + fk k)) * exs t := by
  let eP := piCongrLeft (fun _ : IP => ℝ) p; let H (y : IP → ℝ) := O (exp (-π * ∑ w, (w.mult : ℝ) *
   y w * (w γ) ^ 2) * ∏ w, (y w) ^ ((w.mult : ℝ) * s / 2 - 1))
  have hpre : eP ⁻¹' Set.univ.pi (fun _ => Set.Ioi 0) = Set.univ.pi (fun _ => Set.Ioi 0) := by
   ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi, eP,
    coe_piCongrLeft]; exact ⟨fun h i => by simpa [Equiv.piCongrLeft_apply_apply] using h (p i),
    fun h w => by rw [← p.apply_symm_apply w, Equiv.piCongrLeft_apply_apply]; exact h (p.symm w)⟩
  rw [show heckeMellinIntegral N s γ = ∫⁻ y in Set.univ.pi (fun _ => Set.Ioi 0), H (eP y) by
    change ∫⁻ y in Set.univ.pi (fun _ => Set.Ioi 0), H y = _; rw [← hpre]
    exact ((volume_measurePreserving_piCongrLeft _ p).setLIntegral_comp_preimage_emb
     eP.measurableEmbedding H _).symm, hexp]; congr 1
  let esp := (piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm.lintegral_comp_emb
   esp.measurableEmbedding]; let exq (q : ℝ × (Fin r → ℝ)) (i : Fin (r + 1)) := exp (M_L.mulVec
   (esp q) i); have hmv (t) (z') (i) : exq (t, z') i = η t z' (p i) := by
   dsimp [exq, η]; rw [heckeUnitParam]; refine congrArg exp ?_; simp only [Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, M_L, of_apply, Fin.cases_zero, Fin.cases_succ, one_mul, mul_sum,
    show esp (t, z') 0 = t by simp [esp, piFinSuccAbove_symm_apply], show ∀ j, esp (t, z') j.succ =
    z' j by intro j; simp [esp, piFinSuccAbove_symm_apply]]
   exact congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => by ring)
  have hint_eq (q) : O (∏ i, exq q i) * H (eP (exq q)) = E γ q.1 q.2 * exs q.1 := by
   rcases q with ⟨t, z'⟩; simp only [H, E, exs]; rw [← ofReal_mul (prod_nonneg fun _ _ =>
    (exp_pos _).le), ← ofReal_mul (exp_pos _).le]
   have hePv (i) : eP (exq (t, z')) (p i) = η t z' (p i) := by
    simp only [eP, coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, hmv]
   rw [show ∑ w : IP, (w.mult : ℝ) * eP (exq (t, z')) w * (w γ) ^ 2 = ∑ w, (w.mult : ℝ) * η t z' w
     * (w γ) ^ 2 from (by
       rw [← Equiv.sum_comp p, ← Equiv.sum_comp p]; exact sum_congr rfl fun i _ => by rw [hePv]),
    mul_left_comm, show (∏ i, exq (t, z') i) * (∏ w, (eP (exq (t, z')) w) ^
     ((w.mult : ℝ) * s / 2 - 1)) = exp ((D : ℝ) * s * t / 2) by
     rw [← hjac t z']; congr 1
     · rw [← Equiv.prod_comp p]; exact prod_congr rfl fun i _ => hmv t z' i
     · rw [← Equiv.prod_comp p, ← Equiv.prod_comp p]; exact prod_congr rfl fun i _ => by rw [hePv]]
  rw [lintegral_congr hint_eq, show (volume : Measure (ℝ × (Fin r → ℝ))) = volume.prod volume from
    rfl, lintegral_prod (fun q => E γ q.1 q.2 * exs q.1) (((hEc γ).measurable.mul
     (by fun_prop)).aemeasurable)]
  refine lintegral_congr fun t => ?_; dsimp [exs]; rw [lintegral_mul_const' _ (fun z' => E γ t z')
    ofReal_ne_top]; refine congrArg (· * _) ?_; rw [lintegral_heckeCube_tiling r]
  exact (lintegral_tsum fun k => ((hEk γ k).comp (measurable_const.prodMk
    measurable_id)).aemeasurable).symm
 change O (wN : ℝ) * (∑' I : ℐa, heckeMellinIntegral N s (αN I)) = _; simp_rw [hmellin]
 rw [ENNReal.tsum_mul_left, mul_left_comm, hML_det]; refine congrArg (O (((D : ℝ) * (2 : ℝ) ^ r₁ *
  R) / 2) * ·) ?_; rw [← lintegral_tsum (f := fun I t => (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
   E (αN I) t (z' + fk k)) * exs t) fun I => (((hsm _).lintegral_prod_right' (ν :=
   volume.restrict Q)).mul (by fun_prop)).aemeasurable, ← lintegral_const_mul' (O (wN : ℝ)) _
  ofReal_ne_top]; refine lintegral_congr fun t => ?_; rw [ENNReal.tsum_mul_right, ← mul_assoc]
 refine congrArg (· * exs t) ?_; rw [← lintegral_tsum (f := fun I z' => ∑' k : Fin r → ℤ,
   E (αN I) t (z' + fk k)) fun I => ((hsm (αN I)).comp (measurable_const.prodMk
   measurable_id)).aemeasurable, ← lintegral_const_mul' (O (wN : ℝ)) _ ofReal_ne_top]
 refine lintegral_congr fun z' => ?_; have htors (I : ℐa) : O (wN : ℝ) * ∑' k : Fin r → ℤ,
   E (αN I) t (z' + fk k) = ∑' ζ : tor, ∑' k : Fin r → ℤ, E (ΦN (I, (ζ, k))) t z' := by
  let : Fintype tor := Fintype.ofFinite _; rw [ofReal_natCast, show wN = Fintype.card tor from
   Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← tsum_fintype (L :=
    SummationFilter.unconditional _)]
  exact tsum_congr fun ζ => tsum_congr fun k => hshift I ζ k t z'
 rw [← ENNReal.tsum_mul_left, tsum_congr htors, tsum_congr fun I => (ENNReal.tsum_prod' (f := fun
   ζk => E (ΦN (I, ζk)) t z')).symm, ← ENNReal.tsum_prod' (f := fun q => E (ΦN q) t z')]
 exact Equiv.tsum_eq Φ (fun β => E ((β.1 : R_N) : N) t z')
end
end SingmastersConjecture
