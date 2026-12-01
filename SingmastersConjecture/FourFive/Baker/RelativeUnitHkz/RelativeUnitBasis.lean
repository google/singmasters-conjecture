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
public import SingmastersConjecture.FourFive.Baker.Common

namespace SingmastersConjecture
section PrivateHelpers
open NumberField (RingOfIntegers InfinitePlace)
open NumberField.Units Finset Matrix NumberField.InfinitePlace
open Subgroup (closure subset_closure closure_le closure_induction)
open Submodule (span span_le add_mem_sup subset_span span_union mem_span_range_iff_exists_fun)
private noncomputable def equivSubtypeNe {α β : Type} (e : α ⊕ Fin 1 ≃ β) :
    {b : β // b ≠ e (.inr 0)} ≃ α :=
  (Equiv.ofBijective (fun a => ⟨e (.inl a), fun h => by cases e.injective h⟩)
    ⟨fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h)), fun ⟨b, hb⟩ => by
      rcases h : e.symm b with a | z
      exacts [⟨a, Subtype.ext (e.symm_apply_eq.mp h).symm⟩, absurd (e.symm_apply_eq.mp (h.trans (
        congrArg Sum.inr (Fin.eq_zero z)))) hb]⟩).symm
private theorem exists_complement_basis {G : Type} [CommGroup G] (T H₁ H₂ : Subgroup G) (m n : ℕ)
    (bG : Module.Basis (Fin (m + n)) ℤ (Additive (G ⧸ T))) (hinf : H₁ ⊓ H₂ ≤ T) (g₁ : Fin m → G)
    (hg₁_span : closure (Set.range g₁) ⊔ T = H₁) (hidx : (H₁ ⊔ H₂).index ≠ 0)
    (hg₁_indep : ∀ a : Fin m → ℤ, (∏ i : Fin m, g₁ i ^ a i) ∈ T → a = 0) :
    ∃ g₂ : Fin n → G, (∀ k, g₂ k ∈ H₂) ∧ closure (Set.range (Sum.elim g₁ g₂)) ⊔ T = H₁ ⊔ H₂ := by
  classical
  let M := Additive (G ⧸ T); let q : G → M := fun x => Additive.ofMul (QuotientGroup.mk x)
  have hqm (x y) : q (x * y) = q x + q y := (by simp [q, QuotientGroup.mk_mul])
  have hqi (x) : q x⁻¹ = -q x := (by simp [q, QuotientGroup.mk_inv])
  have hqz (x) (c : ℤ) : q (x ^ c) = c • q x := (by simp [q, QuotientGroup.mk_zpow])
  have hq0 (x) : q x = 0 ↔ x ∈ T := (by
    dsimp [q]; rw [← ofMul_one, Additive.ofMul.injective.eq_iff, QuotientGroup.eq_one_iff])
  have hqp {ι : Type} (s : Finset ι) (f : ι → G) (c : ι → ℤ) : (q (∏ i ∈ s, f i ^ c i) =
      ∑ i ∈ s, c i • q (f i)) := Finset.induction_on s (by simp [q]) fun a s ha ih => by
    rw [prod_insert ha, sum_insert ha, hqm, hqz, ih]
  let submod (H : Subgroup G) : Submodule ℤ M :=
    { carrier := {x | ∃ u ∈ H, q u = x}, zero_mem' := ⟨1, H.one_mem, by simp [q]⟩
      add_mem' := by rintro _ _ ⟨u, h1, rfl⟩ ⟨v, h2, rfl⟩; exact ⟨u * v, H.mul_mem h1 h2, hqm u v⟩
      smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨u ^ c, H.zpow_mem hu c, hqz u c⟩ }
  let P := submod H₁; let Qsub := submod H₂; have hT_le : T ≤ H₁ := hg₁_span ▸ le_sup_right
  have hPQ : P ⊓ Qsub = ⊥ := (by
    rw [eq_bot_iff]; rintro _ ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, h2⟩⟩; rw [Submodule.mem_bot, ← h2, hq0]
    exact hinf ⟨by simpa using H₁.mul_mem hu₁ (hT_le ((hq0 (u₁⁻¹ * u₂)).mp (by
      rw [hqm, hqi, h2, neg_add_cancel]))), hu₂⟩); let eP : Fin m → M := (fun i => q (g₁ i))
  have hg₁_mem (i) : g₁ i ∈ H₁ := (hg₁_span ▸ le_sup_left) (subset_closure ⟨i, rfl⟩)
  have heP_indep : LinearIndependent ℤ eP := Fintype.linearIndependent_iff.mpr fun a ha i => by
    have h0 := hg₁_indep a ((hq0 _).mp (by rw [hqp]; exact ha)); simp [h0]
  have heP_span : span ℤ (Set.range eP) = P := le_antisymm
    (span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ ⟨g₁ i, hg₁_mem i, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; obtain ⟨w, hw, t, ht, rfl⟩ := Subgroup.mem_sup.mp (hg₁_span ▸ hu)
        rw [hqm, (hq0 t).mpr ht, add_zero]
        exact closure_induction (fun _ ⟨i, hi⟩ => hi ▸ subset_span ⟨i, rfl⟩) (by simp [q])
          (fun x y _ _ hx hy => by rw [hqm]; exact Submodule.add_mem _ hx hy)
          (fun x _ hx => by rw [hqi]; exact Submodule.neg_mem _ hx) hw); let d := (H₁ ⊔ H₂).index
  have hlagrange (x : M) : (d : ℤ) • x ∈ P ⊔ Qsub := (by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul x); obtain ⟨u₁, hu₁, u₂, hu₂,
      hm⟩ := Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff (N := H₁ ⊔ H₂) (u ^ d)).mp <| by
        rw [QuotientGroup.mk_pow]; exact orderOf_dvd_iff_pow_eq_one.mp
          (by dsimp [d]; rw [Subgroup.index_eq_card]; exact orderOf_dvd_natCard _)); rw [← (
      show q u = x from congrArg Additive.ofMul hu), ← hqz u d, zpow_natCast, ← hm, hqm]
    exact add_mem_sup ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩); have _ : Module.Finite ℤ M := .of_basis bG
  have _ : Module.Free ℤ M := .of_basis bG
  have _ : Module.Finite ℤ Qsub := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Qsub)
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Qsub)
  let eQ : Fin r → M := (fun k => (bQ k : M)); have heQ_span : span ℤ (Set.range eQ) = Qsub := (by
    rw [show eQ = Qsub.subtype ∘ bQ from rfl, Set.range_comp, ← Submodule.map_span, bQ.span_eq,
      Submodule.map_top, Submodule.range_subtype])
  have hPQ_span : span ℤ (Set.range (Sum.elim eP eQ)) = P ⊔ Qsub := (by
    rw [Set.Sum.elim_range, span_union, heP_span, heQ_span])
  have hePQ_indep : LinearIndependent ℤ (Sum.elim eP eQ) := linearIndependent_sum.mpr
    ⟨heP_indep, bQ.linearIndependent.map' Qsub.subtype (Submodule.ker_subtype Qsub), by
      change Disjoint (span ℤ (Set.range eP)) (span ℤ (Set.range eQ))
      rw [heP_span, heQ_span, disjoint_iff]; exact hPQ⟩; let w : Fin (m + n) → span ℤ (
    Set.range (Sum.elim eP eQ)) := (fun k => ⟨(d : ℤ) • bG k, hPQ_span.symm ▸ hlagrange (bG k)⟩)
  have hw_indep : LinearIndependent ℤ w := Fintype.linearIndependent_iff.mpr fun c hc =>
    Fintype.linearIndependent_iff.mp bG.linearIndependent c <| (smul_eq_zero.mp
      (by rw [smul_sum]; simpa [w, smul_comm (d : ℤ)] using congrArg Subtype.val hc :
        (d : ℤ) • ∑ k, c k • bG k = 0)).resolve_left (Int.natCast_ne_zero.mpr hidx)
  have hr_eq : r = n := (le_antisymm
    (by simpa [M, Module.finrank_eq_card_basis bG] using hePQ_indep.fintype_card_le_finrank)
    (by simpa [finrank_span_eq_card hePQ_indep] using hw_indep.fintype_card_le_finrank))
  choose g₂ hg₂_mem hg₂_q using
    fun k : Fin n => ((bQ (k.cast hr_eq.symm)).2 : ∃ u ∈ H₂, q u = eQ (k.cast hr_eq.symm))
  refine ⟨g₂, hg₂_mem, le_antisymm (sup_le (by
    rw [closure_le]; rintro _ ⟨i | k, rfl⟩; exacts [Subgroup.mem_sup_left (hg₁_mem i),
    Subgroup.mem_sup_right (hg₂_mem k)]) (hT_le.trans le_sup_left)) fun u hu => ?_⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Subgroup.mem_sup.mp hu
  have hsp : P ⊔ Qsub = span ℤ (Set.range fun idx : Fin m ⊕ Fin n => q (Sum.elim g₁ g₂ idx)) := (by
    rw [← hPQ_span]; congr 1; ext x; simp only [Set.mem_range, Sum.exists, Sum.elim_inl,
      Sum.elim_inr, eP, hg₂_q]; exact or_congr_right (finCongr hr_eq.symm).surjective.exists)
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).mp
    (hsp ▸ (hqm u₁ u₂).symm ▸ (add_mem_sup ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ : q u₁ + q u₂ ∈ P ⊔ Qsub))
  let w_el := ∏ idx : Fin m ⊕ Fin n, (Sum.elim g₁ g₂ idx) ^ c idx
  rw [Subgroup.mem_sup]; exact ⟨w_el, Subgroup.prod_mem _ fun idx _ => Subgroup.zpow_mem _ (
    subset_closure (Set.mem_range_self idx)) (c idx),
    w_el⁻¹ * (u₁ * u₂), by rw [← hq0, hqm, hqi, hqp, hc, neg_add_cancel], mul_inv_cancel_left _ _⟩
private theorem regOfFamily_eq_mul_regulator {F N : Type} [Field F] [NumberField F] [Field N]
    [NumberField N] [Algebra F N] [IsScalarTower ℚ F N] {ι : N ≃ₐ[F] N}
    (hι_norm : ∀ x, algebraMap F N (Algebra.norm F x) = x * ι x) {vPlus : Fin 6 → InfinitePlace N}
    (hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)))
    (hv_mult : ∀ i, ((vPlus i).comap (algebraMap F N)).mult = (vPlus i).mult)
    (hv_Fbij : Function.Bijective (fun i => (vPlus i).comap (algebraMap F N)))
    {μ₀ : Fin 6 → (RingOfIntegers N)ˣ} (hμ₀_norm : ∀ k, Algebra.norm F ((μ₀ k : _) : N) = 1)
    (hrkF : rank F = 5) (e_idx : Fin 5 ⊕ Fin 6 ≃ Fin (rank N)) :
    let j := Units.map (RingOfIntegers.mapRingHom (algebraMap F N)).toMonoidHom
    let g := fun idx => Sum.elim (fun i : Fin 5 => j (fundSystem F (i.cast hrkF.symm)))
      μ₀ (e_idx.symm idx)
    let W₀ := Matrix.of fun r k => ((vPlus r).mult : ℝ) * Real.log (vPlus r ((μ₀ k : _) : N))
    regOfFamily g = 32 * regulator F * |W₀.det| := by
  intro j g W₀; classical
  let uF := (fun i : Fin 5 => fundSystem F (i.cast hrkF.symm)); let vMinus := (fun i : Fin 6 =>
    (vPlus i).comap ι.toRingHom); let wF := (fun i : Fin 6 => (vPlus i).comap (algebraMap F N))
  have hj_coe (η) : ((j η : _) : N) = algebraMap F N ((η : _) : F) := (
    RingOfIntegers.mapRingHom_apply (algebraMap F N) _)
  have hvMm (i) : (vMinus i).mult = (vPlus i).mult := (by
    have hr : (vMinus i).IsReal ↔ (vPlus i).IsReal := (by
      simpa [vMinus] using isReal_comap_iff (w := vPlus i) ι.toRingEquiv)
    by_cases h : (vPlus i).IsReal <;> simp [mult, h, hr])
  have hvPlus_j (i η) : vPlus i ((j η : _) : N) = wF i ((η : _) : F) := by rw [hj_coe, comap_apply]
  have hvMinus_j (i η) : vMinus i ((j η : _) : N) = wF i ((η : _) : F) := (by
    simp [vMinus, wF, comap_apply, hj_coe, ι.commutes]); have hlog_vM (i k) : (Real.log (
      vMinus i ((μ₀ k : _) : N)) = -Real.log (vPlus i ((μ₀ k : _) : N))) := (by
    let x : N := ((μ₀ k : _) : N)
    have hιx : ι x = x⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hι_norm x, hμ₀_norm k, map_one])
    rw [show vMinus i x = vPlus i (ι x) from comap_apply _ _ _, hιx, map_inv₀, Real.log_inv])
  let e6 : Fin 5 ⊕ Fin 1 ≃ Fin 6 := finSumFinEquiv
  have he6_inl (i : Fin 5) : e6 (.inl i) = i.castSucc := finSumFinEquiv_apply_left i
  have he6_inr (z : Fin 1) : e6 (.inr z) = Fin.last 5 := (by rw [Fin.eq_zero z]; rfl)
  let eF := e6.trans (Equiv.ofBijective wF hv_Fbij); let eF_sub := equivSubtypeNe eF
  let eN := Equiv.ofBijective (Sum.elim vPlus vMinus) hv_bij
  let re : (Fin 5 ⊕ (Fin 5 ⊕ Fin 1)) ⊕ Fin 1 ≃ (Fin 5 ⊕ Fin 1) ⊕ (Fin 5 ⊕ Fin 1) :=
    ⟨Sum.elim (Sum.elim (.inl ∘ .inl) (Sum.elim (.inr ∘ .inl) (.inl ∘ .inr))) (.inr ∘ .inr),
     Sum.elim (Sum.elim (.inl ∘ .inl) (.inl ∘ .inr ∘ .inr)) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr),
     by rintro ((_ | (_ | _)) | _) <;> rfl, by rintro ((_ | _) | (_ | _)) <;> rfl⟩
  let eN_full := (re.trans (e6.sumCongr e6)).trans eN; let eN_sub := equivSubtypeNe eN_full
  let A := of fun r (c : Fin 5) => ((vPlus c.castSucc).mult : ℝ) * Real.log (
    wF c.castSucc ((uF r : _) : F)); let W := W₀.transpose.submatrix e6 e6
  let M₁₂ := of fun r => Sum.elim (A r) fun _ : Fin 1 => ((vPlus (Fin.last 5)).mult : ℝ) *
    Real.log (wF (Fin.last 5) ((uF r : _) : F)); let M₂₁ := of fun k (i : Fin 5) => W k (.inl i)
  let M₂₂ := of fun k => Sum.elim (fun i : Fin 5 => -W k (.inl i)) fun z : Fin 1 => W k (.inr z)
  let M := fromBlocks A M₁₂ M₂₁ M₂₂; have hregF_eq : regulator F = |A.det| := (by
    rw [regulator_eq_det F (eF (.inr 0)) (eF_sub.trans (finCongr hrkF.symm))]; congr 1
    rw [← det_submatrix_equiv_self eF_sub.symm]; congr 1; ext r c; simp only [submatrix_apply,
      of_apply, A, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, uF]
    change ((wF (e6 (.inl c))).mult : ℝ) * Real.log (wF (e6 (.inl c)) ((
      fundSystem F (r.cast hrkF.symm) : _) : F)) = _; rw [he6_inl c, hv_mult c.castSucc])
  have heN_l : ∀ c, eN_full (.inl c) = Sum.casesOn c (fun i => vPlus i.castSucc)
      (Sum.casesOn · (fun i => vMinus i.castSucc) (fun _ => vPlus (Fin.last 5))) := (by
    rintro (i | (i | z)) <;> simp [eN_full, re, eN, e6, he6_inl, he6_inr])
  have hregN_eq : regOfFamily g = |M.det| := (by
    rw [regOfFamily_eq_det g (eN_full (.inr 0)) (eN_sub.trans ((Equiv.sumCongr (.refl _)
      e6).trans e_idx))]; congr 1; rw [← det_submatrix_equiv_self eN_sub.symm]; congr 1; ext r c
    simp only [submatrix_apply, of_apply, Equiv.trans_apply, Equiv.apply_symm_apply, g,
      Equiv.symm_apply_apply]; change (
      (eN_full (.inl c)).mult : ℝ) * Real.log (eN_full (.inl c) _) = _; rw [heN_l]
    rcases r with r | k <;> rcases c with i | (i | z)
    exacts [by simp [M, A, uF, hvPlus_j], by simp [M, M₁₂, A, uF, hvMm, hvMinus_j],
      by simp [M, M₁₂, uF, hvPlus_j], by simp [M, M₂₁, W, W₀, e6, he6_inl],
      by simp [M, M₂₂, W, W₀, e6, he6_inl, hvMm, hlog_vM], by simp [M, M₂₂, W, W₀, he6_inr]])
  let E := of (Sum.elim (fun i c : Fin 5 => if i = c then (1 : ℝ) else 0) (0 : Fin 1 → _))
  have hXE {α : Type} (X : Matrix α (Fin 5 ⊕ Fin 1) ℝ) r c : (X * E) r c = X r (.inl c) := (by
    simp [mul_apply, E]); have hM_det : M.det = -32 * A.det * W₀.det := (by
    let C₁ := fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 E (1 : Matrix _ (Fin 5 ⊕ Fin 1) ℝ)
    have hMC : M * C₁ = fromBlocks ((2 : ℝ) • A) M₁₂ 0 M₂₂ := (by
      dsimp [M, C₁]; rw [fromBlocks_multiply, show A * 1 + M₁₂ * E = (2 : ℝ) • A by
          ext r c; rw [Matrix.add_apply, hXE]; simp [M₁₂]; ring,
        show M₂₁ * (1 : Matrix (Fin 5) (Fin 5) ℝ) + M₂₂ * E = 0 by
          ext k c; rw [Matrix.add_apply, Matrix.zero_apply, hXE]; simp [M₂₁, M₂₂],
        Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add, Matrix.mul_one, Matrix.mul_one])
    rw [← mul_one M.det, ← show C₁.det = 1 by simp [C₁], ← det_mul, hMC, det_fromBlocks_zero₂₁,
      det_smul, Fintype.card_fin, show M₂₂ = W * diagonal (Sum.elim (fun _ => (-1 : ℝ)) fun _ => 1)
        by ext k c; rw [mul_diagonal]; rcases c with i | z <;> simp [M₂₂],
      det_mul, det_diagonal, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin, show
      W.det = W₀.det by dsimp [W]; rw [det_submatrix_equiv_self e6 W₀.transpose, det_transpose]]
    ring); rw [hregN_eq, hregF_eq, hM_det, abs_mul, abs_mul]; norm_num
end PrivateHelpers
@[expose] public section
open NumberField (RingOfIntegers InfinitePlace) in
open NumberField.Units Finset in
theorem relative_unit_basis_and_regulator_bound (F N : Type) [Field F] [NumberField F]
    [Field N] [NumberField N] [Algebra F N] [IsScalarTower ℚ F N]
    (hwF : NumberField.Units.torsionOrder F = 2)
    (hwN : NumberField.Units.torsionOrder N = 2)
    (ι : N ≃ₐ[F] N)
    (hι_inv : ∀ x, ι (ι x) = x)
    (hι_norm : ∀ x, algebraMap F N (Algebra.norm F x) = x * ι x)
    (vPlus : Fin 6 → NumberField.InfinitePlace N)
    (hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)))
    (hv_mult : ∀ i, ((vPlus i).comap (algebraMap F N)).mult = (vPlus i).mult)
    (hv_Fbij : Function.Bijective (fun i => (vPlus i).comap (algebraMap F N))) :
    ∃ μ₀ : Fin 6 → (NumberField.RingOfIntegers N)ˣ,
      (∀ k, Algebra.norm F ((μ₀ k : NumberField.RingOfIntegers N) : N) = 1) ∧
      let W₀ : Matrix (Fin 6) (Fin 6) ℝ :=
        Matrix.of fun j k =>
          ((vPlus j).mult : ℝ) * Real.log (vPlus j ((μ₀ k : NumberField.RingOfIntegers N) : N))
      0 < |W₀.det| ∧
      |W₀.det| ≤ 2 * NumberField.Units.regulator N / NumberField.Units.regulator F := by
  classical
  have _ := hι_inv; let 𝒪F := RingOfIntegers F; let 𝒪N := RingOfIntegers N; let TF := torsion F
  let TN := torsion N; have hrkF : rank F = 5 := (by
    change _ - 1 = 5; rw [← Fintype.card_of_bijective hv_Fbij, Fintype.card_fin])
  have hrkN : rank N = 11 := (by
    change _ - 1 = 11; rw [← Fintype.card_of_bijective hv_bij, Fintype.card_sum, Fintype.card_fin])
  let j : 𝒪Fˣ →* 𝒪Nˣ := Units.map (RingOfIntegers.mapRingHom (algebraMap F N)).toMonoidHom
  have hj_coe (η) : ((j η : _) : N) = algebraMap F N ((η : _) : F) := (
    RingOfIntegers.mapRingHom_apply (algebraMap F N) _)
  have hj_inj : Function.Injective j := Units.map_injective fun _ _ h => Subtype.ext (
    (algebraMap F N).injective (congrArg Subtype.val h))
  have hj_neg_one : j (-1) = -1 := Units.ext (by simp [j])
  let normU := (Units.map (MonoidHom.mk ⟨fun x : 𝒪N => ⟨Algebra.norm F (x : N),
    (isIntegral_algHom_iff (algebraMap F N).toIntAlgHom (algebraMap F N).injective).mp
      (by change IsIntegral ℤ (algebraMap F N (Algebra.norm F (x : N)))
          rw [hι_norm]; exact x.2.mul (x.2.map ι.toRingHom.toIntAlgHom))⟩,
    Subtype.ext (map_one _)⟩ fun _ _ => Subtype.ext (map_mul _ _ _) : 𝒪N →* 𝒪F))
  have hnormU_j (η) : normU (j η) = η ^ 2 := Units.ext <| Subtype.ext (
    (algebraMap F N).injective <| by
      change algebraMap F N (Algebra.norm F ((j η : _) : N)) = algebraMap F N (((η : _) : F) ^ 2)
      rw [hj_coe, hι_norm, ι.commutes, map_pow, sq]); let SF : Subgroup 𝒪Fˣ := (
    powMonoidHom 2).range; let φ := (QuotientGroup.mk' SF).comp normU
  let HN := j.range ⊔ normU.ker; have hker_eq : HN = φ.ker := (by
    ext x; simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, SF, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨fun hx => let ⟨_, ⟨η, rfl⟩, μ, hμ, h⟩ := Subgroup.mem_sup.mp hx
        ⟨η, by rw [← h, map_mul, hnormU_j, MonoidHom.mem_ker.mp hμ, mul_one]⟩,
      fun ⟨η, hη⟩ => Subgroup.mem_sup.mpr ⟨j η, ⟨η, rfl⟩, (j η)⁻¹ * x,
        by rw [MonoidHom.mem_ker, map_mul, map_inv, hnormU_j, ← hη, inv_mul_cancel],
        mul_inv_cancel_left _ _⟩⟩); let uF := (fun i : Fin 5 => fundSystem F (i.cast hrkF.symm))
  have huF_prod (e : _ → ℤ) : ((∏ k, fundSystem F k ^ e k) = ∏ i, uF i ^ e (i.cast hrkF.symm)) := (
    Fintype.prod_equiv (finCongr hrkF) _ _ fun k => by simp [uF]); let qF := QuotientGroup.mk' SF
  let ψ : Bool × (Fin 5 → Bool) → (𝒪Fˣ ⧸ SF) := (fun sb => qF ((
    if sb.1 then (-1 : 𝒪Fˣ) else 1) * ∏ i : Fin 5, if sb.2 i then uF i else 1))
  have hψ_surj : Function.Surjective ψ := fun qx => (by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qx
    obtain ⟨⟨ζ, e⟩, hx⟩ := (exist_unique_eq_mul_prod F x).exists; rw [huF_prod] at hx
    have hzpow (y : 𝒪Fˣ) (k : ℤ) : qF (y ^ k) = qF (if decide (k % 2 = 1) then y else 1) := (by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul', zpow_ofNat, map_mul,
        map_zpow, show qF ((y ^ (k / 2)) ^ 2) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩,
        mul_one]
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h])
    refine ⟨(decide (ζ.1 ≠ 1), fun i => decide (e (i.cast hrkF.symm) % 2 = 1)), ?_⟩
    change qF _ = qF x; rw [hx, map_mul, map_mul, map_prod, map_prod]
    rw [show (if decide (ζ.1 ≠ 1) then (-1 : 𝒪Fˣ) else 1) = ζ.1 by
      rcases (mem_torsion_iff_eq_pm_one hwF ζ.1).mp ζ.2 with h1 | h1 <;>
        [simp [h1]; (by_cases h : (-1 : 𝒪Fˣ) = 1 <;> simp [h1, h])]]
    exact congrArg _ (prod_congr rfl fun i _ => (hzpow (uF i) _).symm))
  have hQ : 1 ≤ HN.index ∧ HN.index ≤ 64 := (by
    have := Finite.of_surjective ψ hψ_surj; rw [hker_eq, Subgroup.index_ker]
    exact ⟨Nat.card_pos, ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans
      (Nat.card_le_card_of_surjective ψ hψ_surj)).trans_eq <| by
        simp [Nat.card_eq_fintype_card]⟩); let g₁ : Fin 5 → 𝒪Nˣ := (fun i => j (uF i))
  have hj_tor (η : 𝒪Fˣ) : j η ∈ TN ↔ η ∈ TF := (by
    rw [mem_torsion_iff_eq_pm_one hwN, mem_torsion_iff_eq_pm_one hwF]
    exact ⟨Or.imp (fun h => hj_inj (h ▸ (map_one j).symm)) fun h => hj_inj (h ▸ hj_neg_one.symm),
      Or.imp (fun h => h ▸ map_one j) fun h => h ▸ hj_neg_one⟩)
  have hinf : j.range ⊓ normU.ker ≤ TN := fun _ ⟨⟨η, hη⟩, hker⟩ => hη ▸ (hj_tor η).mpr
    ((mem_torsion_iff_eq_pm_one hwF _).mpr <| Or.imp Units.ext Units.ext <| sq_eq_one_iff.mp
      (show (η : 𝒪F) ^ 2 = 1 from by rw [← Units.val_pow_eq_pow_val,
        (hnormU_j η).symm.trans (hη.symm ▸ MonoidHom.mem_ker.mp hker), Units.val_one]))
  have hg₁_span : Subgroup.closure (Set.range g₁) ⊔ TN = j.range := le_antisymm
    (sup_le (by rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact ⟨uF i, rfl⟩)
      fun x hx => ((mem_torsion_iff_eq_pm_one hwN x).mp hx).elim
        (fun h => ⟨1, h ▸ map_one j⟩) fun h => ⟨-1, h ▸ hj_neg_one⟩)
    fun _ ⟨η, hη⟩ => (by
      obtain ⟨⟨ζ, e⟩, hη'⟩ := (exist_unique_eq_mul_prod F η).exists
      rw [huF_prod] at hη'; rw [← hη, Subgroup.mem_sup]
      refine ⟨∏ i, g₁ i ^ e (i.cast hrkF.symm), Subgroup.prod_mem _ fun i _ =>
        Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _, j ζ.1,
        (hj_tor ζ.1).mpr ζ.2, by
          rw [hη', mul_comm, map_mul, map_prod]
          exact congrArg (_ * ·) (prod_congr rfl fun i _ => (map_zpow j (uF i) _).symm)⟩)
  have hg₁_indep : ∀ a : Fin 5 → ℤ, (∏ i, g₁ i ^ a i) ∈ TN → a = 0 := fun a ha => (by
    let u := ∏ i, uF i ^ a i
    have he0 := (congrArg Prod.snd ((exist_unique_eq_mul_prod F u).unique (y₁ := (⟨u,
      (hj_tor u).mp (by simpa only [u, g₁, map_prod, map_zpow] using ha)⟩, 0))
      (y₂ := (1, fun k => a (k.cast hrkF))) (by simp) (by simp [huF_prod, u])))
    funext i; simpa using congrFun he0.symm (i.cast hrkF.symm)); let bG := (
    basisModTorsion N).reindex (finCongr hrkN)
  obtain ⟨μ₀, hμ₀_ker, hspan_all⟩ := exists_complement_basis TN j.range normU.ker 5 6 bG hinf g₁
    hg₁_span (Nat.pos_iff_ne_zero.mp hQ.1) hg₁_indep
  have hμ₀_norm (k) : Algebra.norm F ((μ₀ k : _) : N) = 1 := (by
    change ((normU (μ₀ k) : _) : F) = 1; rw [MonoidHom.mem_ker.mp (hμ₀_ker k)]; rfl)
  let e_idx := (finSumFinEquiv (m := 5) (n := 6)).trans (finCongr hrkN.symm); let g := (
    fun idx => Sum.elim g₁ μ₀ (e_idx.symm idx))
  let W₀ := Matrix.of fun r k => ((vPlus r).mult : ℝ) * Real.log (vPlus r ((μ₀ k : _) : N))
  have hmain : 32 * regulator F * |W₀.det| = (HN.index : ℝ) * regulator N := (by
    have h := regOfFamily_div_regulator g; rw [show Set.range g = Set.range (Sum.elim g₁ μ₀) from
      Function.Surjective.range_comp e_idx.symm.surjective (Sum.elim g₁ μ₀), hspan_all] at h
    rw [← (div_eq_iff (regulator_pos N).ne').mp h,
      regOfFamily_eq_mul_regulator hι_norm hv_bij hv_mult hv_Fbij hμ₀_norm hrkF e_idx]); exact ⟨μ₀,
      hμ₀_norm, pos_of_mul_pos_right (hmain ▸ mul_pos (Nat.cast_pos.mpr hQ.1) (regulator_pos N))
      (mul_nonneg (by norm_num) (regulator_pos F).le), by
    have h64 : (HN.index : ℝ) ≤ 64 := (by exact_mod_cast hQ.2)
    change |W₀.det| ≤ 2 * regulator N / regulator F; rw [le_div_iff₀ (regulator_pos F)]
    nlinarith [hmain, (regulator_pos N).le, h64]⟩
end
end SingmastersConjecture
