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
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Helpers
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.CasselsHalving
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.EvenValOutsideFive
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent.Mod5UnitImpossible

@[expose] public section

namespace SingmastersConjecture

private theorem zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private theorem zmod2_ite_eq :
    ∀ x y : ZMod 2, ((if x = y then (0 : ℤ) else 1 : ℤ) : ZMod 2) = x + y := by decide
private def x5Mod : Fin 5 → ZMod 5 := ![-2, -1, 0, 1, 2]
private theorem x5Mod_inj : Function.Injective x5Mod := by decide
private theorem x5Mod_surj : Function.Surjective x5Mod := by decide
private theorem lift5_x5Mod :
    ∀ i : Fin 4, lift5 (x5Mod i.castSucc) = (![-2, -1, 0, 1] : Fin 4 → ℤ) i := by decide
private theorem pid_unit_coset [Fact (Irreducible (polyF45 ℚ))]
    (h_pid : IsPrincipalIdealRing OK45)
    (h_units : ∃ (u₁ u₂ : OK45ˣ), ((u₁ : OK45) : K45) = eps1_45 ∧ ((u₂ : OK45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧ Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : OK45ˣ), u₁, u₂}) = ⊤)
    (u : K45ˣ) {r : ℚ} (hr_ne : r ≠ 0) (hnorm_u : Algebra.norm ℚ (u : K45) = r ^ 2)
    (hall_sq : ∀ v : SpecOK, IsSquare (v.valuation K45 (u : K45))) :
    ∃ η ∈ ({(1 : K45), -eps1_45, eps2_45, -eps1_45 * eps2_45} : Finset K45),
      ∃ γ : K45, (u : K45) = η * γ ^ 2 := by
  have hpid_int_fac : ∀ (N : ℕ) (z : OK45), Ideal.absNorm (Ideal.span {z}) = N → z ≠ 0 →
      (∀ v : SpecOK, IsSquare (v.intValuation z)) → ∃ (w : OK45ˣ) (c : OK45), z = w * c ^ 2 := by
    intro N; induction N using Nat.strong_induction_on with
    | h N ih =>
      intro z hN hz hsq; by_cases hzu : IsUnit z
      · exact ⟨hzu.unit, 1, by simp [IsUnit.unit_spec]⟩
      · rcases Ideal.exists_le_maximal (Ideal.span {z}) (Ideal.span_singleton_eq_top.not.mpr hzu)
          with ⟨M, hM_max, hle⟩
        have hzM : z ∈ M := hle (Ideal.subset_span (Set.mem_singleton z))
        have hM_ne : M ≠ ⊥ := fun hbot => hz (by rwa [hbot, Ideal.mem_bot] at hzM)
        let v : SpecOK := ⟨M, hM_max.isPrime, hM_ne⟩
        have hv_lt := (v.intValuation_lt_one_iff_mem z).mpr hzM
        have hv_ne : v.intValuation z ≠ 0 := by
          rw [v.intValuation_if_neg hz]; exact WithZero.exp_ne_zero
        have hz_mem_sq : z ∈ v.asIdeal ^ 2 := (v.intValuation_le_pow_iff_mem z 2).mp <| by
          rw [← WithZero.exp_log hv_ne] at hv_lt ⊢
          rcases (isSquare_exp_iff _).mp ((WithZero.exp_log hv_ne).symm ▸ hsq v) with ⟨m, hm⟩
          rw [hm, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv_lt
          rw [hm, WithZero.exp_le_exp]; omega
        have : v.asIdeal.IsPrincipal := h_pid.principal v.asIdeal
        let p := Submodule.IsPrincipal.generator v.asIdeal
        have hp_sp : Ideal.span {p} = v.asIdeal := Submodule.IsPrincipal.span_singleton_generator _
        have hp_ne : p ≠ 0 := fun h0 =>
          hM_ne (by change v.asIdeal = ⊥; rw [← hp_sp, h0, Ideal.span_singleton_eq_bot])
        rcases Ideal.mem_span_singleton.mp
          (by rwa [← hp_sp, Ideal.span_singleton_pow] at hz_mem_sq) with ⟨z', rfl⟩
        have hz'_ne : z' ≠ 0 := right_ne_zero_of_mul hz
        have hnorm_eq : Ideal.absNorm (Ideal.span {p ^ 2 * z'}) =
            Ideal.absNorm v.asIdeal ^ 2 * Ideal.absNorm (Ideal.span {z'}) := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hp_sp,
            map_mul, map_pow]
        have hsq4 : 4 ≤ Ideal.absNorm v.asIdeal ^ 2 := by
          have := NumberField.HeightOneSpectrum.one_lt_absNorm v; nlinarith
        have hltN : Ideal.absNorm (Ideal.span {z'}) < N := by
          have : 1 ≤ Ideal.absNorm (Ideal.span {z'}) := Nat.pos_of_ne_zero
            (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hz'_ne))
          have := Nat.mul_le_mul_right (Ideal.absNorm (Ideal.span {z'})) hsq4; omega
        rcases ih _ hltN z' rfl hz'_ne (fun v' => by
          have h1 := hsq v'; rw [map_mul, map_pow] at h1; exact isSquare_cancel_sq
            (by rw [v'.intValuation_if_neg hp_ne]; exact WithZero.exp_ne_zero) h1) with ⟨w, c', hc'⟩
        exact ⟨w, p * c', by rw [hc']; ring⟩
  rcases IsFractionRing.div_surjective (A := OK45) (u : K45) with ⟨a, b, hb_mem, hab⟩
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hbK_ne : (b : K45) ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
  have haK : (a : K45) = (u : K45) * (b : K45) :=
    (div_eq_iff hbK_ne).mp (by simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hab)
  have ha_ne : a ≠ 0 := fun h0 => mul_ne_zero u.ne_zero hbK_ne (by rw [← haK, h0]; simp)
  have hzK_eq : ((a * b : OK45) : K45) = (u : K45) * (b : K45) ^ 2 := by
    change (a : K45) * (b : K45) = _; rw [haK]; ring
  rcases hpid_int_fac _ (a * b) rfl (mul_ne_zero ha_ne hb_ne) (fun v => by
    rw [← v.valuation_of_algebraMap (K := K45)]
    change IsSquare (v.valuation K45 ((a * b : OK45) : K45))
    rw [hzK_eq, map_mul, map_pow]; exact (hall_sq v).mul (IsSquare.sq _)) with ⟨w, c, hzwc⟩
  let γ₀ : K45 := (c : K45) / (b : K45); have hu_w : (u : K45) = ((w : OK45) : K45) * γ₀ ^ 2 := by
    have hzK_wc : ((a * b : OK45) : K45) = ((w : OK45) : K45) * (c : K45) ^ 2 := by
      simpa using congrArg (fun t : OK45 => (t : K45)) hzwc
    simp only [γ₀, div_pow, ← mul_div_assoc]
    exact (eq_div_iff (pow_ne_zero 2 hbK_ne)).mpr (hzK_eq.symm.trans hzK_wc)
  rcases h_units with ⟨u₁, u₂, hu₁_val, hu₂_val, hu₁_norm, hu₂_norm, hclosure⟩
  let bpow : OK45ˣ → Bool → OK45ˣ := fun g d => if d then g else 1
  have hbpow_mul : ∀ (g : OK45ˣ) (d₁ d₂ : Bool),
      bpow g d₁ * bpow g d₂ = bpow g (xor d₁ d₂) * (bpow g (d₁ && d₂)) ^ 2 := fun g d₁ d₂ => by
    cases d₁ <;> cases d₂ <;> simp [bpow, sq]
  have hcoset : ∃ (ba bb bc : Bool) (s : OK45ˣ),
      w = bpow (-1) ba * bpow u₁ bb * bpow u₂ bc * s ^ 2 := by
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ (ba bb bc : Bool) (s : OK45ˣ),
        x = bpow (-1) ba * bpow u₁ bb * bpow u₂ bc * s ^ 2)
      ?_ ⟨false, false, false, 1, by simp [bpow]⟩ ?_ ?_ (hclosure ▸ Subgroup.mem_top w)
    · rintro x (rfl | rfl | rfl)
      · exact ⟨true, false, false, 1, by simp [bpow]⟩
      · exact ⟨false, true, false, 1, by simp [bpow]⟩
      · exact ⟨false, false, true, 1, by simp [bpow]⟩
    · rintro _ _ _ _ ⟨a₁, b₁, c₁, s₁, rfl⟩ ⟨a₂, b₂, c₂, s₂, rfl⟩
      refine ⟨xor a₁ a₂, xor b₁ b₂, xor c₁ c₂,
        bpow (-1) (a₁ && a₂) * bpow u₁ (b₁ && b₂) * bpow u₂ (c₁ && c₂) * s₁ * s₂, ?_⟩
      trans (bpow (-1) a₁ * bpow (-1) a₂) * (bpow u₁ b₁ * bpow u₁ b₂) *
        (bpow u₂ c₁ * bpow u₂ c₂) * (s₁ ^ 2 * s₂ ^ 2)
      · ac_rfl
      · rw [hbpow_mul (-1), hbpow_mul u₁, hbpow_mul u₂]; simp only [mul_pow]; ac_rfl
    · rintro _ _ ⟨a₁, b₁, c₁, s₁, rfl⟩; let η₀ := bpow (-1) a₁ * bpow u₁ b₁ * bpow u₂ c₁
      refine ⟨a₁, b₁, c₁, η₀⁻¹ * s₁⁻¹, ?_⟩; change (η₀ * s₁ ^ 2)⁻¹ = η₀ * (η₀⁻¹ * s₁⁻¹) ^ 2
      rw [mul_inv, mul_pow, sq η₀⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, inv_pow]
  rcases hcoset with ⟨ba, bb, bc, s, hw_eq⟩
  let η₀ : OK45ˣ := bpow (-1) ba * bpow u₁ bb * bpow u₂ bc; let γ : K45 := ((s : OK45) : K45) * γ₀
  have hu_η : (u : K45) = ((η₀ : OK45) : K45) * γ ^ 2 := by
    have hwK : ((w : OK45) : K45) = ((η₀ : OK45) : K45) * ((s : OK45) : K45) ^ 2 := by
      simpa [η₀] using congrArg (fun t : OK45ˣ => ((t : OK45) : K45)) hw_eq
    rw [hu_w, hwK]; simp only [γ]; ring
  have hnorm_eq : r ^ 2 = Algebra.norm ℚ ((η₀ : OK45) : K45) * (Algebra.norm ℚ γ) ^ 2 := by
    rw [← hnorm_u, hu_η, map_mul, map_pow]
  have hnorm_neg1 : Algebra.norm ℚ (-1 : K45) = -1 := by
    rw [show (-1 : K45) = algebraMap ℚ K45 (-1) by simp, Algebra.norm_algebraMap, finrank_K45]
    norm_num
  have hr_sq_pos : (0 : ℚ) < r ^ 2 := sq_pos_of_ne_zero hr_ne
  have hγ_sq_nn : (0 : ℚ) ≤ (Algebra.norm ℚ γ) ^ 2 := sq_nonneg _
  have hcoe_mul : ∀ x y : OK45ˣ, (((x * y : _) : OK45) : K45) =
      ((x : OK45) : K45) * ((y : OK45) : K45) := fun _ _ => by simp
  have hcoe_neg : ∀ x : OK45ˣ, (((-x : _) : OK45) : K45) = -((x : OK45) : K45) := fun _ => by simp
  cases ba <;> cases bb <;> cases bc <;>
    simp only [η₀, bpow, Bool.false_eq_true, ↓reduceIte, hcoe_mul, hcoe_neg,
      (by simp : (((1 : OK45ˣ) : OK45) : K45) = 1), hu₁_val, hu₂_val, one_mul, mul_one,
      neg_one_mul] at hu_η hnorm_eq
  · exact ⟨1, by simp, γ, by simpa using hu_η⟩
  · exact ⟨eps2_45, by simp, γ, hu_η⟩
  · rw [hu₁_norm] at hnorm_eq; linarith
  · rw [map_mul, hu₁_norm, hu₂_norm] at hnorm_eq; linarith
  · rw [hnorm_neg1] at hnorm_eq; linarith
  · rw [show (-eps2_45 : K45) = (-1 : K45) * eps2_45 by ring,
      map_mul, hnorm_neg1, hu₂_norm] at hnorm_eq; linarith
  · exact ⟨-eps1_45, by simp, γ, hu_η⟩
  · exact ⟨-eps1_45 * eps2_45, by simp, γ, hu_η⟩

theorem j45_exact_two_descent (h_mum : J45MumfordRep ℚ)
    [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K45))
    (h_units : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤) :
    (∀ D : J45 ℚ, ∃ (m : Fin 4 → ℤ) (E : J45 ℚ), D = j45LinComb m + (2 : ℤ) • E) ∧
    (∀ m : Fin 4 → ℤ, (∃ E : J45 ℚ, j45LinComb m = (2 : ℤ) • E) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i) := by
  classical
  have _ := h_discr; rcases j45_x_minus_theta_hom h_mum with ⟨δ, hδ_mum, hδ_basis⟩
  rcases five_splitting h_ok with
    ⟨v5z, πz, _, hπz_coe, _, _, _, _, hv5z_norm, hv5z_val_π, hv5z_five, hv5z_exh, hv5z_inj, _⟩
  let v5 : Fin 5 → SpecOK := fun j => v5z (x5Mod j); let π : Fin 5 → OK45 := fun j => πz (x5Mod j)
  have hv5_exh : ∀ v : SpecOK, (5 : OK45) ∈ v.asIdeal → ∃ j : Fin 5, v = v5 j := fun v hv5 => by
    rcases hv5z_exh v hv5 with ⟨r, rfl⟩; rcases x5Mod_surj r with ⟨j, rfl⟩; exact ⟨j, rfl⟩
  let ψ : Fin 5 → J45 ℚ →+ ZMod 2 := fun j =>
    { toFun := fun D => Multiplicative.toAdd ((v5 j).valuationOfNeZeroMod 2 (δ (Additive.toMul D)))
      map_zero' := by simp [toMul_zero]
      map_add' := fun _ _ => by simp [toMul_add] }
  have hψ_two : ∀ (j : Fin 5) (E : J45 ℚ), ψ j ((2 : ℤ) • E) = 0 := fun j E => by
    rw [map_zsmul, zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
  have hψ_basis : ∀ (i : Fin 4) (j : Fin 5),
      ψ j (j45Basis i) = if j = i.castSucc then (0 : ZMod 2) else 1 := fun i j => by
    rcases hδ_basis i with ⟨hne, hδi⟩; let ui : K45ˣ := Units.mk0 _ hne
    dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hδi]
    have hui : (ui : K45) = (((5 : OK45) * π i.castSucc : OK45) : K45) := by
      have hxi : (((![-2, -1, 0, 1] : Fin 4 → ℚ) i : K45) - theta45) = (π i.castSucc : K45) := by
        dsimp only [π]; rw [hπz_coe, lift5_x5Mod i]; fin_cases i <;> simp
      change (5 : K45) * _ = _; rw [hxi]; push_cast; rfl
    have hval : ((v5 j).valuationOfNeZero ui : ValG) =
        WithZero.exp (-1) * (if x5Mod j = x5Mod i.castSucc then WithZero.exp (-1) else 1) := by
      rw [(v5 j).valuationOfNeZero_eq ui, hui, NumberField.RingOfIntegers.coe_eq_algebraMap,
        (v5 j).valuation_of_algebraMap, map_mul, hv5z_five, hv5z_val_π]
    change ((Multiplicative.toAdd ((v5 j).valuationOfNeZero ui) : ℤ) : ZMod 2) = _
    by_cases hji : j = i.castSucc
    · rw [if_pos hji]; rw [if_pos (congrArg x5Mod hji), ← WithZero.exp_add] at hval
      rw [WithZero.coe_inj.mp hval, toAdd_ofAdd]; decide
    · rw [if_neg hji]; rw [if_neg (fun h => hji (x5Mod_inj h)), mul_one] at hval
      rw [WithZero.coe_inj.mp hval, toAdd_ofAdd]; decide
  have hψ_lin : ∀ (m : Fin 4 → ℤ) (j : Fin 5), ψ j (j45LinComb m) =
      ∑ i : Fin 4, (m i : ZMod 2) * (if j = i.castSucc then (0 : ZMod 2) else 1) := fun m j => by
    rw [show j45LinComb m = ∑ i : Fin 4, m i • j45Basis i by
      simp [j45LinComb, j45Basis, Fin.sum_univ_four], map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, hψ_basis]
  have hψ_lin_4 : ∀ m : Fin 4 → ℤ, ψ 4 (j45LinComb m) = ∑ i : Fin 4, (m i : ZMod 2) := fun m => by
    rw [hψ_lin]; exact Finset.sum_congr rfl fun i _ => by fin_cases i <;> simp
  have hψ_lin_cast : ∀ (m : Fin 4 → ℤ) (k : Fin 4),
      ψ k.castSucc (j45LinComb m) + (m k : ZMod 2) = ∑ i : Fin 4, (m i : ZMod 2) := fun m k => by
    rw [hψ_lin]; fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
  constructor
  · intro D; rcases (h_mum.2.2.2 D).exists with ⟨⟨a₀, b₀⟩, hred₀, hcls₀⟩
    rcases hδ_mum D a₀ b₀ hred₀ hcls₀ with ⟨hne₀, hδ₀⟩; have hψ_sum : ∑ j : Fin 5, ψ j D = 0 := by
      let u₀ : K45ˣ := Units.mk0 _ hne₀; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      rcases j45_mumford_norm_is_square a₀ b₀ hred₀ with ⟨r₀, _, hnorm_u₀⟩
      rcases vp_of_prime Nat.prime_five with ⟨vp5, hvp5⟩
      have hS : ∀ w, w ∈ Finset.univ.image v5 ↔ (5 : OK45) ∈ w.asIdeal := fun w =>
        ⟨fun hw => by rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩; exact
          (v5 j).intValuation_lt_one_iff_mem 5 |>.mp (by
            rw [hv5z_five, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega),
         fun h5 => by rcases hv5_exh w h5 with ⟨j, rfl⟩; exact Finset.mem_image_of_mem v5 (by simp)⟩
      have hprod := val_norm_eq_prod_above 5 Nat.prime_five vp5 hvp5 _ hS (u₀ : K45) u₀.ne_zero
      rw [show Algebra.norm ℚ (u₀ : K45) = r₀ ^ 2 from hnorm_u₀, map_pow,
        Finset.prod_image (fun a _ b _ h => x5Mod_inj (hv5z_inj h))] at hprod
      let k : Fin 5 → ℤ := fun j => Multiplicative.toAdd ((v5 j).valuationOfNeZero u₀)
      have hprod_exp : (∏ j : Fin 5, (v5 j).valuation K45 (u₀ : K45) ^
          padicValNat 5 (Ideal.absNorm (v5 j).asIdeal)) = WithZero.exp (∑ j : Fin 5, k j) := by
        rw [← exp_prod]; refine Finset.prod_congr rfl fun j _ => ?_
        rw [hv5z_norm, padicValNat.self (by norm_num), pow_one, ← (v5 j).valuationOfNeZero_eq u₀]
        exact congrArg WithZero.coe (ofAdd_toAdd _).symm
      have hdvd : (2 : ℤ) ∣ ∑ j : Fin 5, k j :=
        (isSquare_exp_iff _).mp ⟨vp5.valuation ℚ r₀, by rw [← hprod_exp, ← hprod, sq]⟩
      rw [Finset.sum_congr rfl fun j _ => show ψ j D = (k j : ZMod 2) by
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hδ₀]; rfl, ← Int.cast_sum]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    let m : Fin 4 → ℤ := fun i => if ψ 4 D = ψ i.castSucc D then 0 else 1
    have hm_mod : ∀ i : Fin 4, (m i : ZMod 2) = ψ 4 D + ψ i.castSucc D := fun i =>
      zmod2_ite_eq (ψ 4 D) (ψ i.castSucc D)
    have hm_sum : ∑ i : Fin 4, (m i : ZMod 2) = ψ 4 D := by
      have hsum5 : ψ 0 D + ψ 1 D + ψ 2 D + ψ 3 D + ψ 4 D = 0 := by
        simpa [Fin.sum_univ_five] using hψ_sum
      simp only [Fin.sum_univ_four, hm_mod]
      change ψ 4 D + ψ 0 D + (ψ 4 D + ψ 1 D) + (ψ 4 D + ψ 2 D) + (ψ 4 D + ψ 3 D) = ψ 4 D
      linear_combination hsum5 + zmod2_add_self (ψ 4 D)
    let D' : J45 ℚ := D - j45LinComb m; have hψ_D' : ∀ j : Fin 5, ψ j D' = 0 := fun j =>
      Fin.lastCases (by change ψ 4 (D - j45LinComb m) = 0; rw [map_sub, hψ_lin_4, hm_sum, sub_self])
        (fun k => by
          change ψ k.castSucc (D - j45LinComb m) = 0
          have hck := hψ_lin_cast m k; rw [hm_sum, hm_mod k] at hck
          rw [map_sub, show ψ k.castSucc (j45LinComb m) = ψ k.castSucc D by
            linear_combination hck - zmod2_add_self (ψ k.castSucc D), sub_self]) j
    rcases (h_mum.2.2.2 D').exists with ⟨⟨a, b⟩, hred, hcls⟩
    rcases hδ_mum D' a b hred hcls with ⟨hne, hδ'⟩; let u : K45ˣ := Units.mk0 _ hne
    have hall_sq : ∀ v : SpecOK, IsSquare (v.valuation K45 (u : K45)) := fun v => by
      by_cases hv5 : (5 : OK45) ∈ v.asIdeal
      · rcases hv5_exh v hv5 with ⟨j, rfl⟩
        let k : ℤ := Multiplicative.toAdd ((v5 j).valuationOfNeZero u)
        rw [show (v5 j).valuation K45 (u : K45) = WithZero.exp k by
          rw [← (v5 j).valuationOfNeZero_eq u]; exact congrArg WithZero.coe (ofAdd_toAdd _).symm,
          isSquare_exp_iff]
        have hj0 : (k : ZMod 2) = 0 := by
          have h := hψ_D' j; simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hδ'] at h; exact h
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hj0
      · exact j45_even_val_outside_five h_ok a b hred v hv5
    rcases j45_mumford_norm_is_square a b hred with ⟨r, hr_ne, hnorm_u⟩
    rcases pid_unit_coset h_pid h_units u hr_ne hnorm_u hall_sq with ⟨η, hη, γ, hu_eq⟩
    have hη_one : η = 1 := (Finset.mem_insert.mp hη).elim id fun hrest =>
      absurd hu_eq (j45_mod5_nontrivial_unit_impossible h_ok a b hred η hrest γ)
    rcases j45_cassels_halving_of_sq h_mum D' a b hred hcls
      ⟨γ, by simpa only [u, Units.val_mk0, hη_one, one_mul] using hu_eq⟩ with ⟨E, hE⟩
    exact ⟨m, E, sub_eq_iff_eq_add'.mp hE⟩
  · intro m ⟨E, hE⟩ i
    have h4 : ∑ k : Fin 4, (m k : ZMod 2) = 0 := by rw [← hψ_lin_4 m, hE, hψ_two 4 E]
    have hci := hψ_lin_cast m i; rw [hE, hψ_two i.castSucc E, zero_add, h4] at hci
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) 2).mp hci
end SingmastersConjecture
