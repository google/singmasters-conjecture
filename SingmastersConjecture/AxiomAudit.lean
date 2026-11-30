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

public import SingmastersConjecture
public meta import Lean

/-!
# Compile-Time Kernel Axiom Audit

Verifies at compile time via `Lean.collectAxioms` that `SingmastersConjecture.theorem1_3`,
`SingmastersConjecture.mrstt`, and every constant across all modules in `SingmastersConjecture`
depend solely on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace SingmastersConjecture.AxiomAudit

/-- The three standard Lean 4 foundational axioms. -/
public meta def allowedAxioms : Array Lean.Name :=
  #[`propext, `Classical.choice, `Quot.sound]

/-- Collects any axioms outside `allowedAxioms` used transitively by `declName`. -/
public meta def forbiddenAxioms (declName : Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let axs ← Lean.collectAxioms declName
  return axs.filter fun nm => !allowedAxioms.contains nm

/-- Audits the key theorems and every constant defined under `SingmastersConjecture`. -/
public meta def verifyAllAxioms : Lean.Elab.Command.CommandElabM Unit := do
  let keyTheorems : Array Lean.Name := #[
    ``SingmastersConjecture.theorem1_3,
    ``SingmastersConjecture.mrstt,
    ``SingmastersConjecture.theorem1_3_interior,
    ``SingmastersConjecture.theorem1_3_smaller,
    ``SingmastersConjecture.proposition1_9_unconditional,
    ``SingmastersConjecture.proposition1_10,
    ``SingmastersConjecture.proposition1_10_ratio,
    ``SingmastersConjecture.proposition1_12_i_unconditional,
    ``SingmastersConjecture.proposition1_12_ii_unconditional,
    ``SingmastersConjecture.strong_pnt,
    ``SingmastersConjecture.Prerequisites.vinogradov_exp_sum,
    ``SingmastersConjecture.Prerequisites.vinogradov_mvt,
    ``SingmastersConjecture.Equidistribution.weyl_fifth_deriv,
    ``SingmastersConjecture.ones_countable_and_infinite,
    ``SingmastersConjecture.multiplicity_le_two_mul_leftHalf,
    ``SingmastersConjecture.multiplicity_le_six_add_two_mul_outer,
    ``SingmastersConjecture.multiplicity_le_six_add_two_mul_outer_of_theorem1_3_interior,
    ``SingmastersConjecture.singmaster_eventually_le_eight_of_outerUniquenessAt,
    ``SingmastersConjecture.singmaster_eventually_le_eight_of_outerUniqueness,
    ``SingmastersConjecture.singmaster_eventually_le_eight_of_sharpOuterUniquenessAt,
    ``SingmastersConjecture.singmaster_strong_of_H2,
    ``SingmastersConjecture.outerUniquenessAt_of_uniformHeightBound,
    ``SingmastersConjecture.singmaster_eventually_le_eight_of_uniformHeightBound,
    ``SingmastersConjecture.lindSingmaster_choose_eq,
    ``SingmastersConjecture.six_le_multiplicity_lindSingmaster,
    ``SingmastersConjecture.multiplicity_ge_six_infinitely_often,
    ``SingmastersConjecture.not_outerUniquenessAt_of_ge_one_third,
    ``SingmastersConjecture.not_sharpOuterUniquenessAt_of_ge_nineteen_hundredths,
    ``SingmastersConjecture.triangular_iff_eight_mul_add_one_sq,
    ``SingmastersConjecture.multiplicity_3003,
    ``SingmastersConjecture.multiplicity_120,
    ``SingmastersConjecture.multiplicity_210,
    ``SingmastersConjecture.multiplicity_1540,
    ``SingmastersConjecture.multiplicity_7140,
    ``SingmastersConjecture.multiplicity_11628,
    ``SingmastersConjecture.multiplicity_24310,
    ``SingmastersConjecture.genus2_reduction_four_five,
    ``SingmastersConjecture.genus2_reduction_two_ten,
    ``SingmastersConjecture.genus2_reduction_four_ten,
    ``SingmastersConjecture.pow_padicValNat_le_of_choose_eq,
    ``SingmastersConjecture.prime_le_of_dvd_choose,
    ``SingmastersConjecture.smooth_block_of_choose_eq,
    ``SingmastersConjecture.choose_eq_scale_rpow_bounds,
    ``SingmastersConjecture.large_prime_column_bound,
    ``SingmastersConjecture.large_prime_column_ratio_bound,
    ``SingmastersConjecture.large_prime_outer_column_bound,
    ``SingmastersConjecture.no_larger_column_of_large_prime,
    ``SingmastersConjecture.large_prime_asymptotic_counterexample_3003,
    ``SingmastersConjecture.coprime_array_of_prod_eq,
    ``SingmastersConjecture.coprime_array_of_choose_eq,
    ``SingmastersConjecture.coprime_array_example_120,
    ``SingmastersConjecture.coprime_array_example_3003,
    ``SingmastersConjecture.descSolSet_finite,
    ``SingmastersConjecture.injOn_snd_descSolSet,
    ``SingmastersConjecture.descFactorial_cancel_overlap,
    ``SingmastersConjecture.padicValNat_descFactorial,
    ``SingmastersConjecture.smooth_block_of_descFactorial_eq,
    ``SingmastersConjecture.no_larger_column_of_large_prime_descFactorial,
    ``SingmastersConjecture.coprime_array_of_descFactorial_eq,
    ``SingmastersConjecture.descFactorial_two_eq_four_imp_le_three,
    ``SingmastersConjecture.no_nontrivial_descFactorial_two_eq_four,
    ``SingmastersConjecture.choose_two_eq_four_has_solution,
    ``SingmastersConjecture.outerLeftCount_le_const_mul_log_div_loglog_rpow,
    ``SingmastersConjecture.multiplicity_le_const_mul_log_div_loglog_rpow,
    ``SingmastersConjecture.multiplicity_isBigO_log_div_loglog_rpow,
    ``SingmastersConjecture.colValSet_ncard_le,
    ``SingmastersConjecture.largeColTailSet_ncard_le,
    ``SingmastersConjecture.largeColTailSet_isBigO,
    ``SingmastersConjecture.countMultiplicityGe_five_isBigO,
    ``SingmastersConjecture.countMultiplicityGe_six_isBigO,
    ``SingmastersConjecture.countMultiplicityGe_seven_isBigO_of_elliptic,
    ``SingmastersConjecture.countMultiplicityGe_eight_isBigO,
    ``SingmastersConjecture.countMultiplicityGe_five_isBigO_of_pairwiseFiniteness,
    ``SingmastersConjecture.countMultiplicityGe_six_isBigO_of_pairwiseFiniteness,
    ``SingmastersConjecture.vinogradovExpSumParam_three_halves_iff,
    ``SingmastersConjecture.proposition1_12_i_param_three_halves_iff,
    ``SingmastersConjecture.proposition1_12_ii_param_three_halves_iff,
    ``SingmastersConjecture.proposition1_9_param_two_thirds_iff,
    ``SingmastersConjecture.proposition1_10_ratio_param_two_thirds_iff,
    ``SingmastersConjecture.proposition1_10_param_two_thirds_iff,
    ``SingmastersConjecture.mrstt_param_two_thirds_iff,
    ``SingmastersConjecture.theorem1_3_interior_param_two_thirds_iff,
    ``SingmastersConjecture.theorem1_3_smaller_param_two_thirds_iff,
    ``SingmastersConjecture.proposition1_12_ii_param_of_i,
    ``SingmastersConjecture.exists_good_continuous_scale,
    ``SingmastersConjecture.proposition1_10_ratio_param,
    ``SingmastersConjecture.proposition1_10_param,
    ``SingmastersConjecture.mrstt_param_of_proposition1_9_param,
    ``SingmastersConjecture.theorem1_3_interior_param_of_mrstt_param,
    ``SingmastersConjecture.theorem1_3_smaller_param_of_proposition1_9_param,
    ``SingmastersConjecture.multiplicity_le_of_mrstt_param,
    ``SingmastersConjecture.multiplicity_isBigO_of_mrstt_param,
    ``SingmastersConjecture.multiplicity_le_of_mrstt_polylog,
    ``SingmastersConjecture.multiplicity_isBigO_of_mrstt_polylog,
    ``SingmastersConjecture.col_ge5_unique_collision_lt_10_pow_15,
    ``SingmastersConjecture.multiplicity_le_six_of_lt_10_pow_15_of_ne_3003,
    ``SingmastersConjecture.small_range_singmaster_cert,
    ``SingmastersConjecture.small_range_singmaster_cert_10_pow_12,
    ``SingmastersConjecture.small_range_singmaster_cert_10_pow_9,
    ``SingmastersConjecture.Outer.exists_holomorphic_curve_approx,
    ``SingmastersConjecture.Outer.curve_iteratedDeriv_bounds,
    ``SingmastersConjecture.Outer.divDiff_eq_iteratedDeriv_div_factorial,
    ``SingmastersConjecture.Outer.ncard_int_points_le_of_vandermonde,
    ``SingmastersConjecture.Outer.ncard_int_points_le_of_factorial,
    ``SingmastersConjecture.Outer.multiplicity_le_strong_global_bound,
    ``SingmastersConjecture.Outer.multiplicity_isBigO_log_mul_log3_sq_div_log2_cube,
    ``SingmastersConjecture.Outer.multiplicity_isBigO_kane2004,
    ``SingmastersConjecture.Outer.multiplicity_isBigO_log_div_loglog_three_sub,
    ``SingmastersConjecture.quintic_integral_basis_and_discr,
    ``SingmastersConjecture.quintic_signature_1_2,
    ``SingmastersConjecture.quintic_ring_is_pid,
    ``SingmastersConjecture.quintic_regulator_lower_bound,
    ``SingmastersConjecture.quintic_eps_units_and_reg_upper,
    ``SingmastersConjecture.quintic_units_prime_saturation,
    ``SingmastersConjecture.quintic_ring_pid_and_units,
    ``SingmastersConjecture.integral_point_exact_square_factorization,
    ``SingmastersConjecture.field_pair_N_invariants_and_lambda,
    ``SingmastersConjecture.remak_regulator_and_unit_height_bounds,
    ``SingmastersConjecture.hecke_regulator_upper_bound,
    ``SingmastersConjecture.relative_unit_hkz_basis_and_reduction,
    ``SingmastersConjecture.baker_matveev_height_bound,
    ``SingmastersConjecture.j45_mumford_representation,
    ``SingmastersConjecture.j45_exact_two_descent,
    ``SingmastersConjecture.j45_kummer_finite_certificates,
    ``SingmastersConjecture.abstract_mordell_weil_index_bound,
    ``SingmastersConjecture.j45_kummer_basic_properties,
    ``SingmastersConjecture.j45_kummer_duplication_compat,
    ``SingmastersConjecture.j45_kummer_archimedean_lower_bound,
    ``SingmastersConjecture.j45_kummer_gcd_divides_16_away_from_29_1009,
    ``SingmastersConjecture.j45_kummer_bad_primes_29_1009,
    ``SingmastersConjecture.j45_kummer_biquadratic_deg_le_one,
    ``SingmastersConjecture.j45_coprime_deg2_crt_and_deg4,
    ``SingmastersConjecture.j45_coprime_deg2_biquad_col4,
    ``SingmastersConjecture.j45_coprime_deg2_biquad_small6,
    ``SingmastersConjecture.j45_kummer_biquadratic_coprime_deg2,
    ``SingmastersConjecture.j45_shared_root_deg2_case2b_row4_poly,
    ``SingmastersConjecture.j45_shared_root_deg2_case2a_alg,
    ``SingmastersConjecture.j45_kummer_biquadratic_shared_root_deg2,
    ``SingmastersConjecture.j45_kummer_map_and_height_bounds,
    ``SingmastersConjecture.j45_three_saturation,
    ``SingmastersConjecture.jacobian_mw_basis,
    ``SingmastersConjecture.tate_canonical_height_quadratic_form,
    ``SingmastersConjecture.kummer_height_matrix_lower_bound,
    ``SingmastersConjecture.integral_point_mod2_parity,
    ``SingmastersConjecture.kummer_height_bounds_and_nullstellensatz,
    ``SingmastersConjecture.cantor_mumford_group_embedding,
    ``SingmastersConjecture.kummer45_cantor_sym_and_diag_zero,
    ``SingmastersConjecture.kummer45_coprime_deg2_crt_and_deg4,
    ``SingmastersConjecture.kummer45_coprime_deg2_biquad_col4,
    ``SingmastersConjecture.kummer45_coprime_deg2_biquad_small6,
    ``SingmastersConjecture.kummer45_biquad_coprime_deg2,
    ``SingmastersConjecture.kummer45_duplication_deg2,
    ``SingmastersConjecture.kummer45_biquad_deg2_deg1,
    ``SingmastersConjecture.kummer45_biquad_scale_bridge,
    ``SingmastersConjecture.kummer45_shared_root_cantor_bridges,
    ``SingmastersConjecture.kummer45_biquad_shared_root_deg2,
    ``SingmastersConjecture.kummer_quartic_and_biquadratic_law,
    ``SingmastersConjecture.integral_point_coord_bound_and_parity,
    ``SingmastersConjecture.sieve45_good_reduction_mod_p,
    ``SingmastersConjecture.sieve45_comb_soundness,
    ``SingmastersConjecture.sieve45_lattice_shortest_vector,
    ``SingmastersConjecture.sieve45_cantor_soundness_mod_p,
    ``SingmastersConjecture.sieve45_stage1_part_primes_0,
    ``SingmastersConjecture.sieve45_stage1_part_primes_1,
    ``SingmastersConjecture.sieve45_stage1_part_filters,
    ``SingmastersConjecture.sieve45_stage1_part_trace_03,
    ``SingmastersConjecture.sieve45_stage1_part_trace_1,
    ``SingmastersConjecture.sieve45_stage1_part_trace_2,
    ``SingmastersConjecture.sieve45_stage1_part_trace_4,
    ``SingmastersConjecture.sieve45_stage1_part_primes_2,
    ``SingmastersConjecture.sieve45_stage1_bootstrap,
    ``SingmastersConjecture.sieve45_stage2a_scalar_cascade,
    ``SingmastersConjecture.sieve45_stage2b_deep_congruences,
    ``SingmastersConjecture.refined_mw_sieve_exclusion,
    ``SingmastersConjecture.no_four_five_collision_of_pillars,
    ``SingmastersConjecture.no_four_five_collision_of_matveev
  ]
  for declName in keyTheorems do
    let bad ← Lean.Elab.Command.liftCoreM <| forbiddenAxioms declName
    if !bad.isEmpty then
      throwError m!"Key theorem '{declName}' depends on disallowed axioms: {bad}"
  let env ← Lean.getEnv
  let mut checkedDecls : Nat := 0
  for (declName, _) in env.constants do
    let some modIdx := env.getModuleIdxFor? declName | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    if modName == `SingmastersConjecture || (`SingmastersConjecture).isPrefixOf modName then
      let bad ← Lean.Elab.Command.liftCoreM <| forbiddenAxioms declName
      if !bad.isEmpty then
        throwError m!"Declaration '{declName}' in {modName} uses disallowed axioms: {bad}"
      checkedDecls := checkedDecls + 1
  if checkedDecls == 0 then
    throwError "Axiom audit inspected zero declarations under SingmastersConjecture"

#eval verifyAllAxioms

end SingmastersConjecture.AxiomAudit
