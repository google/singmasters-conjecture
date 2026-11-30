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

public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Jacobian
public import SingmastersConjecture.FourFive.CoordBound
public import SingmastersConjecture.FourFive.Sieve
public import SingmastersConjecture.FourFive.RootReduction

/-!
# Classification of `(4, 5)` Pascal's Triangle Collisions

Assembles all six pillars of the `(4, 5)` Pascal's triangle collision proof into
`no_four_five_collision_of_matveev`, proving conditionally on Matveev's lower bound for real linear
forms in logarithms (`MatveevRealLinearFormBound`, Matveev 2000) that the only solutions to
`C(n, 4) = C(k, 5)` with `n ≥ 4` and `k ≥ 5` are `(4, 5)` and `(9, 9)`.
-/

@[expose] public section

namespace SingmastersConjecture

/-- Classification of `(4, 5)` collisions in Pascal's triangle, conditional on Matveev's lower
bound for real linear forms in logarithms (`MatveevRealLinearFormBound`): for `n ≥ 4` and `k ≥ 5`,
`C(n, 4) = C(k, 5)` implies `(n, k) = (4, 5)` or `(n, k) = (9, 9)`. -/
theorem no_four_five_collision_of_matveev (h : MatveevRealLinearFormBound) :
    ∀ n k : ℕ, 4 ≤ n → 5 ≤ k → n.choose 4 = k.choose 5 →
      (n = 4 ∧ k = 5) ∨ (n = 9 ∧ k = 9) :=
  no_four_five_collision_of_pillars h jacobian_mw_basis
    integral_point_coord_bound_and_parity refined_mw_sieve_exclusion

end SingmastersConjecture
