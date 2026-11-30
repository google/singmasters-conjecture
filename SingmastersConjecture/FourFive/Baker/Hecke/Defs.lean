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

@[expose] public section

namespace SingmastersConjecture

noncomputable def heckeMellinIntegral (N : Type) [Field N] [NumberField N]
    (s : ℝ) (α : N) : ENNReal :=
  ∫⁻ y in Set.univ.pi (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ)),
    ENNReal.ofReal
      (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
          (w.mult : ℝ) * y w * (w α) ^ 2) *
        ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) * s / 2 - 1))

noncomputable def heckeUnitParam (N : Type) [Field N] [NumberField N]
    (t : ℝ) (z' : Fin (NumberField.Units.rank N) → ℝ)
    (w : NumberField.InfinitePlace N) : ℝ :=
  Real.exp (t + 2 * ∑ j : Fin (NumberField.Units.rank N),
    z' j * Real.log (w ((NumberField.Units.fundSystem N j :
      NumberField.RingOfIntegers N) : N)))

end SingmastersConjecture
