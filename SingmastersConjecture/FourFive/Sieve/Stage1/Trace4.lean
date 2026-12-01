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
public import SingmastersConjecture.FourFive.Sieve.Defs
public import SingmastersConjecture.FourFive.Sieve.Stage1.TraceVerifier

/-!
# Mordell–Weil Sieve Stage 1 Trace (Coset 4)
-/

@[expose] public section

namespace SingmastersConjecture

theorem sieve45_stage1_trace_coset_4 (m : Fin 4 → ℤ)
    (hcos : (fun i => (m i : ZMod 2)) = ![1, 1, 1, 1])
    (hfilts : Stage1AllFiltersHold m) :
    ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors,
      ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) :=
  coset_solve m 1 1 1 1 (by decide) (by decide) (by decide)
    (by simpa using hcos) hfilts (by decide +kernel)

end SingmastersConjecture
