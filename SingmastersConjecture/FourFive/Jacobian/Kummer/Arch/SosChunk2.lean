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
public import SingmastersConjecture.FourFive.HPolyDefs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Arch.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_sos_peeled_chunk2_eq :
    sosSumPeeled sosPeeled2 = sosW2 ∧ sosPeeledValid sosPeeled2 =
  true :=
by
  exact ⟨rfl, rfl⟩

end SingmastersConjecture
