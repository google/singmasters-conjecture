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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1747

/-!
# Stage 1 Lattice/BST Setup Verification for Prime p=1747
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Kernel decide for heavy prime p=1747 lattice/BST setup requires >200k heartbeats
theorem chk_1747_setup :
    s1CheckCertSetup cert_1747 pksChunks_1747 dgsChunks_1747 nDgs_1747 = true := by
  decide +kernel

end SingmastersConjecture
