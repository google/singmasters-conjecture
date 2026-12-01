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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1867

/-!
# Stage 1 x-Slice 2 ([788, 1182)) Verification for Prime p=1867
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Kernel decide for x-slice [788, 1182) on prime p=1867
theorem chk_1867_x2 :
    s1CheckXSlice cert_1867 pksChunks_1867 dgsChunks_1867 nDgs_1867 788 394 = true := by
  decide +kernel

end SingmastersConjecture
