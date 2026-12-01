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

public import SingmastersConjecture.FourFive.Sieve.Stage2B.Certs
@[expose] public section
namespace SingmastersConjecture.Stage2B
private def chk : Bool := sieve45VerifyStage2BBatch [cert0, cert1, cert17]
private theorem hchk : chk = true := by decide +kernel
theorem small_batch_ok : sieve45VerifyStage2BBatch [cert0, cert1, cert17] = true := hchk
end SingmastersConjecture.Stage2B
