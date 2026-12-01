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
private def chk : Bool := [cert51, cert52, cert53, cert54].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup51_ok : sieve45CertSetup cert51 = true :=
  List.all_eq_true.mp hchk cert51 (by simp)
theorem setup52_ok : sieve45CertSetup cert52 = true :=
  List.all_eq_true.mp hchk cert52 (by simp)
theorem setup53_ok : sieve45CertSetup cert53 = true :=
  List.all_eq_true.mp hchk cert53 (by simp)
theorem setup54_ok : sieve45CertSetup cert54 = true :=
  List.all_eq_true.mp hchk cert54 (by simp)
end SingmastersConjecture.Stage2B
