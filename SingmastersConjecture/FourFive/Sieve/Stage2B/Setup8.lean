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
private def chk : Bool := [cert47, cert48, cert49, cert50].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup47_ok : sieve45CertSetup cert47 = true :=
  List.all_eq_true.mp hchk cert47 (by simp)
theorem setup48_ok : sieve45CertSetup cert48 = true :=
  List.all_eq_true.mp hchk cert48 (by simp)
theorem setup49_ok : sieve45CertSetup cert49 = true :=
  List.all_eq_true.mp hchk cert49 (by simp)
theorem setup50_ok : sieve45CertSetup cert50 = true :=
  List.all_eq_true.mp hchk cert50 (by simp)
end SingmastersConjecture.Stage2B
