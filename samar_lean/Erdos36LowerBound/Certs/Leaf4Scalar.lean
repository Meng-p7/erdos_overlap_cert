/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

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

public import Erdos36LowerBound.Certs.Leaf4Data

@[expose] public section

namespace Erdos36.Certs.Leaf4

open Erdos36.CertKernel

theorem h_orbits_cost : checkAllOrbits spec.n orbitBatches = (true, cutCost6) := by decide
theorem h_scalar : checkLeafScalar spec cutCost6 = true := by decide
theorem h_meta_o_0 : verifyGroupMeta dim_o bSub_o_0 pF16_o_0 pR16_o_0 uS16_o_0 = true := by decide
theorem h_meta_o_1 : verifyGroupMeta dim_o bSub_o_1 pF16_o_1 pR16_o_1 uS16_o_1 = true := by decide
theorem h_meta_o_2 : verifyGroupMeta dim_o bSub_o_2 pF16_o_2 pR16_o_2 uS16_o_2 = true := by decide
theorem h_meta_o_3 : verifyGroupMeta dim_o bSub_o_3 pF16_o_3 pR16_o_3 uS16_o_3 = true := by decide
theorem h_meta_o_4 : verifyGroupMeta dim_o bSub_o_4 pF16_o_4 pR16_o_4 uS16_o_4 = true := by decide
theorem h_meta_e_0 : verifyGroupMeta dim_e bSub_e_0 pF16_e_0 pR16_e_0 uS16_e_0 = true := by decide
theorem h_meta_e_1 : verifyGroupMeta dim_e bSub_e_1 pF16_e_1 pR16_e_1 uS16_e_1 = true := by decide
theorem h_meta_e_2 : verifyGroupMeta dim_e bSub_e_2 pF16_e_2 pR16_e_2 uS16_e_2 = true := by decide
theorem h_meta_e_3 : verifyGroupMeta dim_e bSub_e_3 pF16_e_3 pR16_e_3 uS16_e_3 = true := by decide
theorem h_meta_e_4 : verifyGroupMeta dim_e bSub_e_4 pF16_e_4 pR16_e_4 uS16_e_4 = true := by decide

end Erdos36.Certs.Leaf4
