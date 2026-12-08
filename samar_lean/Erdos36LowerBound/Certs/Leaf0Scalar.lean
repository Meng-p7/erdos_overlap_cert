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

public import Erdos36LowerBound.Certs.Leaf0Data

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_orb_0 : (checkOrbitBatch spec.n orbGrp_0).1 = true := by decide
theorem h_orb_1 : (checkOrbitBatch spec.n orbGrp_1).1 = true := by decide
theorem h_orb_2 : (checkOrbitBatch spec.n orbGrp_2).1 = true := by decide
theorem h_orb_3 : (checkOrbitBatch spec.n orbGrp_3).1 = true := by decide
theorem h_orb_4 : (checkOrbitBatch spec.n orbGrp_4).1 = true := by decide
theorem h_orb_5 : (checkOrbitBatch spec.n orbGrp_5).1 = true := by decide
theorem h_orb_6 : (checkOrbitBatch spec.n orbGrp_6).1 = true := by decide
theorem h_orb_7 : (checkOrbitBatch spec.n orbGrp_7).1 = true := by decide
theorem h_orb_8 : (checkOrbitBatch spec.n orbGrp_8).1 = true := by decide
theorem h_orb_9 : (checkOrbitBatch spec.n orbGrp_9).1 = true := by decide
theorem h_orb_10 : (checkOrbitBatch spec.n orbGrp_10).1 = true := by decide
theorem h_orb_11 : (checkOrbitBatch spec.n orbGrp_11).1 = true := by decide
theorem h_orb_12 : (checkOrbitBatch spec.n orbGrp_12).1 = true := by decide
theorem h_orb_13 : (checkOrbitBatch spec.n orbGrp_13).1 = true := by decide
theorem h_orb_14 : (checkOrbitBatch spec.n orbGrp_14).1 = true := by decide
theorem h_orb_15 : (checkOrbitBatch spec.n orbGrp_15).1 = true := by decide
theorem h_orb_16 : (checkOrbitBatch spec.n orbGrp_16).1 = true := by decide
theorem h_orb_17 : (checkOrbitBatch spec.n orbGrp_17).1 = true := by decide
theorem h_orb_18 : (checkOrbitBatch spec.n orbGrp_18).1 = true := by decide
theorem h_orb_19 : (checkOrbitBatch spec.n orbGrp_19).1 = true := by decide
theorem h_orb_20 : (checkOrbitBatch spec.n orbGrp_20).1 = true := by decide
theorem h_orb_21 : (checkOrbitBatch spec.n orbGrp_21).1 = true := by decide
theorem h_orb_22 : (checkOrbitBatch spec.n orbGrp_22).1 = true := by decide
theorem h_orb_23 : (checkOrbitBatch spec.n orbGrp_23).1 = true := by decide
theorem h_orb_24 : (checkOrbitBatch spec.n orbGrp_24).1 = true := by decide
theorem h_orb_25 : (checkOrbitBatch spec.n orbGrp_25).1 = true := by decide
theorem h_orb_26 : (checkOrbitBatch spec.n orbGrp_26).1 = true := by decide
theorem h_orb_27 : (checkOrbitBatch spec.n orbGrp_27).1 = true := by decide
theorem h_orb_28 : (checkOrbitBatch spec.n orbGrp_28).1 = true := by decide
theorem h_orb_29 : (checkOrbitBatch spec.n orbGrp_29).1 = true := by decide
theorem h_orb_30 : (checkOrbitBatch spec.n orbGrp_30).1 = true := by decide
theorem h_orb_31 : (checkOrbitBatch spec.n orbGrp_31).1 = true := by decide
theorem h_orbits_cost : checkAllOrbits spec.n orbitBatches = (true, cutCost6) := by decide
theorem h_scalar : checkLeafScalar spec cutCost6 = true := by decide
theorem h_meta_o_0 : verifyGroupMeta dim_o bSub_o_0 pF16_o_0 pR16_o_0 uS16_o_0 = true := by decide
theorem h_meta_o_1 : verifyGroupMeta dim_o bSub_o_1 pF16_o_1 pR16_o_1 uS16_o_1 = true := by decide
theorem h_meta_o_2 : verifyGroupMeta dim_o bSub_o_2 pF16_o_2 pR16_o_2 uS16_o_2 = true := by decide
theorem h_meta_o_3 : verifyGroupMeta dim_o bSub_o_3 pF16_o_3 pR16_o_3 uS16_o_3 = true := by decide
theorem h_meta_o_4 : verifyGroupMeta dim_o bSub_o_4 pF16_o_4 pR16_o_4 uS16_o_4 = true := by decide
theorem h_meta_o_5 : verifyGroupMeta dim_o bSub_o_5 pF16_o_5 pR16_o_5 uS16_o_5 = true := by decide
theorem h_meta_o_6 : verifyGroupMeta dim_o bSub_o_6 pF16_o_6 pR16_o_6 uS16_o_6 = true := by decide
theorem h_meta_o_7 : verifyGroupMeta dim_o bSub_o_7 pF16_o_7 pR16_o_7 uS16_o_7 = true := by decide
theorem h_meta_o_8 : verifyGroupMeta dim_o bSub_o_8 pF16_o_8 pR16_o_8 uS16_o_8 = true := by decide
theorem h_meta_o_9 : verifyGroupMeta dim_o bSub_o_9 pF16_o_9 pR16_o_9 uS16_o_9 = true := by decide
theorem h_meta_o_10 : verifyGroupMeta dim_o bSub_o_10 pF16_o_10 pR16_o_10 uS16_o_10 = true := by decide
theorem h_meta_o_11 : verifyGroupMeta dim_o bSub_o_11 pF16_o_11 pR16_o_11 uS16_o_11 = true := by decide
theorem h_meta_o_12 : verifyGroupMeta dim_o bSub_o_12 pF16_o_12 pR16_o_12 uS16_o_12 = true := by decide
theorem h_meta_o_13 : verifyGroupMeta dim_o bSub_o_13 pF16_o_13 pR16_o_13 uS16_o_13 = true := by decide
theorem h_meta_o_14 : verifyGroupMeta dim_o bSub_o_14 pF16_o_14 pR16_o_14 uS16_o_14 = true := by decide
theorem h_meta_o_15 : verifyGroupMeta dim_o bSub_o_15 pF16_o_15 pR16_o_15 uS16_o_15 = true := by decide
theorem h_meta_e_0 : verifyGroupMeta dim_e bSub_e_0 pF16_e_0 pR16_e_0 uS16_e_0 = true := by decide
theorem h_meta_e_1 : verifyGroupMeta dim_e bSub_e_1 pF16_e_1 pR16_e_1 uS16_e_1 = true := by decide
theorem h_meta_e_2 : verifyGroupMeta dim_e bSub_e_2 pF16_e_2 pR16_e_2 uS16_e_2 = true := by decide
theorem h_meta_e_3 : verifyGroupMeta dim_e bSub_e_3 pF16_e_3 pR16_e_3 uS16_e_3 = true := by decide
theorem h_meta_e_4 : verifyGroupMeta dim_e bSub_e_4 pF16_e_4 pR16_e_4 uS16_e_4 = true := by decide
theorem h_meta_e_5 : verifyGroupMeta dim_e bSub_e_5 pF16_e_5 pR16_e_5 uS16_e_5 = true := by decide
theorem h_meta_e_6 : verifyGroupMeta dim_e bSub_e_6 pF16_e_6 pR16_e_6 uS16_e_6 = true := by decide
theorem h_meta_e_7 : verifyGroupMeta dim_e bSub_e_7 pF16_e_7 pR16_e_7 uS16_e_7 = true := by decide
theorem h_meta_e_8 : verifyGroupMeta dim_e bSub_e_8 pF16_e_8 pR16_e_8 uS16_e_8 = true := by decide
theorem h_meta_e_9 : verifyGroupMeta dim_e bSub_e_9 pF16_e_9 pR16_e_9 uS16_e_9 = true := by decide
theorem h_meta_e_10 : verifyGroupMeta dim_e bSub_e_10 pF16_e_10 pR16_e_10 uS16_e_10 = true := by decide
theorem h_meta_e_11 : verifyGroupMeta dim_e bSub_e_11 pF16_e_11 pR16_e_11 uS16_e_11 = true := by decide
theorem h_meta_e_12 : verifyGroupMeta dim_e bSub_e_12 pF16_e_12 pR16_e_12 uS16_e_12 = true := by decide
theorem h_meta_e_13 : verifyGroupMeta dim_e bSub_e_13 pF16_e_13 pR16_e_13 uS16_e_13 = true := by decide
theorem h_meta_e_14 : verifyGroupMeta dim_e bSub_e_14 pF16_e_14 pR16_e_14 uS16_e_14 = true := by decide
theorem h_meta_e_15 : verifyGroupMeta dim_e bSub_e_15 pF16_e_15 pR16_e_15 uS16_e_15 = true := by decide

end Erdos36.Certs.Leaf0
