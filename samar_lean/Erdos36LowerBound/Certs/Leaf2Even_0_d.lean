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

import Erdos36LowerBound.Certs.Leaf2Even_0_c

public import Erdos36LowerBound.Certs.Leaf2Data
public import Erdos36LowerBound.Row1Helper

@[expose] public section

namespace Erdos36.Certs.Leaf2

open Erdos36.CertKernel

theorem h_gersh_e_5_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 46 bRevGroups_e uSumGroups_e ((pF8_e_5.drop 6).take 2) ((uS8_e_5.drop 6).take 2) = true := by decide
theorem h_gersh_e_6_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 48 bRevGroups_e uSumGroups_e ((pF8_e_6.drop 0).take 2) ((uS8_e_6.drop 0).take 2) = true := by decide
theorem h_gersh_e_6_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 50 bRevGroups_e uSumGroups_e ((pF8_e_6.drop 2).take 2) ((uS8_e_6.drop 2).take 2) = true := by decide
theorem h_gersh_e_6_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 52 bRevGroups_e uSumGroups_e ((pF8_e_6.drop 4).take 2) ((uS8_e_6.drop 4).take 2) = true := by decide
theorem h_gersh_e_6_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 54 bRevGroups_e uSumGroups_e ((pF8_e_6.drop 6).take 2) ((uS8_e_6.drop 6).take 2) = true := by decide
theorem h_gersh_e_7_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 56 bRevGroups_e uSumGroups_e ((pF8_e_7.drop 0).take 2) ((uS8_e_7.drop 0).take 2) = true := by decide
theorem h_gersh_e_7_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 58 bRevGroups_e uSumGroups_e ((pF8_e_7.drop 2).take 2) ((uS8_e_7.drop 2).take 2) = true := by decide
theorem h_gersh_e_7_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 60 bRevGroups_e uSumGroups_e ((pF8_e_7.drop 4).take 2) ((uS8_e_7.drop 4).take 2) = true := by decide
theorem h_gersh_e_7_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 62 bRevGroups_e uSumGroups_e ((pF8_e_7.drop 6).take 2) ((uS8_e_7.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf2
