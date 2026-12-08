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

import Erdos36LowerBound.Certs.Leaf0Odd_0_d

public import Erdos36LowerBound.Certs.Leaf0Data

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_gersh_o_8_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 64 bRevGroups_o uSumGroups_o ((pF8_o_8.drop 0).take 2) ((uS8_o_8.drop 0).take 2) = true := by decide
theorem h_gersh_o_8_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 66 bRevGroups_o uSumGroups_o ((pF8_o_8.drop 2).take 2) ((uS8_o_8.drop 2).take 2) = true := by decide
theorem h_gersh_o_8_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 68 bRevGroups_o uSumGroups_o ((pF8_o_8.drop 4).take 2) ((uS8_o_8.drop 4).take 2) = true := by decide
theorem h_gersh_o_8_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 70 bRevGroups_o uSumGroups_o ((pF8_o_8.drop 6).take 2) ((uS8_o_8.drop 6).take 2) = true := by decide
theorem h_gersh_o_9_k0 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 72 bRevGroups_o uSumGroups_o ((pF8_o_9.drop 0).take 2) ((uS8_o_9.drop 0).take 2) = true := by decide
theorem h_gersh_o_9_k2 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 74 bRevGroups_o uSumGroups_o ((pF8_o_9.drop 2).take 2) ((uS8_o_9.drop 2).take 2) = true := by decide
theorem h_gersh_o_9_k4 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 76 bRevGroups_o uSumGroups_o ((pF8_o_9.drop 4).take 2) ((uS8_o_9.drop 4).take 2) = true := by decide
theorem h_gersh_o_9_k6 : checkRowBand8 false spec orbitBatches S_nat dKB2_o shiftMid_o 78 bRevGroups_o uSumGroups_o ((pF8_o_9.drop 6).take 2) ((uS8_o_9.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf0
