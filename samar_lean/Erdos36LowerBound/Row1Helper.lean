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

public import Erdos36LowerBound.CertKernel

/-!
# Balanced Row-1 Chunk-to-Tree Helper

Replaces linear `chunksToRowTree` (depth up to 252) with a balanced 16-way `reduceTree16`
over 16-element blocks (max sequential `addWordTree` depth 16), eliminating `maxRecDepth = 512`
on row 1 of Leaves 0..3 without modifying `CertKernel`.
-/

@[expose] public section

namespace Erdos36.CertKernel

def chunksToRowTreeBalanced (cBase : Nat) (blks : List (List Int)) : WordTree :=
  let rec go : Nat → List (List Int) → List WordTree
    | _, [] => []
    | cb, blk :: rest => blockToRowTree cb blk .zero :: go (cb + 16) rest
  reduceTree16 (go cBase blks)

def checkRow1FromChunksBalanced (isEven : Bool) (sp : LeafSpec)
    (S_nat dKB2 shiftMid : Nat) (bRevGroups uSumGroups : List (List Nat))
    (pF1 uS1 : Nat) (rowChunks : List (List Int)) : Bool :=
  let cutTree := chunksToRowTreeBalanced 0 rowChunks
  gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid 1 1 pF1 uS1 0 bRevGroups uSumGroups 0 []

end Erdos36.CertKernel
