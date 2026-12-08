/-
Copyright (c) 2026 Erdos Overlap Certification Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StepCode Research Agent
-/
module
public import Mathlib

/-!
# Continuous overlap formulation

We define the zero-extended profile, its complement, and the nonperiodic
overlap density.  The analytic certificate is applied to this density.
-/

open MeasureTheory

namespace ErdosOverlap

public section

def supportInterval : Set ℝ := Set.Icc (-1) 1

noncomputable def zeroExtend (f : ℝ → ℝ) : ℝ → ℝ :=
  supportInterval.indicator f

noncomputable def complement (f : ℝ → ℝ) : ℝ → ℝ :=
  supportInterval.indicator (fun x => 1 - f x)

noncomputable def overlapDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, zeroExtend f t * complement f (x + t)

theorem overlapDensity_nonneg (f : ℝ → ℝ)
    (hf : ∀ x ∈ supportInterval, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x, 0 ≤ overlapDensity f x := by
  intro x
  apply MeasureTheory.integral_nonneg
  intro t
  change 0 ≤ zeroExtend f t * complement f (x + t)
  by_cases ht : t ∈ supportInterval
  · have hft : 0 ≤ zeroExtend f t := by
      simp [zeroExtend, ht, (hf t ht).1]
    by_cases hxt : x + t ∈ supportInterval
    · have hcomp : 0 ≤ complement f (x + t) := by
        simp [complement, hxt, sub_nonneg.mpr (hf (x + t) hxt).2]
      exact mul_nonneg hft hcomp
    · have hcomp : complement f (x + t) = 0 := by simp [complement, hxt]
      rw [hcomp, mul_zero]
  · have hft : zeroExtend f t = 0 := by simp [zeroExtend, ht]
    rw [hft, zero_mul]

end

end ErdosOverlap
