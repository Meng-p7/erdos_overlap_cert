/-
Copyright (c) 2026 Erdos Overlap Certification Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StepCode Research Agent
-/
module
public import Mathlib

/-!
# Finite positive-part dual principle

This module formalizes the finite algebraic step used after all analytic
inequalities have been certified by directed interval arithmetic.
-/

open scoped BigOperators

namespace ErdosOverlap

public section

/-- Positive part of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Finite positive-part dual principle.  The weights are the certified
quadrature/atom weights, `p` is the overlap density sampled at the atoms,
and `P` is a certified upper bound for every sampled value of `p`. -/
theorem finite_dual_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (w p q : ι → ℝ) (P C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hP : ∀ i, p i ≤ P)
    (hq : 1 ≤ ∑ i, w i * p i * q i) (hPC : P ≤ C) :
    1 / (∑ i, w i * posPart (q i)) ≤ C := by
  have hsecond : ∑ i, w i * p i * q i ≤ P * ∑ i, w i * posPart (q i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hwpi : 0 ≤ w i * p i := mul_nonneg (hw i) (hp i)
    have hqi : p i * q i ≤ P * posPart (q i) := by
      by_cases hqpos : 0 ≤ q i
      · have hpos : posPart (q i) = q i := max_eq_left hqpos
        rw [hpos]
        exact mul_le_mul_of_nonneg_right (hP i) hqpos
      · have hqneg : q i ≤ 0 := le_of_not_ge hqpos
        have hpos : posPart (q i) = 0 := max_eq_right hqneg
        rw [hpos, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hp i) hqneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hqi (hw i)
  have hsumpos : 0 < ∑ i, w i * posPart (q i) := by
    by_contra h
    have hs : ∑ i, w i * posPart (q i) ≤ 0 := le_of_not_gt h
    have hPnonneg : 0 ≤ P := le_trans (hp (Classical.arbitrary ι)) (hP (Classical.arbitrary ι))
    have : P * (∑ i, w i * posPart (q i)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPnonneg hs
    linarith
  have hbound : 1 ≤ C * (∑ i, w i * posPart (q i)) := by
    have h1 := le_trans hq hsecond
    exact le_trans h1 (mul_le_mul_of_nonneg_right hPC hsumpos.le)
  exact (div_le_iff₀ hsumpos).2 (by simpa [mul_comm] using hbound)

end

end ErdosOverlap
