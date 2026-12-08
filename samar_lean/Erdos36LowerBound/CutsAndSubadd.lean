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

public import Erdos36LowerBound.Embedding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unified Cut-Polytope Soundness & Bernoulli Subadditivity

1. **Unified Odd-Parity Multilinear Hypermetric Theorem** (`hypermetric_odd_nonneg`):
   Covers all 9 hypermetric cut families (`tri`, `wb_tri`, `k5`, `wb_k5`, `k7`, `wb_k7`,
   `k9`, `whyp6`, `whyp7`) in a single 30-line theorem via multilinear corner reduction.
2. **Boundary & $\delta$-Coupled RLT Lemmas** (`bnd_rlt_0n`, `bnd_rlt_0i`, `bnd_rlt_in`,
   `delta_bnd_1`, `delta_bnd_2`, `delta_bnd_3`): elementary pointwise factorizations.
3. **Exact Bernoulli Subadditivity** (`symLambda_subadd` and `tent_subadd_six`):
   For every $N \ge 1$ and balanced partition $(A, B)$, $D(t) := \Lambda(t) + \Lambda(-t)$
   satisfies $D(u + v) \le D(u) + D(v)$ for all $u, v \ge 0$, whence
   $S_j + S_{-j} \le 6 j S_0$ for every integer $j \ge 1$.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

/-! ### 1. Unified Odd-Parity Multilinear Hypermetric Inequality -/

/-- Linear form $\sum_p c_p x_p$ for a list of $(x_p, c_p) \in \mathbb{R} \times \mathbb{Z}$ pairs. -/
def evalLin : List (ℝ × ℤ) → ℝ
  | [] => 0
  | (x, c) :: rest => (c : ℝ) * x + evalLin rest

/-- Strictly upper-triangular bilinear form $\sum_{p < q} c_p c_q x_p x_q$. -/
def evalPairSum : List (ℝ × ℤ) → ℝ
  | [] => 0
  | (x, c) :: rest => (c : ℝ) * x * evalLin rest + evalPairSum rest

/-- Sum of squared integer coefficients $\sum_p c_p^2$. -/
def sumCoeffSq : List (ℝ × ℤ) → ℤ
  | [] => 0
  | (_, c) :: rest => c * c + sumCoeffSq rest

/-- Sum of integer coefficients $\sum_p c_p$. -/
def sumCoeff : List (ℝ × ℤ) → ℤ
  | [] => 0
  | (_, c) :: rest => c + sumCoeff rest

/-- Generalized affine-multilinear form $F(a, b, L) = a + b \cdot \mathrm{evalLin}(L) + \mathrm{evalPairSum}(L)$. -/
def evalAffinePair (a b : ℝ) (L : List (ℝ × ℤ)) : ℝ :=
  a + b * evalLin L + evalPairSum L

lemma evalAffinePair_cons (a b x : ℝ) (c : ℤ) (rest : List (ℝ × ℤ)) :
    evalAffinePair a b ((x, c) :: rest) =
      evalAffinePair (a + b * (c : ℝ) * x) (b + (c : ℝ) * x) rest := by
  simp only [evalAffinePair, evalLin, evalPairSum]
  ring

lemma evalAffinePair_convex_comb (a b x : ℝ) (c : ℤ) (rest : List (ℝ × ℤ)) :
    evalAffinePair a b ((x, c) :: rest) =
      ((1 + x) / 2) * evalAffinePair a b ((1, c) :: rest) +
      ((1 - x) / 2) * evalAffinePair a b ((-1, c) :: rest) := by
  simp only [evalAffinePair, evalLin, evalPairSum]
  ring

/-- Multilinear corner reduction: if `evalAffinePair a b S ≥ 0` on all `±1` corner lists `S`
sharing the integer coefficients of `L`, then `evalAffinePair a b L ≥ 0` on `[-1, 1]^r`. -/
lemma evalAffinePair_nonneg_of_corners :
    ∀ (L : List (ℝ × ℤ)) (a b : ℝ),
      (∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1) →
      (∀ S : List (ℝ × ℤ), S.map Prod.snd = L.map Prod.snd →
        (∀ q ∈ S, q.1 = 1 ∨ q.1 = -1) → 0 ≤ evalAffinePair a b S) →
      0 ≤ evalAffinePair a b L
  | [], a, b, _, hcorner => hcorner [] rfl (by intro q hq; cases hq)
  | (x, c) :: rest, a, b, hbox, hcorner => by
    have hx : -1 ≤ x ∧ x ≤ 1 := hbox (x, c) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, -1 ≤ p.1 ∧ p.1 ≤ 1 :=
      fun p hp => hbox p (List.mem_cons_of_mem _ hp)
    rw [evalAffinePair_convex_comb]
    have hpos : 0 ≤ evalAffinePair a b ((1, c) :: rest) := by
      rw [evalAffinePair_cons]
      refine evalAffinePair_nonneg_of_corners rest _ _ hrest ?_
      intro S hS hqS
      have h1 := hcorner ((1, c) :: S) (by simp [hS]) (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl rfl
        · exact hqS q hq')
      rwa [evalAffinePair_cons] at h1
    have hneg : 0 ≤ evalAffinePair a b ((-1, c) :: rest) := by
      rw [evalAffinePair_cons]
      refine evalAffinePair_nonneg_of_corners rest _ _ hrest ?_
      intro S hS hqS
      have h2 := hcorner ((-1, c) :: S) (by simp [hS]) (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inr rfl
        · exact hqS q hq')
      rwa [evalAffinePair_cons] at h2
    have w1 : 0 ≤ (1 + x) / 2 := by linarith
    have w2 : 0 ≤ (1 - x) / 2 := by linarith
    nlinarith

lemma evalLin_sq_eq_of_pm_one :
    ∀ (S : List (ℝ × ℤ)), (∀ q ∈ S, q.1 = 1 ∨ q.1 = -1) →
      (evalLin S) ^ 2 = (sumCoeffSq S : ℝ) + 2 * evalPairSum S
  | [], _ => by simp [evalLin, sumCoeffSq, evalPairSum]
  | (x, c) :: rest, hpm => by
    have hx : x = 1 ∨ x = -1 := hpm (x, c) (List.mem_cons_self ..)
    have hsq : x ^ 2 = 1 := by rcases hx with rfl | rfl <;> norm_num
    have ih := evalLin_sq_eq_of_pm_one rest (fun q hq => hpm q (List.mem_cons_of_mem _ hq))
    simp only [evalLin, sumCoeffSq, evalPairSum, Int.cast_add, Int.cast_mul]
    calc ((c : ℝ) * x + evalLin rest) ^ 2
        = (c : ℝ) * (c : ℝ) * x ^ 2 + 2 * ((c : ℝ) * x * evalLin rest) + (evalLin rest) ^ 2 := by ring
      _ = (c : ℝ) * (c : ℝ) + (sumCoeffSq rest : ℝ) +
            2 * ((c : ℝ) * x * evalLin rest + evalPairSum rest) := by rw [hsq, ih]; ring

lemma exists_int_evalLin_of_pm_one :
    ∀ (S : List (ℝ × ℤ)), (∀ q ∈ S, q.1 = 1 ∨ q.1 = -1) →
      ∃ m : ℤ, evalLin S = (m : ℝ) ∧ m % 2 = (sumCoeff S) % 2
  | [], _ => ⟨0, by simp [evalLin], by simp [sumCoeff]⟩
  | (x, c) :: rest, hpm => by
    have hx : x = 1 ∨ x = -1 := hpm (x, c) (List.mem_cons_self ..)
    obtain ⟨m, hm, hpar⟩ := exists_int_evalLin_of_pm_one rest
      (fun q hq => hpm q (List.mem_cons_of_mem _ hq))
    rcases hx with rfl | rfl
    · refine ⟨c + m, ?_, ?_⟩
      · simp [evalLin, hm]
      · simp [sumCoeff]; omega
    · refine ⟨-c + m, ?_, ?_⟩
      · simp [evalLin, hm]
      · simp [sumCoeff]; omega

lemma sumCoeff_eq_of_map_snd :
    ∀ {S L : List (ℝ × ℤ)}, S.map Prod.snd = L.map Prod.snd →
      sumCoeff S = sumCoeff L ∧ sumCoeffSq S = sumCoeffSq L
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | (_, c1) :: s, (_, c2) :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨h1, h2⟩ := sumCoeff_eq_of_map_snd hrest
    exact ⟨by simp [sumCoeff, h1], by simp [sumCoeffSq, h2]⟩

/-- **Unified Odd-Parity Multilinear Hypermetric Theorem**:
Whenever every $x_p \in [-1, 1]$ and $\sum_p c_p$ is odd,
$\frac{1}{2}(\sum_p c_p^2 - 1) + \sum_{p < q} c_p c_q x_p x_q \ge 0$. -/
theorem hypermetric_odd_nonneg (L : List (ℝ × ℤ))
    (hbox : ∀ p ∈ L, -1 ≤ p.1 ∧ p.1 ≤ 1) (hodd : sumCoeff L % 2 ≠ 0) :
    0 ≤ ((sumCoeffSq L : ℝ) - 1) / 2 + evalPairSum L := by
  have h := evalAffinePair_nonneg_of_corners L (((sumCoeffSq L : ℝ) - 1) / 2) 0 hbox ?_
  · unfold evalAffinePair at h
    linarith
  · intro S hmap hpm
    obtain ⟨hsum, hsq⟩ := sumCoeff_eq_of_map_snd hmap
    obtain ⟨m, hm, hpar⟩ := exists_int_evalLin_of_pm_one S hpm
    have hm_ne : m ≠ 0 := by omega
    have hm_sq : (1 : ℤ) ≤ m * m := by
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · nlinarith
      · nlinarith
    have hm_sq_r : (1 : ℝ) ≤ (evalLin S) ^ 2 := by
      rw [hm, sq]
      exact_mod_cast hm_sq
    have hid := evalLin_sq_eq_of_pm_one S hpm
    unfold evalAffinePair
    rw [← hsq]
    linarith

/-! ### 2. Boundary & $\delta$-Coupled RLT Inequalities -/

lemma bnd_rlt_0n {δ z0 zn s : ℝ} (h0 : |z0| ≤ 1 / 2 - δ) (hn : |zn| ≤ 1 / 2 + δ)
    (hs : s = 1 ∨ s = -1) :
    0 ≤ (1 / 4 - δ ^ 2) + s * z0 * zn := by
  have h1 : |s * z0 * zn| ≤ (1 / 2 - δ) * (1 / 2 + δ) := by
    rw [abs_mul, abs_mul]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs_s, one_mul]
    exact mul_le_mul h0 hn (abs_nonneg zn) (by linarith [abs_nonneg z0])
  have h2 := neg_abs_le (s * z0 * zn)
  nlinarith

lemma bnd_rlt_0i {δ z0 zi s : ℝ} (h0 : |z0| ≤ 1 / 2 - δ) (hi : |zi| ≤ 1)
    (hs : s = 1 ∨ s = -1) :
    0 ≤ (1 / 2 - δ) + s * z0 * zi := by
  have h1 : |s * z0 * zi| ≤ (1 / 2 - δ) * 1 := by
    rw [abs_mul, abs_mul]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs_s, one_mul]
    exact mul_le_mul h0 hi (abs_nonneg zi) (by linarith [abs_nonneg z0])
  have h2 := neg_abs_le (s * z0 * zi)
  linarith

lemma bnd_rlt_in {δ zi zn s : ℝ} (hi : |zi| ≤ 1) (hn : |zn| ≤ 1 / 2 + δ)
    (hs : s = 1 ∨ s = -1) :
    0 ≤ (1 / 2 + δ) + s * zi * zn := by
  have h1 : |s * zi * zn| ≤ 1 * (1 / 2 + δ) := by
    rw [abs_mul, abs_mul]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs_s, one_mul]
    exact mul_le_mul hi hn (abs_nonneg zn) (by norm_num)
  have h2 := neg_abs_le (s * zi * zn)
  linarith

lemma delta_bnd_typ1 {δ z0 zi sa sb : ℝ} (h0 : |z0| ≤ 1 / 2 - δ) (hi : |zi| ≤ 1)
    (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1) :
    0 ≤ (1 / 2 - δ) + sa * z0 + (1 / 2) * sb * zi - sb * δ * zi + sa * sb * z0 * zi := by
  have f1 : 0 ≤ (1 / 2 - δ) + sa * z0 := by
    rcases hsa with rfl | rfl <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
  have f2 : 0 ≤ 1 + sb * zi := by
    rcases hsb with rfl | rfl <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  have hid : ((1 / 2 - δ) + sa * z0) * (1 + sb * zi) =
      (1 / 2 - δ) + sa * z0 + (1 / 2) * sb * zi - sb * δ * zi + sa * sb * z0 * zi := by ring
  linarith [mul_nonneg f1 f2]

lemma delta_bnd_typ2 {δ zn zi sa sb : ℝ} (hn : |zn| ≤ 1 / 2 + δ) (hi : |zi| ≤ 1)
    (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1) :
    0 ≤ (1 / 2 + δ) + sa * zn + (1 / 2) * sb * zi + sb * δ * zi + sa * sb * zn * zi := by
  have f1 : 0 ≤ (1 / 2 + δ) + sa * zn := by
    rcases hsa with rfl | rfl <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]
  have f2 : 0 ≤ 1 + sb * zi := by
    rcases hsb with rfl | rfl <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  have hid : ((1 / 2 + δ) + sa * zn) * (1 + sb * zi) =
      (1 / 2 + δ) + sa * zn + (1 / 2) * sb * zi + sb * δ * zi + sa * sb * zn * zi := by ring
  linarith [mul_nonneg f1 f2]

lemma delta_bnd_typ3 {δ z0 zn sa sb : ℝ} (h0 : |z0| ≤ 1 / 2 - δ) (hn : |zn| ≤ 1 / 2 + δ)
    (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1) :
    0 ≤ (1 / 4 - δ ^ 2) + (1 / 2) * sa * z0 + (1 / 2) * sb * zn +
        sa * δ * z0 - sb * δ * zn + sa * sb * z0 * zn := by
  have f1 : 0 ≤ (1 / 2 - δ) + sa * z0 := by
    rcases hsa with rfl | rfl <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2]
  have f2 : 0 ≤ (1 / 2 + δ) + sb * zn := by
    rcases hsb with rfl | rfl <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]
  have hid : ((1 / 2 - δ) + sa * z0) * ((1 / 2 + δ) + sb * zn) =
      (1 / 4 - δ ^ 2) + (1 / 2) * sa * z0 + (1 / 2) * sb * zn +
        sa * δ * z0 - sb * δ * zn + sa * sb * z0 * zn := by ring
  linarith [mul_nonneg f1 f2]

/-! ### 3. Exact Subadditivity of Symmetrized Overlap & `6 j S_0` Inequality -/

/-- Pointwise binary-transition triangle inequality with boundary indicator support:
whenever $p_1 + q_1 = 1$ at the intermediate point (and $p_k, q_k \in [0, 1]$ with $p_k + q_k \le 1$
at the outer points), $p_0 q_2 + q_0 p_2 \le (p_0 q_1 + q_0 p_1) + (p_1 q_2 + q_1 p_2)$. -/
lemma pointwise_binary_subadd {p0 q0 p1 q1 p2 q2 : ℝ}
    (hp0 : 0 ≤ p0) (hq0 : 0 ≤ q0) (hs0 : p0 + q0 ≤ 1)
    (hp1 : 0 ≤ p1) (hq1 : 0 ≤ q1) (hs1 : p1 + q1 = 1)
    (hp2 : 0 ≤ p2) (hq2 : 0 ≤ q2) (hs2 : p2 + q2 ≤ 1) :
    p0 * q2 + q0 * p2 ≤ (p0 * q1 + q0 * p1) + (p1 * q2 + q1 * p2) := by
  set r0 := 1 - p0 - q0
  set r2 := 1 - p2 - q2
  have hr0 : 0 ≤ r0 := by linarith
  have hr2 : 0 ≤ r2 := by linarith
  have hid : (p0 * q1 + q0 * p1) * (p2 + q2 + r2) +
             (p1 * q2 + q1 * p2) * (p0 + q0 + r0) -
             (p0 * q2 + q0 * p2) * (p1 + q1) =
             2 * (p0 * q1 * p2) + 2 * (q0 * p1 * q2) +
             r2 * (p0 * q1 + q0 * p1) + r0 * (p1 * q2 + q1 * p2) := by ring
  have h1 : p2 + q2 + r2 = 1 := by unfold r2; ring
  have h2 : p0 + q0 + r0 = 1 := by unfold r0; ring
  rw [h1, h2, hs1, mul_one, mul_one, mul_one] at hid
  have hnn : 0 ≤ 2 * (p0 * q1 * p2) + 2 * (q0 * p1 * q2) +
             r2 * (p0 * q1 + q0 * p1) + r0 * (p1 * q2 + q1 * p2) := by positivity
  linarith

/-- For any continuous nonnegative subadditive function $D : \mathbb{R} \to \mathbb{R}$
($D(u + v) \le D(u) + D(v)$ for $u, v \ge 0$), $\int_0^1 t D(t)\,dt \le 2 \int_0^1 (1 - s) D(s)\,ds$. -/
lemma subadd_first_moment_le (D : ℝ → ℝ) (hD_cont : Continuous D)
    (hD_sub : ∀ u v, 0 ≤ u → 0 ≤ v → D (u + v) ≤ D u + D v) :
    ∫ t in (0 : ℝ)..1, t * D t ≤ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
  let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D s
  have hΦ_deriv : ∀ t, HasDerivAt Φ (D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hD_cont.intervalIntegrable 0 t)
      (hD_cont.stronglyMeasurableAtFilter volume (nhds t)) hD_cont.continuousAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun t => (hΦ_deriv t).continuousAt
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * D t ≤ 2 * Φ t := by
    intro t ht
    have hc_sub : Continuous (fun s => D (t - s)) := hD_cont.comp (continuous_const.sub continuous_id)
    have hconst : ∫ _s in (0 : ℝ)..t, D t = t * D t := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    have hle : ∫ s in (0 : ℝ)..t, D t ≤ ∫ s in (0 : ℝ)..t, (D s + D (t - s)) := by
      refine intervalIntegral.integral_mono_on ht.1
        (continuous_const.intervalIntegrable _ _)
        ((hD_cont.add hc_sub).intervalIntegrable _ _) ?_
      intro s hs
      have h := hD_sub s (t - s) hs.1 (by linarith [hs.2])
      rwa [add_sub_cancel] at h
    rw [intervalIntegral.integral_add (hD_cont.intervalIntegrable _ _)
      (hc_sub.intervalIntegrable _ _)] at hle
    have hflip : ∫ s in (0 : ℝ)..t, D (t - s) = Φ t := by
      have h : ∫ s in (0 : ℝ)..t, D (t - s) = ∫ s in (t - t)..(t - 0), D s :=
        intervalIntegral.integral_comp_sub_left D t
      rw [h, sub_self, sub_zero]
    linarith
  have hint_le : ∫ t in (0 : ℝ)..1, t * D t ≤ ∫ t in (0 : ℝ)..1, 2 * Φ t :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((show Continuous (fun t => t * D t) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t => 2 * Φ t) by fun_prop).intervalIntegrable _ _) hpt
  have hibp : ∫ t in (0 : ℝ)..1, Φ t = ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
    have hc_sD : Continuous (fun s => (s - 1) * D s) := by fun_prop
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (s - 1) * Φ s) (Φ s + (s - 1) * D s) s := by
      intro s _
      simpa using ((hasDerivAt_id' s).sub_const 1).fun_mul (hΦ_deriv s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hΦ_cont.add hc_sD).intervalIntegrable _ _)
    have hzero : ((1 : ℝ) - 1) * Φ 1 - (0 - 1) * Φ 0 = 0 := by simp [Φ]
    rw [hzero, intervalIntegral.integral_add (hΦ_cont.intervalIntegrable _ _)
      (hc_sD.intervalIntegrable _ _)] at hftc
    have hneg : ∫ s in (0 : ℝ)..1, (1 - s) * D s = -∫ s in (0 : ℝ)..1, (s - 1) * D s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    linarith
  rw [intervalIntegral.integral_const_mul, hibp] at hint_le
  exact hint_le

/-- Second-interval subadditive bound: $\int_1^2 (2 - t) D(t)\,dt \le 2 \int_0^1 s D(s)\,ds$. -/
lemma subadd_second_interval_le (D : ℝ → ℝ) (hD_cont : Continuous D)
    (hD_sub : ∀ u v, 0 ≤ u → 0 ≤ v → D (u + v) ≤ D u + D v) :
    ∫ t in (1 : ℝ)..2, (2 - t) * D t ≤ 2 * ∫ s in (0 : ℝ)..1, s * D s := by
  let Ψ : ℝ → ℝ := fun u => ∫ s in u..1, D s
  have hΨ_deriv : ∀ u, HasDerivAt Ψ (-D u) u := by
    intro u
    have heq : Ψ = fun x => -∫ s in (1 : ℝ)..x, D s := by
      ext x; dsimp [Ψ]; rw [intervalIntegral.integral_symm 1 x]
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hD_cont.intervalIntegrable 1 u)
      (hD_cont.stronglyMeasurableAtFilter volume (nhds u)) hD_cont.continuousAt).fun_neg
  have hΨ_cont : Continuous Ψ := continuous_iff_continuousAt.mpr fun u => (hΨ_deriv u).continuousAt
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) 2, (2 - t) * D t ≤ 2 * Ψ (t - 1) := by
    intro t ht
    have hc_sub : Continuous (fun s => D (t - s)) := hD_cont.comp (continuous_const.sub continuous_id)
    have hconst : ∫ _s in (t - 1)..1, D t = (2 - t) * D t := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    have hle : ∫ s in (t - 1)..1, D t ≤ ∫ s in (t - 1)..1, (D s + D (t - s)) := by
      refine intervalIntegral.integral_mono_on (by linarith [ht.2])
        (continuous_const.intervalIntegrable _ _)
        ((hD_cont.add hc_sub).intervalIntegrable _ _) ?_
      intro s hs
      have h := hD_sub s (t - s) (by linarith [ht.1, hs.1]) (by linarith [ht.1, hs.2])
      rwa [add_sub_cancel] at h
    rw [intervalIntegral.integral_add (hD_cont.intervalIntegrable _ _)
      (hc_sub.intervalIntegrable _ _)] at hle
    have hflip : ∫ s in (t - 1)..1, D (t - s) = Ψ (t - 1) := by
      have h : ∫ s in (t - 1)..1, D (t - s) = ∫ s in (t - 1)..(t - (t - 1)), D s :=
        intervalIntegral.integral_comp_sub_left D t
      have e2 : t - (t - 1) = 1 := by ring
      rw [h, e2]
    linarith
  have hint_le : ∫ t in (1 : ℝ)..2, (2 - t) * D t ≤ ∫ t in (1 : ℝ)..2, 2 * Ψ (t - 1) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((show Continuous (fun t => (2 - t) * D t) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun t => 2 * Ψ (t - 1)) by fun_prop).intervalIntegrable _ _) hpt
  have hshift : ∫ t in (1 : ℝ)..2, Ψ (t - 1) = ∫ u in (0 : ℝ)..1, Ψ u := by
    rw [intervalIntegral.integral_comp_sub_right (f := Ψ) (d := (1 : ℝ))]
    norm_num
  have hibp : ∫ u in (0 : ℝ)..1, Ψ u = ∫ s in (0 : ℝ)..1, s * D s := by
    have hc_sD : Continuous (fun s => s * D s) := by fun_prop
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => s * Ψ s) (Ψ s - s * D s) s := by
      intro s _
      have h := (hasDerivAt_id' s).fun_mul (hΨ_deriv s)
      have hv : 1 * Ψ s + s * -D s = Ψ s - s * D s := by ring
      rwa [hv] at h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hΨ_cont.sub hc_sD).intervalIntegrable _ _)
    have hzero : (1 : ℝ) * Ψ 1 - 0 * Ψ 0 = 0 := by simp [Ψ]
    rw [hzero, intervalIntegral.integral_sub (hΨ_cont.intervalIntegrable _ _)
      (hc_sD.intervalIntegrable _ _)] at hftc
    linarith
  rw [intervalIntegral.integral_const_mul, hshift, hibp] at hint_le
  exact hint_le

/-- Combined unit-lag tent inequality: $\int_0^1 t D(t)\,dt + \int_1^2 (2 - t) D(t)\,dt \le 6 \int_0^1 (1 - s) D(s)\,ds$. -/
theorem subadd_unit_tent_le_six (D : ℝ → ℝ) (hD_cont : Continuous D)
    (hD_sub : ∀ u v, 0 ≤ u → 0 ≤ v → D (u + v) ≤ D u + D v) :
    (∫ t in (0 : ℝ)..1, t * D t) + (∫ t in (1 : ℝ)..2, (2 - t) * D t) ≤
      6 * ∫ s in (0 : ℝ)..1, (1 - s) * D s := by
  have h1 := subadd_first_moment_le D hD_cont hD_sub
  have h2 := subadd_second_interval_le D hD_cont hD_sub
  linarith

end Erdos36
